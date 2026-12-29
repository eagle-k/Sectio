/// A lambda calculus grammar that yields a parser and its specification at the same time.
module Sectio.Tests.Lambda

open System
open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Reference

// ---- Grammars: a parser paired with its specification ----

/// Collects every possible success. The same reading as the former Farse.
type Spec<'a> = char[] -> int -> ('a * int) list
type G<'a> = { P: P<char, 'a>; S: Spec<'a> }

module G =
    let succeed a = {
        P = succeed a
        S = fun _ i -> [ a, i ]
    }

    let bind g k = {
        P = bind g.P (fun a -> (k a).P)
        S = fun w i -> g.S w i |> List.collect (fun (a, j) -> (k a).S w j)
    }

    let orElse g h = {
        P = orElse g.P h.P
        S = fun w i -> g.S w i @ h.S w i
    }

    let map f g = bind g (f >> succeed)

    let sat l f = {
        P = satisfy l f
        S = fun (w: char[]) i -> if i < w.Length && f w[i] then [ w[i], i + 1 ] else []
    }

    let notFollowedBy g = {
        P = notFollowedBy g.P
        S = fun _ i -> [ (), i ]
    }

    let quiet g = { g with P = quiet g.P }
    let label l g = { g with P = label l g.P }
    let opaque l g = { g with P = opaque l g.P }
    let must g = { g with P = must g.P }

    let guard f g =
        bind g (fun a -> if f a then succeed a else { P = empty; S = fun _ _ -> [] })

    let delay f = {
        P = delay (fun () -> (f ()).P)
        S = fun w i -> (f ()).S w i
    }

    let many g =
        let rec all w i = [
            for a, j in g.S w i do
                if j > i then
                    for xs, k in all w j do
                        yield a :: xs, k
            yield [], i
        ]

        { P = many g.P; S = all }

type Builder() =
    member _.Bind(g, k) = G.bind g k
    member _.Return a = G.succeed a
    member _.ReturnFrom(g: G<_>) = g

let g = Builder()

// ---- The lambda calculus ----

type Term =
    | Var of string
    | Lam of string * Term
    | App of Term * Term
    | Let of string * Term * Term

/// Makes must replaceable, so that the grammar can also be built without it.
type Must =
    abstract Apply: G<'a> -> G<'a>

let private withMust = {
    new Must with
        member _.Apply x = G.must x
}

let private noMust = {
    new Must with
        member _.Apply x = x
}

let private grammar (m: Must) =
    let letter = G.sat "letter" Char.IsLetter
    let spaces = G.quiet (G.many (G.sat "space" ((=) ' ')))

    let token p = g {
        let! a = p
        let! _ = spaces
        return a
    }

    let sym ch = token (G.sat (string ch) ((=) ch))

    let word = g {
        let! x = letter
        let! xs = G.many letter
        return String(Array.ofList (x :: xs))
    }

    let keyword (k: string) =
        let chars =
            Seq.foldBack (fun ch rest -> G.bind (G.sat "" ((=) ch)) (fun _ -> rest)) k (G.succeed ())

        token (
            G.opaque
                k
                (g {
                    let! _ = chars
                    return! G.notFollowedBy letter
                })
        )

    let name = token (G.opaque "name" (G.guard (fun x -> x <> "let" && x <> "in") word))

    let rec term () : G<Term> =
        G.label "term" (G.orElse (lam ()) (G.orElse (letIn ()) (app ())))

    and lam () = g {
        let! _ = sym '\\'

        return!
            m.Apply(
                g {
                    let! x = name
                    let! _ = sym '.'
                    let! t = G.delay term
                    return Lam(x, t)
                }
            )
    }

    and letIn () = g {
        let! _ = keyword "let"

        return!
            m.Apply(
                g {
                    let! x = name
                    let! _ = sym '='
                    let! a = G.delay term
                    let! _ = keyword "in"
                    let! b = G.delay term
                    return Let(x, a, b)
                }
            )
    }

    and atom () =
        G.orElse
            (G.map Var name)
            (g {
                let! _ = sym '('

                return!
                    m.Apply(
                        g {
                            let! t = G.delay term
                            let! _ = sym ')'
                            return t
                        }
                    )
            })

    and app () = g {
        let! f = atom ()
        let! xs = G.many (atom ())
        return List.fold (fun f x -> App(f, x)) f xs
    }

    g {
        let! _ = spaces
        return! term ()
    }

let lambda = grammar withMust
let lambdaNoMust = grammar noMust

let rec show t =
    match t with
    | Var x -> x
    | Lam(x, t) -> $"(\\{x}.{show t})"
    | App(f, x) -> $"({show f} {show x})"
    | Let(x, a, b) -> $"(let {x} = {show a} in {show b})"

// ---- Tests ----

let private parses (input: string) expected =
    test ($"parses \"{input}\"", fun _ -> assertThat (runAll lambda.P (input.ToCharArray())) (isEqualTo (Ok expected)))

let private rejects (input: string) message =
    test (
        $"rejects \"{input}\"",
        fun _ ->
            assertThat
                (runAll lambda.P (input.ToCharArray()) |> Result.mapError formatError)
                (isEqualTo (Error message))
    )

let tests =
    testList (
        "Lambda calculus",
        [
            testList (
                "Error messages",
                [
                    rejects @"let x = ? in x" "position 8: expected term"
                    rejects @"\x x" "position 3: expected ."
                    rejects "(x y" "position 4: expected ( or ) or name"
                    rejects "let let = x in x" "position 4: expected name"
                    parses "letter x" (App(Var "letter", Var "x"))
                    rejects "x )" "position 2: expected ( or end of input or name"
                    rejects @"(\x.) y" "position 4: expected term"
                    rejects "" "position 0: expected term"
                ]
            )
            test (
                "runPrefix leaves the remaining input",
                fun _ -> assertThat (runPrefix lambda.P ("x )".ToCharArray())) (isEqualTo (Ok(Var "x", 2)))
            )
        ]
    )
