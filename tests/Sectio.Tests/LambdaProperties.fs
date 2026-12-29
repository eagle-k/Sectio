/// Properties of the lambda calculus grammar, checked on randomly generated terms and texts.
module Sectio.Tests.LambdaProperties

open Hedgehog
open Hedgehog.FSharp
open Scriptorium.Hedgehog
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Reference
open Sectio.Tests.Lambda
open Sectio.Tests.Laws

// ---- Generators ----

/// "lets" and "inn" start with keywords. Names are kept short because the specification considers
/// every way to split a name into several, which grows exponentially with its length.
let private genName = Gen.item [ "x"; "y"; "lets"; "inn" ]

let rec private genTerm depth : Gen<Term> =
    if depth = 0 then
        Gen.map Var genName
    else
        let sub = Gen.delay (fun () -> genTerm (depth - 1))

        Gen.choice [
            Gen.map Var genName
            Gen.map Lam (Gen.zip genName sub)
            Gen.map App (Gen.zip sub sub)
            gen {
                let! x = genName
                let! a = sub
                let! b = sub
                return Let(x, a, b)
            }
        ]

/// Deletes (None) or replaces (Some) the character at the position, wrapping around the length.
let private edit (s: string) (position: int, replacement: char option) =
    if s.Length = 0 then
        s
    else
        let i = position % s.Length

        let middle =
            match replacement with
            | Some ch -> string ch
            | None -> ""

        s.Substring(0, i) + middle + s.Substring(i + 1)

/// A printed term with up to two random edits, so that both valid and broken inputs appear.
let private genText: Gen<string> = gen {
    let! t = genTerm 2

    let! edits =
        Gen.list
            (Range.constant 0 2)
            (Gen.zip
                (Gen.int32 (Range.constant 0 99))
                (Gen.choice [ Gen.constant None; Gen.map Some (Gen.item (List.ofSeq "\\.()= xletin?")) ]))

    return List.fold edit (show t) edits
}

let private run (grammar: G<Term>) (s: string) = grammar.P (s.ToCharArray()) 0

// ---- Tests ----

let tests =
    testList (
        "Lambda calculus properties",
        propertyTimeout,
        [
            Test.testPropertyWith (
                "printing and parsing round-trips",
                config,
                property {
                    let! t = genTerm 4
                    return runAll lambda.P ((show t).ToCharArray()) = Ok t
                }
            )
            Test.testPropertyWith (
                "soundness: every success is allowed by the specification",
                config,
                property {
                    // Filter in the generator so that every case counts as a success.
                    let! s =
                        genText
                        |> Gen.filter (fun s ->
                            match run lambda s with
                            | _, Success _ -> true
                            | _ -> false)

                    return
                        match run lambda s with
                        | _, Success(a, j) -> List.contains (a, j) (lambda.S (s.ToCharArray()) 0)
                        | _ -> false
                }
            )
            Test.testPropertyWith (
                "removing must changes nothing unless the parser commits",
                config,
                property {
                    let! s = genText |> Gen.filter (fun s -> snd (run lambda s) <> Committed)
                    return run lambdaNoMust s = run lambda s
                }
            )
        ]
    )
