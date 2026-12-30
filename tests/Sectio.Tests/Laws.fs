/// Algebraic laws of the combinators: both sides are compared on randomly generated parsers.
module Sectio.Tests.Laws

open Hedgehog
open Hedgehog.FSharp
open Scriptorium.Quill.Configurers
open Scriptorium.Hedgehog
open type Scriptorium.Quill.Test
open Sectio.Reference
open Sectio.Tests.Combinators

// ---- Random parsers ----

/// The behaviour of a parser: what it returns for each (input length, position).
/// Parsers are generated as data so that Hedgehog can print and shrink them. Divergence is not included.
type Table = ((int * int) * (Log * Outcome<int>)) list

let private toParser (table: Table) : P<char, int> =
    let table = Map.ofList table
    fun w i -> table[(w.Length, i)]

let private genEntry (length: int) (i: int) : Gen<Log * Outcome<int>> = gen {
    let position = Gen.int32 (Range.constant i length)
    let labels = Gen.item [ set [ "x" ]; set [ "y" ]; set [ "x"; "y" ] ]

    let! log =
        Gen.frequency [ 1, Gen.constant None; 2, Gen.map Some (Gen.zip position labels) ]

    let! outcome =
        Gen.frequency [
            2, Gen.constant Recoverable
            1, Gen.constant Committed
            3, Gen.map Success (Gen.zip (Gen.int32 (Range.constant 0 1)) position)
        ]

    return log, outcome
}

let private genTable: Gen<Table> =
    List.foldBack
        (fun (w: char[], i) rest -> gen {
            let! entry = genEntry w.Length i
            let! entries = rest
            return ((w.Length, i), entry) :: entries
        })
        points
        (Gen.constant [])

/// Generated parsers only ever return 0 or 1, so a pair of tables covers every continuation.
let private toContinuation (a: Table, b: Table) : int -> P<char, int> =
    let a, b = toParser a, toParser b
    fun n -> if n = 0 then a else b

let private genContinuation = Gen.zip genTable genTable

// ---- Helpers ----

/// Python runs these properties far more slowly than the other targets, so it gets fewer cases.
let config =
#if FABLE_COMPILER_PYTHON
    PropertyConfig.defaults |> PropertyConfig.withTests 100<tests>
#else
    PropertyConfig.defaults |> PropertyConfig.withTests 1000<tests>
#endif

/// Quill's default limit of 5 seconds per test is too tight for properties on slow machines.
let propertyTimeout = timeout 30_000

let private law name (prop: Property<bool>) =
    Test.testPropertyWith (name, config, prop)

let private law1 name f =
    law
        name
        (property {
            let! p = genTable
            return f (toParser p)
        })

let private law2 name f =
    law
        name
        (property {
            let! p = genTable
            let! q = genTable
            return f (toParser p) (toParser q)
        })

let private law3 name f =
    law
        name
        (property {
            let! p = genTable
            let! q = genTable
            let! r = genTable
            return f (toParser p) (toParser q) (toParser r)
        })

let private law1K name f =
    law
        name
        (property {
            let! p = genTable
            let! k = genContinuation
            return f (toParser p) (toContinuation k)
        })

let private law2K name f =
    law
        name
        (property {
            let! p = genTable
            let! q = genTable
            let! k = genContinuation
            return f (toParser p) (toParser q) (toContinuation k)
        })

let private law1KH name f =
    law
        name
        (property {
            let! p = genTable
            let! k = genContinuation
            let! h = genContinuation
            return f (toParser p) (toContinuation k) (toContinuation h)
        })

/// The recursive definition of many.
let rec private manySpec (p: P<char, int>) : P<char, int list> =
    (p >>= fun x -> delay (fun () -> manySpec p) >>= fun xs -> succeed (x :: xs))
    <+> succeed []

/// The recursive definition of manyTill.
let rec private manyTillSpec (p: P<char, int>) (finish: P<char, int>) : P<char, int list> =
    (finish >>= fun _ -> succeed [])
    <+> (p
         >>= fun x -> delay (fun () -> manyTillSpec p finish) >>= fun xs -> succeed (x :: xs))

/// The recursive definition of chainl1.
let private chainl1Spec (p: P<char, int>) (op: P<char, int -> int -> int>) : P<char, int> =
    let rec rest x =
        (op >>= fun f -> p >>= fun y -> rest (f x y)) <+> succeed x

    p >>= rest

/// The recursive definition of chainr1.
let rec private chainr1Spec (p: P<char, int>) (op: P<char, int -> int -> int>) : P<char, int> =
    p
    >>= fun x ->
        (op >>= fun f -> delay (fun () -> chainr1Spec p op) >>= fun y -> succeed (f x y))
        <+> succeed x

/// Two operators that are neither associative nor commutative.
let private toOperator (p: P<char, int>) : P<char, int -> int -> int> =
    map
        (fun n ->
            if n = 0 then
                (fun a b -> a - b)
            else
                (fun a b -> 2 * a + 3 * b + 1))
        p

/// Turns successes that consume nothing into recoverable failures, so that many never diverges.
let private consuming (p: P<char, int>) : P<char, int> =
    fun w i ->
        match p w i with
        | log, Success(_, j) when j = i -> log, Recoverable
        | r -> r

// ---- Tests ----

let tests =
    testList (
        "Laws",
        propertyTimeout,
        [
            testList (
                "Monad",
                [
                    law1K "left identity" (fun _ k -> same (succeed 1 >>= k) (k 1))
                    law1 "right identity" (fun p -> same (p >>= succeed) p)
                    law1KH "associativity" (fun p k h -> same ((p >>= k) >>= h) (p >>= fun a -> k a >>= h))
                ]
            )
            testList (
                "Choice",
                [
                    law3 "associativity" (fun p q r -> same ((p <+> q) <+> r) (p <+> (q <+> r)))
                    law1 "identity" (fun p -> same (empty <+> p) p && same (p <+> empty) p)
                    law1 "idempotence" (fun p -> same (p <+> p) p)
                    law1 "left absorption" (fun p -> same (succeed 1 <+> p) (succeed 1))
                    law1KH "left factoring" (fun p k h -> same (p >>= fun a -> k a <+> h a) ((p >>= k) <+> (p >>= h)))
                ]
            )
            testList (
                "must",
                [
                    law1 "idempotence" (fun p -> same (must (must p)) (must p))
                    law2 "left absorption" (fun p q -> same (must p <+> q) (must p))
                    law2 "over choice" (fun p q -> same (must (p <+> q)) (p <+> must q))
                    law1K "over sequencing" (fun p k -> same (must (p >>= k)) (must p >>= (k >> must)))
                    law2K "right distributivity with must" (fun p q k ->
                        same ((p <+> q) >>= (k >> must)) ((p >>= (k >> must)) <+> (q >>= (k >> must))))
                ]
            )
            testList (
                "quiet, label and opaque",
                [
                    law2K "quiet over choice and sequencing" (fun p q k ->
                        same (quiet (p <+> q)) (quiet p <+> quiet q)
                        && same (quiet (p >>= k)) (quiet p >>= (k >> quiet)))
                    law2 "label over choice" (fun p q -> same (label "L" (p <+> q)) (label "L" p <+> label "L" q))
                    law1 "label commutes with must" (fun p -> same (label "L" (must p)) (must (label "L" p)))
                    law1 "the outer label wins" (fun p -> same (label "L" (label "M" p)) (label "L" p))
                    law1 "quiet cancels label" (fun p ->
                        same (quiet (label "L" p)) (quiet p) && same (label "L" (quiet p)) (quiet p))
                    law2 "opaque over choice" (fun p q -> same (opaque "L" (p <+> q)) (opaque "L" p <+> opaque "L" q))
                    law1 "opaque commutes with must" (fun p -> same (opaque "L" (must p)) (must (opaque "L" p)))
                    law1 "a failure of opaque always has a reason" (fun p ->
                        points
                        |> List.forall (fun (w, i) ->
                            match opaque "L" p w i with
                            | log, (Recoverable | Committed) -> log = Some(i, set [ "L" ])
                            | _ -> true))
                ]
            )
            testList (
                "validate",
                [
                    law1 "accepting everything is opaque" (fun p -> same (validate "L" Some p) (opaque "L" p))
                    law1 "two checks are one" (fun p ->
                        let f n = if n = 0 then Some 2 else None
                        let g n = if n = 2 then Some 3 else None

                        same (validate "L" g (validate "M" f p)) (validate "L" (f >> Option.bind g) p))
                ]
            )
            testList (
                "Invariants",
                [
                    law2K "are preserved by combinators" (fun p q k ->
                        invariant (p >>= k)
                        && invariant (p <+> q)
                        && invariant (quiet p)
                        && invariant (label "L" p)
                        && invariant (notFollowedBy p))
                ]
            )
            testList (
                "many",
                [
                    law1 "the loop agrees with the recursive definition" (fun p ->
                        let p = consuming p
                        same (many p) (manySpec p))
                ]
            )
            testList (
                "manyTill",
                [
                    law2 "the loop agrees with the recursive definition" (fun p finish ->
                        let p = consuming p
                        same (manyTill p finish) (manyTillSpec p finish))
                ]
            )
            testList (
                "count",
                [
                    law1 "0 is succeed []" (fun p -> same (count 0 p) (succeed []))
                    law1 "1 is map" (fun p -> same (count 1 p) (map List.singleton p))
                    law1 "a sum of counts is a sequence" (fun p ->
                        same (count 3 p) (map2 (@) (count 1 p) (count 2 p))
                        && same (count 3 p) (map2 (@) (count 2 p) (count 1 p)))
                ]
            )
            testList (
                "chainl1 and chainr1",
                [
                    law2 "agree with their recursive definitions" (fun p op ->
                        let op = toOperator (consuming op)
                        same (chainl1 p op) (chainl1Spec p op) && same (chainr1 p op) (chainr1Spec p op))
                ]
            )
            testList (
                "makeExprParser",
                [
                    law2 "one level is chainl1 or chainr1 with labelled operators" (fun p op ->
                        let op = toOperator (consuming op)
                        let expression operator = makeExprParser p [ [ operator op ] ]

                        same (expression InfixL) (chainl1 p (label "operator" op))
                        && same (expression InfixR) (chainr1 p (label "operator" op)))
                ]
            )
        ]
    )
