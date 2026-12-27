/// Example-based tests of the combinators, and helpers shared with the laws.
module Sectio.Tests.Combinators

open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio

// ---- Helpers ----

let inputs = [ ""; "a"; "aa" ] |> List.map (fun s -> s.ToCharArray())

let points = [
    for w in inputs do
        for i in 0 .. w.Length -> w, i
]

let same (p: P<char, 'a>) (q: P<char, 'a>) =
    points |> List.forall (fun (w, i) -> p w i = q w i)

let (<+>) p q = orElse p q
let (>>=) p k = bind p k

let invariant (p: P<char, 'a>) =
    points
    |> List.forall (fun (w, i) ->
        let log, r = p w i

        (match r with
         | Success(_, j) -> i <= j && j <= w.Length
         | _ -> true)
        && (match log with
            | Some(k, x) -> i <= k && k <= w.Length && not x.IsEmpty
            | None -> true))

// ---- Tests ----

let tests =
    testList (
        "Combinators",
        [
            test (
                "right distributivity of choice does not hold",
                fun _ ->
                    // Once p succeeds, a failure of k does not backtrack into q.
                    let p, q = pure' 0, pure' 1
                    let k n : P<char, int> = if n = 0 then empty else pure' n
                    assertThat (same ((p <+> q) >>= k) ((p >>= k) <+> (q >>= k))) isFalse
            )
            test (
                "label on expected and empty",
                fun _ ->
                    assertThat (same (label "L" (expected "M"): P<char, int>) (expected "L")) isTrue
                    assertThat (same (label "L" empty: P<char, int>) empty) isTrue
            )
            test (
                "invariants hold for primitives",
                fun _ ->
                    assertThat (invariant item) isTrue
                    assertThat (invariant (pure' 0)) isTrue
                    assertThat (invariant (expected "x": P<char, int>)) isTrue
            )
            test (
                "many detects repetition without consumption",
                fun _ ->
                    let detected =
                        try
                            many (pure' 0: P<char, int>) [||] 0 |> ignore
                            None
                        with EmptyRepetition i ->
                            Some i

                    assertThat detected (isEqualTo (Some 0))
            )
            test (
                "not' leaves no log and lets a committed failure through",
                fun _ ->
                    let a = satisfy "a" ((=) 'a')
                    assertThat (not' a [||] 0) (isEqualTo (None, Success((), 0)))
                    assertThat (not' (abort: P<char, int>) [||] 0) (isEqualTo (None, Committed))
            )
            test (
                "some requires at least one success",
                fun _ ->
                    let a = satisfy "a" ((=) 'a')
                    assertThat (runAll (some a) [| 'a'; 'a' |]) (isEqualTo (Ok [ 'a'; 'a' ]))
                    assertThat (runAll (some a) [||]) (isEqualTo (Error(Expected(0, set [ "a" ]))))
            )
        ]
    )
