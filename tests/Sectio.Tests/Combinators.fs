/// Example-based tests of the combinators, and helpers shared with the laws.
module Sectio.Tests.Combinators

open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Reference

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
                    let p, q = succeed 0, succeed 1
                    let k n : P<char, int> = if n = 0 then empty else succeed n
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
                    assertThat (invariant position) isTrue
                    assertThat (invariant (succeed 0)) isTrue
                    assertThat (invariant (expected "x": P<char, int>)) isTrue
            )
            test (
                "many detects repetition without consumption",
                fun _ ->
                    let detected =
                        try
                            many (succeed 0: P<char, int>) [||] 0 |> ignore
                            None
                        with EmptyRepetition i ->
                            Some i

                    assertThat detected (isEqualTo (Some 0))
            )
            test (
                "notFollowedBy leaves no log and lets a committed failure through",
                fun _ ->
                    let a = satisfy "a" ((=) 'a')
                    assertThat (notFollowedBy a [||] 0) (isEqualTo (None, Success((), 0)))
                    assertThat (notFollowedBy (abort: P<char, int>) [||] 0) (isEqualTo (None, Committed))
            )
            test (
                "some requires at least one success",
                fun _ ->
                    let a = satisfy "a" ((=) 'a')
                    assertThat (runAll (some a) [| 'a'; 'a' |]) (isEqualTo (Ok [ 'a'; 'a' ]))
                    assertThat (runAll (some a) [||]) (isEqualTo (Error(Expected(0, set [ "a" ]))))
            )
            test (
                "labels are ordered by code point",
                fun _ ->
                    // In UTF-16, U+1F600 starts with the unit 0xD83D, which is below U+FF5E.
                    let sorted = [
                        ""
                        "B"
                        "a"
                        "aa"
                        "a\uFF5E"
                        "a\U0001F600"
                        "b"
                        "é"
                        "\uFF5E"
                        // The high surrogate changes between these two: D800 DFFF, then D801 DC00.
                        "\U000103FF"
                        "\U00010400"
                        "\U0001F600"
                        "\U0001F601"
                    ]

                    assertThat (sortLabels (set (List.rev sorted))) (isEqualTo sorted)

                    for i, a in List.indexed sorted do
                        for j, b in List.indexed sorted do
                            assertThat (sign (compareLabels a b)) (isEqualTo (sign (i - j)))
            )
            test (
                "formatError lists labels by code point",
                fun _ ->
                    assertThat
                        (formatError (Expected(3, set [ "\U0001F600"; "\uFF5E"; "a"; "B" ])))
                        (isEqualTo "position 3: expected B or a or \uFF5E or \U0001F600")
            )
        ]
    )
