module Sectio.Bench.Main

open Sectio
open type Scriptorium.Hourglass.Bench
open type Scriptorium.Hourglass.Runner

/// A parser that is fast because it is wrong, or because it stopped at an error, must not be measured.
let private checkSame name (expected: Result<'a, ParseError>) (actual: Result<'a, ParseError>) =
    let isSame =
        match expected with
        | Ok _ -> expected = actual
        | Error _ -> false

    if not isSame then
        failwith $"{name}: the reference implementation failed, or Sectio does not agree with it"

[<EntryPoint>]
let main _ =
    let input = JsonGrammar.input
    checkSame "JSON" (JsonGrammar.WithReference.parse input) (JsonGrammar.WithSectio.parse input)

    runBenches [
        benchList (
            "JSON",
            [
                baseline ("Reference", fun () -> JsonGrammar.WithReference.parse input)
                bench ("Sectio", fun () -> JsonGrammar.WithSectio.parse input)
            ]
        )
    ]
