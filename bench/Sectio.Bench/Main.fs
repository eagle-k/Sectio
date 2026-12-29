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
    // Built once, outside the measured functions: building a grammar takes long enough to hide how fast it parses.
    let reference = JsonGrammar.WithReference.createParser ()
    let sectio = JsonGrammar.WithSectio.createParser ()
    checkSame "JSON" (reference input) (sectio input)

    runBenches [
        benchList (
            "JSON",
            [
                baseline ("Reference", fun () -> reference input)
                bench ("Sectio", fun () -> sectio input)
            ]
        )
    ]
