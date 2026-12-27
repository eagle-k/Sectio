module Sectio.Tests.Main

open Scriptorium.Nib.Assertion
open Sectio
open type Scriptorium.Quill.Test
open type Scriptorium.Quill.Runner

[<EntryPoint>]
let main _ =
    runTests [
        testList (
            "Say",
            [
                test ("hello completes", fun _ -> assertThat (Say.hello "Sectio") (isEqualTo ()))
            ]
        )
    ]
