/// Checks that parsing leaves nothing in the process dictionary, where Fable keeps the contents of refs and arrays
/// on BEAM. A process that parses again and again would otherwise use more and more memory.
module Sectio.Tests.ProcessDictionary

#if FABLE_COMPILER_BEAM
open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio

let private size () : int =
    Fable.Core.BeamInterop.emitErlExpr () "erlang:length(erlang:get())"

let rec private repeat (n: int) (f: unit -> unit) : unit =
    if n > 0 then
        f ()
        repeat (n - 1) f

/// The input is converted once, before counting, because that array belongs to the caller and stays.
/// This must happen in the test itself: every test has a process of its own, which cannot see other arrays.
let private leavesNothing (name: string) (input: string) (f: Scalar[] -> unit) =
    test (
        name,
        fun _ ->
            let input = (Scalar.tryOfString input).Value
            let before = size ()
            repeat 10 (fun () -> f input)
            assertThat (size ()) (isEqualTo before)
    )

let private parsing (name: string) (p: unit -> Parser<Scalar, 'a>) (input: string) (succeeds: bool) =
    leavesNothing name input (fun input ->
        if (Parser.runAll (p ()) input).IsOk <> succeeds then
            failwith "unexpected outcome")

let tests =
    testList (
        "Process dictionary",
        [
            parsing "a success" (fun () -> Parser.item) "a" true
            parsing "a failure" (fun () -> Parser.expected "x": Parser<Scalar, unit>) "a" false
            parsing "a committed failure" (fun () -> Parser.abort<Scalar, unit>) "a" false
            leavesNothing "EmptyRepetition" "" (fun input ->
                let raised =
                    try
                        Parser.runPrefix (Parser.many (Parser.succeed ())) input |> ignore
                        false
                    with EmptyRepetition _ ->
                        true

                if not raised then
                    failwith "EmptyRepetition was not raised")
            parsing "Text.number" (fun () -> Text.number) "1.5e-3" true
            parsing "Text.number out of range" (fun () -> Text.number) "1e999" false
            parsing "Text.string" (fun () -> Text.string "let") "lex" false
            test (
                "bytes",
                fun _ ->
                    let input = [| 1uy; 2uy |]
                    let before = size ()
                    repeat 10 (fun () -> Parser.runPrefix Parser.item input |> ignore)
                    assertThat (size ()) (isEqualTo before)
            )
            leavesNothing "Text.runAll, including the conversion" "" (fun _ ->
                if Text.runAll Text.number "1.5" <> Ok 1.5 then
                    failwith "unexpected outcome")
            leavesNothing "Text.runAll, a syntax error" "" (fun _ ->
                if (Text.runAll Text.number "x").IsOk then
                    failwith "unexpected outcome")
            leavesNothing "Text.runPrefix" "" (fun _ ->
                if Text.runPrefix Text.number "1.5x" <> Ok(1.5, 3) then
                    failwith "unexpected outcome")
            leavesNothing "Text.runAll, invalid UTF-8" "" (fun _ ->
                let invalid: string = Fable.Core.BeamInterop.emitErlExpr () "<<97, 255>>"

                if Text.runAll Text.space invalid <> Error(TextError.InvalidUnicode 1) then
                    failwith "unexpected outcome")
            leavesNothing "formatError" "" (fun _ -> formatError (ParseError.Expected(0, set [ "b"; "a" ])) |> ignore)
            leavesNothing "Text.formatError" "" (fun _ ->
                Text.formatError (Some "f") "a\n\tb" (TextError.Syntax(ParseError.Expected(3, set [ "b"; "a" ])))
                |> ignore)
        ]
    )
#endif
