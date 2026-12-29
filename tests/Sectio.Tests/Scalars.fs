/// Tests of Scalar, the token type for text.
module Sectio.Tests.Scalars

open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Reference

let private scalar codePoint =
    match Scalar.tryCreate codePoint with
    | Some s -> s
    | None -> failwith $"{codePoint} is not a scalar value"

let private codePointsOf s =
    Scalar.tryOfString s |> Option.map (Array.map Scalar.value >> Array.toList)

let tests =
    testList (
        "Scalars",
        [
            test (
                "tryCreate accepts exactly the scalar values",
                fun _ ->
                    for n in [ 0; 0x61; 0xD7FF; 0xE000; 0xFFFF; 0x10000; 0x10FFFF ] do
                        assertThat (Scalar.tryCreate n |> Option.map Scalar.value) (isEqualTo (Some n))

                    for n in [ -1; 0xD800; 0xDBFF; 0xDC00; 0xDFFF; 0x110000 ] do
                        assertThat (Scalar.tryCreate n |> Option.map Scalar.value) (isEqualTo None)
            )
            test (
                "scalars are compared by code point",
                fun _ ->
                    assertThat (scalar 0x61 = scalar 0x61) isTrue
                    assertThat (scalar 0x61 = scalar 0x62) isFalse

                    let sorted = [ 0x61; 0xFFFF; 0x10000; 0x1F600 ]
                    let labels = sorted |> List.rev |> List.map scalar |> set
                    assertThat (labels |> Set.toList |> List.map Scalar.value) (isEqualTo sorted)
            )
            test (
                "tryOfString joins surrogate pairs",
                fun _ ->
                    assertThat (codePointsOf "") (isEqualTo (Some []))

                    assertThat
                        (codePointsOf "a\U0001F600\U00010000\U0010FFFF\uFF5E")
                        (isEqualTo (Some [ 0x61; 0x1F600; 0x10000; 0x10FFFF; 0xFF5E ]))
            )
            // Strings on BEAM are UTF-8, which cannot represent surrogates.
#if !FABLE_COMPILER_BEAM
            test (
                "tryOfString rejects unpaired surrogates",
                fun _ ->
                    for units in
                        [
                            [ 0xD83D ]
                            [ 0xDE00 ]
                            [ 0x61; 0xD83D; 0x62 ]
                            [ 0xDE00; 0xD83D ]
                            [ 0xD83D; 0xD83D ]
                            [ 0xD83D; 0xD83D; 0xDE00 ]
                        ] do
                        // Not String.concat: on Python, Fable 5.28.0 turns an unpaired surrogate into U+FFFD there.
                        let s = System.String(units |> List.map char |> List.toArray)
                        assertThat (codePointsOf s) (isEqualTo None)
            )
#endif
            test (
                "positions count scalars",
                fun _ ->
                    let face = satisfy "face" (fun t -> Scalar.value t = 0x1F600)

                    match Scalar.tryOfString "\U0001F600\U0001F600!" with
                    | Some w ->
                        assertThat
                            (runAll (some face) w |> Result.map List.length)
                            (isEqualTo (Error(Expected(2, set [ "face"; "end of input" ]))))
                    | None -> failwith "the input is well-formed"
            )
        ]
    )
