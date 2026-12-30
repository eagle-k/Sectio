/// Example-based tests of Sectio.Text and Parser.makeExprParser. They run on every target.
module Sectio.Tests.Texts

open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Operators

let private scalarsOf (s: string) =
    match Scalar.tryOfString s with
    | Some scalars -> scalars
    | None -> failwith "the input is well-formed"

let private returns name (p: Parser<Scalar, 'a>) input (expected: Result<'a * int, ParseError>) =
    test (name, fun _ -> assertThat (Parser.runPrefix p (scalarsOf input)) (isEqualTo expected))

let private failsAt position labels = Error(Expected(position, set labels))

let private codePoint p = p |>> Scalar.value
let private symbol = Text.symbol Text.space

// ---- A calculator ----

let rec private calculator () : Parser<Scalar, int> = parser {
    let number = Text.lexeme Text.space Text.decimal |>> int
    let infix s f = symbol s |>> fun _ -> f

    return!
        Parser.makeExprParser (Parser.orElse number (Parser.between (symbol "(") (symbol ")") (calculator ()))) [
            [ Operator.Postfix(infix "!" (fun n -> List.fold (*) 1 [ 1..n ])) ]
            [ Operator.InfixR(infix "^" (fun a b -> List.fold (*) 1 (List.replicate b a))) ]
            [ Operator.Prefix(infix "-" (fun n -> -n)) ]
            [ Operator.InfixL(infix "*" (fun a b -> a * b)) ]
            [
                Operator.InfixL(infix "+" (fun a b -> a + b))
                Operator.InfixL(infix "-" (fun a b -> a - b))
            ]
            [ Operator.InfixN(infix "=" (fun a b -> if a = b then 1 else 0)) ]
        ]
}

let private calculates input expected =
    test (
        $"calculator: {input}",
        fun _ -> assertThat (Parser.runAll (Text.space >>. calculator ()) (scalarsOf input)) (isEqualTo expected)
    )

// ---- Strings that are not valid Unicode ----

/// A string with something invalid after the given valid text, followed by "b".
let private invalidAfter (valid: string) : string =
#if FABLE_COMPILER_BEAM
    Fable.Core.BeamInterop.emitErlExpr valid "<<($0)/binary, 255, 98>>"
#else
    // Not (+): on Python, Fable 5.28.0 may replace an unpaired surrogate when strings are joined.
    System.String(Array.append (valid.ToCharArray()) [| char 0xD83D; 'b' |])
#endif

// ---- Lines and columns ----

/// Every string of at most maxLength of these pieces.
let private stringsOf (pieces: string list) (maxLength: int) : string list =
    let longer strings = [
        for s in strings do
            for piece in pieces do
                yield s + piece
    ]

    List.scan (fun strings _ -> longer strings) [ "" ] [ 1..maxLength ]
    |> List.concat

let private lineColumns name s positions expected =
    test (name, fun _ -> assertThat (List.map (Text.tryLineColumn s) positions) (isEqualTo expected))

// ---- Tests ----

let tests =
    testList (
        "Text and expressions",
        [
            returns
                "withSpan inside lexeme leaves out the white space after the token"
                (Text.lexeme Text.space (Parser.withSpan (Text.string "ab")))
                "ab  c"
                (Ok(("ab", 0, 2), 4))
            test (
                "Scalar.toString is the inverse of tryOfString",
                fun _ ->
                    for s in [ ""; "abc"; "a\U0001F600\U00010000\U0010FFFF\uFF5E" ] do
                        assertThat (Scalar.toString (scalarsOf s)) (isEqualTo s)
            )
            returns "char reads one character" (codePoint (Text.char 'a')) "ab" (Ok(0x61, 1))
            returns "char quotes its label" (codePoint (Text.char 'a')) "b" (failsAt 0 [ "'a'" ])
            returns "labels escape invisible characters" (codePoint (Text.char '\n')) "" (failsAt 0 [ "'\\n'" ])
            returns "labels escape the quotation mark" (Text.string "\"") "" (failsAt 0 [ "\"\\\"\"" ])
            returns "string reads all of it" (Text.string "let") "let x" (Ok("let", 3))
            returns "string reports its start" (Text.string "let") "les" (failsAt 0 [ "\"let\"" ])
            returns "string counts scalars" (Text.string "\U0001F600!") "\U0001F600!" (Ok("\U0001F600!", 2))
            returns "an empty string consumes nothing" (Text.string "") "a" (Ok("", 0))
            returns "oneOf reports every character" (codePoint (Text.oneOf "+-")) "a" (failsAt 0 [ "'+'"; "'-'" ])
            returns "noneOf reads other characters" (codePoint (Text.noneOf "other" "ab")) "c" (Ok(0x63, 1))
            returns "noneOf rejects its characters" (codePoint (Text.noneOf "other" "ab")) "b" (failsAt 0 [ "other" ])
            returns "space skips every kind of white space" Text.space " \t\r\n\u00A0\u3000a" (Ok((), 6))
            returns "space is not reported" (Text.space >>. Text.string "a") "" (failsAt 0 [ "\"a\"" ])
            returns "space1 needs some" Text.space1 "a" (failsAt 0 [ "white space" ])
            test (
                "hexDigitChar and hexDigit read every hexadecimal digit",
                fun _ ->
                    for digits in [ "0123456789abcdef"; "0123456789ABCDEF" ] do
                        assertThat
                            (Text.runAll (Parser.many Text.hexDigitChar |>> Scalar.toString) digits)
                            (isEqualTo (Ok digits))

                        assertThat (Text.runAll (Parser.many Text.hexDigit) digits) (isEqualTo (Ok [ 0..15 ]))
            )
            test (
                "hexDigitChar and hexDigit reject other characters",
                fun _ ->
                    let error = Error(TextError.Syntax(Expected(0, set [ "hexadecimal digit" ])))

                    // The neighbours of each range, and a full-width digit and letter.
                    for s in [ ""; "/"; ":"; "@"; "G"; "`"; "g"; "\uFF11"; "\uFF21" ] do
                        assertThat (Text.runAll (codePoint Text.hexDigitChar) s) (isEqualTo error)
                        assertThat (Text.runAll Text.hexDigit s) (isEqualTo error)
            )
            returns "decimal reads digits" Text.decimal "0420x" (Ok(bigint 420, 4))
            returns "decimal reports an integer" Text.decimal "x" (failsAt 0 [ "integer" ])
            test (
                "decimal has no upper limit",
                fun _ ->
                    let result =
                        Parser.runAll Text.decimal (scalarsOf "123456789012345678901234567890")
                        |> Result.map string

                    assertThat result (isEqualTo (Ok "123456789012345678901234567890"))
            )
            returns "float reads a fraction" Text.float "1.25" (Ok(1.25, 4))
            returns "float reads an exponent" Text.float "25e-2" (Ok(0.25, 5))
            returns "float reads both" Text.float "1.5E+3" (Ok(1500.0, 6))
            returns "float leaves an incomplete exponent" Text.float "1.5e" (Ok(1.5, 3))
            returns "float rejects an integer" Text.float "12" (failsAt 2 [ "digit"; "'.'"; "'e'"; "'E'" ])
            returns "float needs digits after the point" Text.float "1." (failsAt 2 [ "digit" ])
            returns
                "float rejects a number that is too large"
                Text.float
                "1e999"
                (failsAt 5 [ "digit"; "number in the range of float" ])
            returns "float rounds a tiny number to zero" Text.float "1e-999" (Ok(0.0, 6))
            returns "float reports a number" Text.float "x" (failsAt 0 [ "number" ])
            returns
                "float does not fall back to an integer when it is too large"
                (Parser.orElse Text.float (Text.decimal |>> fun _ -> 0.0))
                "1e999"
                (failsAt 5 [ "digit"; "number in the range of float" ])
            returns "number reads an integer" Text.number "12" (Ok(12.0, 2))
            returns "number reads a fraction and an exponent" Text.number "1.5e3" (Ok(1500.0, 5))
            returns "number leaves an incomplete fraction" Text.number "1." (Ok(1.0, 1))
            returns "number leaves an incomplete exponent" Text.number "1e" (Ok(1.0, 1))
            returns "number reports a number" Text.number "x" (failsAt 0 [ "number" ])
            returns
                "number rejects an integer that is too large"
                Text.number
                ("1" + String.replicate 400 "0")
                (failsAt 401 [ "digit"; "'.'"; "'e'"; "'E'"; "number in the range of float" ])
            returns
                "number rejects an exponent that is too large"
                Text.number
                "1e999"
                (failsAt 5 [ "digit"; "number in the range of float" ])
            returns
                "number reads the largest float"
                Text.number
                "1.7976931348623157e308"
                (Ok(System.Double.MaxValue, 22))
            returns "signed negates" (Text.signed Text.space Text.decimal) "- 5" (Ok(bigint -5, 3))
            returns "signed accepts plus" (Text.signed (Parser.succeed ()) Text.float) "+0.5" (Ok(0.5, 4))
            returns "signed accepts no sign" (Text.signed Text.space Text.decimal) "5" (Ok(bigint 5, 1))
            test (
                "Text.runAll reads a whole string",
                fun _ ->
                    assertThat (Text.runAll (Text.string "\U0001F600!") "\U0001F600!") (isEqualTo (Ok "\U0001F600!"))
            )
            test (
                "Text.runAll reports input that is left over as a syntax error",
                fun _ ->
                    assertThat
                        (Text.runAll (Text.string "\U0001F600") "\U0001F600!")
                        (isEqualTo (Error(TextError.Syntax(Expected(1, set [ "end of input" ])))))
            )
            test (
                "Text.runPrefix returns the position in scalars",
                fun _ ->
                    assertThat
                        (Text.runPrefix (Text.string "\U0001F600") "\U0001F600!")
                        (isEqualTo (Ok("\U0001F600", 1)))
            )
            test (
                "Text.runPrefix reports a syntax error",
                fun _ ->
                    assertThat
                        (Text.runPrefix (Text.string "a") "b")
                        (isEqualTo (Error(TextError.Syntax(Expected(0, set [ "\"a\"" ])))))
            )
            test (
                "invalid Unicode is not a syntax error",
                fun _ ->
                    for valid, position in [ "", 0; "a\U0001F600", 2 ] do
                        let s = invalidAfter valid
                        assertThat (Scalar.tryOfString s).IsNone isTrue
                        // This parser would fail at once, and the next one would stop before the invalid part.
                        assertThat
                            (Text.runAll (Text.string "x") s)
                            (isEqualTo (Error(TextError.InvalidUnicode position)))

                        assertThat
                            (Text.runPrefix (Text.string valid) s)
                            (isEqualTo (Error(TextError.InvalidUnicode position)))
            )
            lineColumns "tryLineColumn of an empty string" "" [ -1; 0; 1 ] [ None; Some(1, 1); None ]
            lineColumns "tryLineColumn after \\r\\n" "a\r\nb" [ -1 .. 5 ] [
                None
                Some(1, 1)
                Some(1, 2)
                Some(1, 3)
                Some(2, 1)
                Some(2, 2)
                None
            ]
            lineColumns "tryLineColumn after \\n and \\r" "\n\r\r\n" [ 0..5 ] [
                Some(1, 1)
                Some(2, 1)
                Some(3, 1)
                Some(3, 2)
                Some(4, 1)
                None
            ]
            lineColumns "tryLineColumn counts scalars, also for tabs" "\t\U0001F600b" [ 0..4 ] [
                Some(1, 1)
                Some(1, 2)
                Some(1, 3)
                Some(1, 4)
                None
            ]
            lineColumns "tryLineColumn does not end lines at other characters" "\u000B\u0085\u2028" [ 3 ] [ Some(1, 4) ]
            lineColumns "tryLineColumn stops at invalid Unicode" (invalidAfter "a\n\U0001F600") [ 0..5 ] [
                Some(1, 1)
                Some(1, 2)
                Some(2, 1)
                Some(2, 2)
                None
                None
            ]
            test (
                "tryLineColumn increases with the position",
                fun _ ->
                    for s in stringsOf [ "a"; "\n"; "\r"; "\U0001F600" ] 5 do
                        let length = List.length (List.ofArray (scalarsOf s))
                        let results = List.map (Text.tryLineColumn s) [ 0..length ]

                        let increases =
                            List.pairwise results
                            |> List.forall (function
                                | Some(line, column), Some(line', column') ->
                                    line < line' || (line = line' && column < column')
                                | _ -> false)

                        if not increases then
                            failwith $"not increasing: {results}"

                        assertThat (Text.tryLineColumn s (length + 1)) (isEqualTo None)
            )
#if FABLE_COMPILER_BEAM
            test (
                "UTF-8 that ends in the middle of a character is invalid Unicode",
                fun _ ->
                    // "a", then the first two of the four bytes of an emoji.
                    let s: string = Fable.Core.BeamInterop.emitErlExpr () "<<97, 240, 159>>"
                    assertThat (Text.runAll (Text.string "a") s) (isEqualTo (Error(TextError.InvalidUnicode 1)))
            )
#endif
            calculates " 1 + 2 * 3" (Ok 7)
            calculates "(1 + 2) * 3" (Ok 9)
            calculates "10 - 3 - 2" (Ok 5)
            calculates "2 ^ 3 ^ 2" (Ok 512)
            calculates "-2 ^ 2" (Ok -4)
            calculates "3! * 2" (Ok 12)
            calculates "1 + 1 = 2" (Ok 1)
            calculates "1 = 1 = 1" (failsAt 6 [ "\"!\""; "operator"; "end of input" ])
            calculates "1 2" (failsAt 2 [ "\"!\""; "operator"; "end of input" ])
            calculates "1 + 2 3" (failsAt 6 [ "\"!\""; "operator"; "end of input" ])
            calculates "2 ^ 3 4" (failsAt 6 [ "\"!\""; "operator"; "end of input" ])
            calculates "2 * " (failsAt 4 [ "\"-\""; "integer"; "\"(\"" ])
        ]
    )
