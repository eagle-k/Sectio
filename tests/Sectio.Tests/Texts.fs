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

// ---- Error messages ----

let private formats name source s error expected =
    test ($"formatError: {name}", fun _ -> assertThat (Text.formatError source s error) (isEqualTo expected))

let private expectedAt position labels =
    TextError.Syntax(Expected(position, set labels))

/// The whole message, line by line, for an error at the position without a name.
let private shows name s position (expected: string list) =
    formats name None s (expectedAt position [ "x" ]) (String.concat "\n" expected)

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
            formats
                "a name, a line and a caret"
                (Some "example.json")
                "{\n  \"name\": \"a\",\n  \"age\": 12.,\n}"
                (expectedAt 29 [ "digit" ])
                "example.json:3:13: expected digit\n  |\n3 |   \"age\": 12.,\n  |             ^"
            formats
                "labels are sorted by code point"
                None
                "a"
                (expectedAt 0 [ "\U0001F600"; "\uFF5E"; "b"; "B" ])
                "1:1: expected B or b or \uFF5E or \U0001F600\n  |\n1 | a\n  | ^"
            formats "Unexplained" None "a" (TextError.Syntax Unexplained) "parsing failed"
            formats "Unexplained with a name" (Some "f") "a" (TextError.Syntax Unexplained) "f: parsing failed"
            formats
                "invalid Unicode"
                None
                (invalidAfter "a\n\U0001F600")
                (TextError.InvalidUnicode 3)
                "2:2: invalid Unicode"
            formats
                "invalid Unicode with a name"
                (Some "f")
                (invalidAfter "")
                (TextError.InvalidUnicode 0)
                "f:1:1: invalid Unicode"
            formats
                "invalid Unicode at an unknown position"
                (Some "f")
                "a"
                (TextError.InvalidUnicode 17)
                "f: position 17: invalid Unicode"
            formats
                "invalid Unicode at an unknown position without a name"
                None
                "a"
                (TextError.InvalidUnicode 17)
                "position 17: invalid Unicode"
            formats "beyond the end" (Some "f") "a" (expectedAt 2 [ "x"; "y" ]) "f: position 2: expected x or y"
            formats "a negative position" None "a" (expectedAt -1 [ "x" ]) "position -1: expected x"
            formats
                "no line from a string with invalid Unicode"
                None
                (invalidAfter "a")
                (expectedAt 0 [ "x" ])
                "1:1: expected x"
            formats
                "the name and the labels are not changed"
                (Some "\u001B\u202E\n")
                "\u001B"
                (expectedAt 0 [ "\u0007\u2028" ])
                "\u001B\u202E\n:1:1: expected \u0007\u2028\n  |\n1 | \uFFFD\n  | ^"

            shows "an empty string" "" 0 [ "1:1: expected x"; "  |"; "1 | "; "  | ^" ]
            shows "an empty line" "a\n\nb" 2 [ "2:1: expected x"; "  |"; "2 | "; "  | ^" ]
            shows "the end" "a\nbc" 4 [ "2:3: expected x"; "  |"; "2 | bc"; "  |   ^" ]
            shows "the end after \\n" "a\n" 2 [ "2:1: expected x"; "  |"; "2 | "; "  | ^" ]
            shows "at \\n" "a\nb" 1 [ "1:2: expected x"; "  |"; "1 | a"; "  |  ^" ]
            shows "at \\r" "a\rb" 1 [ "1:2: expected x"; "  |"; "1 | a"; "  |  ^" ]
            shows "after \\r" "a\rb" 2 [ "2:1: expected x"; "  |"; "2 | b"; "  | ^" ]
            shows "at the \\r of \\r\\n" "a\r\nb" 1 [ "1:2: expected x"; "  |"; "1 | a"; "  |  ^" ]
            shows "at the \\n of \\r\\n" "a\r\nb" 2 [ "1:3: expected x"; "  |"; "1 | a"; "  |   ^" ]
            shows "after \\r\\n" "a\r\nb" 3 [ "2:1: expected x"; "  |"; "2 | b"; "  | ^" ]
            shows "line 10" (String.replicate 9 "\n" + "abc") 10 [ "10:2: expected x"; "   |"; "10 | abc"; "   |  ^" ]
            shows "line 123" (String.replicate 122 "\n" + "abc\nd") 123 [
                "123:2: expected x"
                "    |"
                "123 | abc"
                "    |  ^"
            ]
            shows "tabs" "\ta\tb\tc" 3 [ "1:4: expected x"; "  |"; "1 | \ta\tb\tc"; "  | \t \t^" ]
            shows "characters outside ASCII" "日本\U0001F600e\u0301!" 5 [
                "1:6: expected x"
                "  |"
                "1 | 日本\U0001F600e\u0301!"
                "  |      ^"
            ]
            test (
                "formatError replaces exactly the characters that disturb the layout",
                fun _ ->
                    let ranges = [
                        0x00, 0x08
                        0x0B, 0x0C
                        0x0E, 0x1F
                        0x7F, 0x9F
                        0x061C, 0x061C
                        0x200E, 0x200F
                        0x2028, 0x202E
                        0x2066, 0x2069
                    ]

                    let candidates =
                        [ 0x00..0x09 ]
                        @ [ 0x0B; 0x0C ]
                        @ [ 0x0E..0xA0 ]
                        @ [ 0x061B..0x061D ]
                        @ [ 0x200D..0x2010 ]
                        @ [ 0x2027..0x202F ]
                        @ [ 0x2065..0x206A ]

                    for n in candidates do
                        let c = Scalar.toString [ (Scalar.tryCreate n).Value ]
                        let replaced = List.exists (fun (first, last) -> first <= n && n <= last) ranges
                        let shown = if replaced then "\uFFFD" else c
                        let blank = if n = 0x09 then "\t" else " "

                        assertThat
                            (Text.formatError None ("a" + c + "b") (expectedAt 2 [ "x" ]))
                            (isEqualTo $"1:3: expected x\n  |\n1 | a{shown}b\n  |  {blank}^")
            )
            test (
                "formatError shows 40 scalar values on each side",
                fun _ ->
                    // Emoji, because their length in a string differs between targets.
                    let left n =
                        "\t" + String.replicate (n - 1) "\U0001F600"

                    let right n =
                        String.replicate (n - 1) "\U0001F601" + "z"

                    let check before after lineEnd source blanks =
                        let s = "first\n" + left before + right after + lineEnd + "last"

                        assertThat
                            (Text.formatError None s (expectedAt (6 + before) [ "x" ]))
                            (isEqualTo $"2:{before + 1}: expected x\n  |\n2 | {source}\n  | {blanks}^")

                    let cutLeft = "\u2026" + String.replicate 40 "\U0001F600"
                    let cutRight = String.replicate 40 "\U0001F601" + "\u2026"
                    let spaces n = String.replicate n " "

                    for lineEnd in [ "\n"; "\r"; "\r\n" ] do
                        check 40 40 lineEnd (left 40 + right 40) ("\t" + spaces 39)
                        check 41 40 lineEnd (cutLeft + right 40) (spaces 41)
                        check 40 41 lineEnd (left 40 + cutRight) ("\t" + spaces 39)
                        check 41 41 lineEnd (cutLeft + cutRight) (spaces 41)
            )
            // The \r before the position does not count as one of the 40.
            shows "40 characters before \\r\\n" (String.replicate 40 "a" + "\r\n") 41 [
                "1:42: expected x"
                "  |"
                "1 | " + String.replicate 40 "a"
                "  | " + String.replicate 41 " " + "^"
            ]
            shows "41 characters before \\r\\n" (String.replicate 41 "a" + "\r\n") 42 [
                "1:43: expected x"
                "  |"
                "1 | \u2026" + String.replicate 40 "a"
                "  | " + String.replicate 42 " " + "^"
            ]
            shows "a very long line" (String.replicate 100000 "a") 50000 [
                "1:50001: expected x"
                "  |"
                "1 | \u2026" + String.replicate 80 "a" + "\u2026"
                "  | " + String.replicate 41 " " + "^"
            ]
            test (
                "formatError after runAll",
                fun _ ->
                    let s = "1 +\n  x"

                    match Text.runAll (Text.space >>. calculator ()) s with
                    | Ok _ -> failwith "unexpected outcome"
                    | Error error ->
                        assertThat
                            (Text.formatError (Some "calc") s error)
                            (isEqualTo "calc:2:3: expected \"(\" or \"-\" or integer\n  |\n2 |   x\n  |   ^")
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
