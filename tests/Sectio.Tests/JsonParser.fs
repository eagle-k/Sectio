/// A JSON parser that follows RFC 8259, written with Sectio.Text as a user of the library would write it.
/// Not named Json, because Fable would write json.py, which hides the module json of Python.
module Sectio.Tests.JsonParser

open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Operators

type private Json =
    | Null
    | Bool of bool
    | Number of float
    | String of string
    | Array of Json list
    /// All members in their original order. The RFC does not say what repeated names mean, so they are kept.
    | Object of (string * Json) list

// ---- White space (section 2) ----

/// Not Text.space: JSON allows only these four characters, not all of Unicode's white space.
let private space = Parser.quiet (Parser.skipMany (Text.oneOf " \t\n\r"))

let private lexeme p = Text.lexeme space p
let private symbol = Text.symbol space

// ---- Numbers (section 6) ----

/// Text.number allows leading zeros, but JSON does not.
let private noLeadingZero =
    Parser.orElse
        (Parser.notFollowedBy (Text.char '0' >>. Text.digitChar))
        (Text.char '0' >>. Parser.must (Parser.expected "no digit after a leading zero"))

/// Not Text.signed: it also allows a plus sign.
/// A number that is too large for a float is an error. Section 9 allows such limits.
let private number = parser {
    let! negative = Parser.option false (Text.char '-' |>> fun _ -> true)
    do! noLeadingZero
    let! x = Text.number
    return if negative then -x else x
}

// ---- Strings (section 7) ----

let private hexDigit =
    Parser.satisfy "hexadecimal digit" (fun scalar ->
        let n = Scalar.value scalar
        (0x30 <= n && n <= 0x39) || (0x41 <= n && n <= 0x46) || (0x61 <= n && n <= 0x66))
    |>> fun scalar ->
        let n = Scalar.value scalar

        if n <= 0x39 then n - 0x30
        elif n <= 0x46 then n - 0x41 + 10
        else n - 0x61 + 10

/// The number after \u.
let private codeUnit = parser {
    let! a = hexDigit
    let! b = hexDigit
    let! c = hexDigit
    let! d = hexDigit
    return ((a * 16 + b) * 16 + c) * 16 + d
}

let private scalarOr (label: string) (codePoint: int) : Parser<Scalar, Scalar> =
    match Scalar.tryCreate codePoint with
    | Some scalar -> Parser.succeed scalar
    | None -> Parser.expected label

let private lowSurrogate =
    Parser.opaque
        "escape of a low surrogate"
        (parser {
            let! low = Text.string "\\u" >>. codeUnit

            return!
                if 0xDC00 <= low && low <= 0xDFFF then
                    Parser.succeed low
                else
                    Parser.empty
        })

/// Characters outside the Basic Multilingual Plane are written as two escapes, a surrogate pair.
/// An unpaired surrogate is an error, because no Unicode string can contain it. The grammar of the RFC allows it,
/// but section 8.2 calls the results unpredictable, and section 9 allows limits on the contents of strings.
let private unicodeEscape = parser {
    let! unit = Text.char 'u' >>. codeUnit

    if 0xD800 <= unit && unit <= 0xDBFF then
        let! low = lowSurrogate
        return! scalarOr "surrogate pair" (0x10000 + (unit - 0xD800) * 0x400 + (low - 0xDC00))
    else
        return! scalarOr "escape of a high surrogate before that of a low one" unit
}

let private escape =
    let simple (c: char) (codePoint: int) =
        Text.char c >>. scalarOr "character" codePoint

    Text.char '\\'
    >>. Parser.label
            "escape sequence"
            (Parser.choice [
                Text.oneOf "\"\\/"
                simple 'b' 0x08
                simple 'f' 0x0C
                simple 'n' 0x0A
                simple 'r' 0x0D
                simple 't' 0x09
                unicodeEscape
            ])

/// Control characters must be escaped. Only U+0000 to U+001F count as such, so U+007F is allowed.
let private unescaped =
    Parser.satisfy "character" (fun scalar ->
        let n = Scalar.value scalar
        n >= 0x20 && n <> 0x22 && n <> 0x5C)

let private quotedString =
    let quote = Text.char '"'

    Parser.between quote quote (Parser.many (Parser.orElse unescaped escape))
    |>> Scalar.toString
    |> lexeme

// ---- Values (sections 3 to 5) ----

/// How deeply arrays and objects can be nested. Section 9 allows such a limit. Without one, deep input overflows
/// the stack, which on .NET ends the whole process. The limit is this low because of Python: a nested object takes
/// 17 stack frames there, and Python allows 1000 in total by default, including those of the caller.
let private maxDepth = 32

/// depth is the number of arrays and objects around the value.
let rec private value (depth: int) : Parser<Scalar, Json> = parser {
    let comma = symbol ","

    let field = parser {
        let! name = quotedString
        let! _ = symbol ":"
        let! x = value (depth + 1)
        return name, x
    }

    let tooDeep =
        Text.oneOf "[{"
        >>. Parser.must (Parser.expected $"at most {maxDepth} levels of nesting")

    return!
        Parser.choice [
            if depth = maxDepth then
                tooDeep
            symbol "null" |>> fun _ -> Null
            symbol "true" |>> fun _ -> Bool true
            symbol "false" |>> fun _ -> Bool false
            lexeme number |>> Number
            quotedString |>> String
            Parser.between (symbol "[") (symbol "]") (Parser.sepBy (value (depth + 1)) comma)
            |>> Array
            Parser.between (symbol "{") (symbol "}") (Parser.sepBy field comma) |>> Object
        ]
}

/// A JSON text is any value, not only an object or an array.
let private parse (s: string) : Result<Json, TextError> = Text.runAll (space >>. value 0) s

// ---- Tests ----

let private reads name input expected =
    test (name, fun _ -> assertThat (parse input) (isEqualTo (Ok expected)))

let private failsAt name input position labels =
    test (name, fun _ -> assertThat (parse input) (isEqualTo (Error(TextError.Syntax(Expected(position, set labels))))))

/// For characters that are hard to read in a literal, and for U+FFFF, which Fable 5.28.0 copies into the Erlang code
/// as it is, although Erlang does not accept it there.
let private ofCodePoints (codePoints: int list) : string =
    codePoints |> List.choose Scalar.tryCreate |> Scalar.toString

let private quotedCodePoints (codePoints: int list) : string = "\"" + ofCodePoints codePoints + "\""

/// Not matched directly in rejects: on Python, Fable 5.28.0 drops branches that return unit.
let private isSyntaxError result =
    match result with
    | Error(TextError.Syntax _) -> true
    | _ -> false

let private rejects name inputs =
    test (
        name,
        fun _ ->
            for input in inputs do
                if not (isSyntaxError (parse input)) then
                    failwith $"not rejected as a syntax error: {input}"
    )

let private startOfValue = [
    "\"null\""
    "\"true\""
    "\"false\""
    "'-'"
    "number"
    "'\"'"
    "\"[\""
    "\"{\""
]

let tests =
    testList (
        "JSON (RFC 8259)",
        [
            reads
                "nested values"
                """ { "a" : [1, -2.5, 1e3], "b\n\"": {"c": null}, "d": [true, false], "e": [], "f": {} } """
                (Object [
                    "a", Array [ Number 1.0; Number -2.5; Number 1000.0 ]
                    "b\n\"", Object [ "c", Null ]
                    "d", Array [ Bool true; Bool false ]
                    "e", Array []
                    "f", Object []
                ])
            reads "a text can be any value" "\"a\"" (String "a")
            reads "all four kinds of white space" " \t\r\n[ \t\r\n1 \t\r\n] \t\r\n" (Array [ Number 1.0 ])
            reads
                "repeated names are kept in order"
                """{"a":1,"b":2,"a":3}"""
                (Object [ "a", Number 1.0; "b", Number 2.0; "a", Number 3.0 ])
            reads
                "every form of number"
                "[0, 10, -1, 0.5, 1.50, 0e1, 1E2, 1e+2, 25e-2, -1.5E-1]"
                (Array(List.map Number [ 0.0; 10.0; -1.0; 0.5; 1.5; 0.0; 100.0; 100.0; 0.25; -0.15 ]))
            test (
                "negative zero",
                // Not compared with 0.0, because the targets disagree on whether the two are equal.
                fun _ -> assertThat (parse "-0").IsOk isTrue
            )
            reads
                "simple escapes"
                "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\""
                (String(ofCodePoints [ 0x22; 0x5C; 0x2F; 0x08; 0x0C; 0x0A; 0x0D; 0x09 ]))
            reads
                "Unicode escapes in either case"
                "\"\\u0041\\u00e9\\u00E9\\uFFFF\""
                (String(ofCodePoints [ 0x41; 0xE9; 0xE9; 0xFFFF ]))
            reads "escaped control characters" "\"\\u0000\\u001f\"" (String(ofCodePoints [ 0; 0x1F ]))
            reads
                "surrogate pairs"
                "\"\\uD83D\\uDE00\\ud800\\udc00\\uDBFF\\uDFFF\""
                (String "\U0001F600\U00010000\U0010FFFF")
            reads
                "characters that need no escape"
                (quotedCodePoints [ 0x2F; 0x7F; 0x2028; 0x1F600 ])
                (String(ofCodePoints [ 0x2F; 0x7F; 0x2028; 0x1F600 ]))

            failsAt "an empty text" "" 0 startOfValue
            failsAt "a missing colon" """{"a" 1}""" 5 [ "\":\"" ]
            failsAt "a trailing comma in an array" "[1,]" 3 startOfValue
            failsAt "a trailing comma in an object" """{"a":1,}""" 7 [ "'\"'" ]
            failsAt "a leading zero" "[012]" 2 [ "no digit after a leading zero" ]
            failsAt "a leading zero after the sign" "-00" 2 [ "no digit after a leading zero" ]
            failsAt "a plus sign" "+1" 0 startOfValue
            failsAt "a sign alone" "-" 1 [ "number" ]
            failsAt "no digit after the point" "1." 2 [ "digit" ]
            failsAt "a number that is too large" "1e999" 5 [ "digit"; "number in the range of float" ]
            failsAt "an unknown escape" "\"\\x\"" 2 [ "escape sequence" ]
            failsAt "too few hexadecimal digits" "\"\\u12G4\"" 5 [ "hexadecimal digit" ]
            failsAt "a high surrogate alone" "\"\\uD800\"" 7 [ "escape of a low surrogate" ]
            failsAt "two high surrogates" "\"\\uD800\\uD800\"" 7 [ "escape of a low surrogate" ]
            failsAt "a low surrogate alone" "\"\\uDC00\"" 7 [ "escape of a high surrogate before that of a low one" ]
            failsAt "a line break in a string" "\"a\nb\"" 2 [ "character"; "'\\\\'"; "'\"'" ]
            rejects "other white space" [
                for c in [ 0x0B; 0x0C; 0x85; 0xA0; 0x2028; 0x3000 ] -> "1" + ofCodePoints [ c ]
            ]
            rejects "a byte order mark" [ "\uFEFF1" ]
            rejects "control characters in a string" [ for c in 0..0x1F -> quotedCodePoints [ c ] ]
            rejects "other malformed numbers" [ ".5"; "-.5"; "1e"; "1e+"; "1.e1"; "0x1"; "- 1"; "--1"; "1_0"; "\uFF11" ]
            rejects "values that only JavaScript has" [ "NaN"; "Infinity"; "-Infinity"; "undefined"; "'a'"; "{a:1}" ]
            rejects "other spellings of the literals" [ "True"; "NULL"; "nul"; "nulll"; "truefalse" ]
            rejects "malformed structures" [
                "["
                "]"
                "[1"
                "[1 2]"
                "[,1]"
                "[1,,2]"
                "[1}"
                "{"
                "{\"a\"}"
                "{\"a\":}"
                "{1:2}"
                "{\"a\":1 \"b\":2}"
                "\"a"
                "\"\\\""
                "1 2"
                "[] []"
            ]
            rejects "comments" [ "1 // a"; "/* a */ 1" ]
            test (
                "nesting up to the limit",
                fun _ ->
                    let arrays n =
                        String.replicate n "[" + String.replicate n "]"

                    let objects n =
                        String.replicate n "{\"a\":" + "1" + String.replicate n "}"

                    let tooDeep position =
                        Error(TextError.Syntax(Expected(position, set [ "at most 32 levels of nesting" ])))

                    assertThat (parse (arrays 32)).IsOk isTrue
                    assertThat (parse (objects 32)).IsOk isTrue
                    assertThat (parse (arrays 33)) (isEqualTo (tooDeep 33))
                    assertThat (parse (objects 33)) (isEqualTo (tooDeep 161))
                    // Must be an error as well, not a stack overflow. Longer input takes too long on Python.
                    assertThat (parse (String.replicate 10000 "[")) (isEqualTo (tooDeep 33))
            )
        ]
    )
