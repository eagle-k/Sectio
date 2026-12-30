namespace Sectio

open Sectio.Operators

/// Why Text.runAll or Text.runPrefix failed.
[<RequireQualifiedAccess>]
type TextError =
    /// The string contains an unpaired surrogate or, on BEAM, invalid UTF-8, so nothing was parsed.
    /// Like the positions in ParseError, position counts the scalar values before it.
    | InvalidUnicode of position: int
    /// The string is valid Unicode, but the parser failed.
    | Syntax of ParseError

/// Parsers of text, whose tokens are Scalar. All of them are built from the functions in Parser.
/// Always written with the module name, because names like Text.string would hide functions of F#.
[<RequireQualifiedAccess>]
module Text =

    /// None if the number is too large. Without this check, the result would be infinity,
    /// and on BEAM, where floats have no infinity, an exception.
    let private tryToFloat (s: string) : float option =
#if FABLE_COMPILER_BEAM
        // Not IsInfinity: there, Fable 5.28.0 uses the largest float in place of infinity.
        try
            Some(float s)
        with _ ->
            None
#else
        let x = float s
        if System.Double.IsInfinity x then None else Some x
#endif

    let private scalarsOf (s: string) : Scalar list =
        match Scalar.listOfString s with
        | Ok scalars -> scalars
        | Error _ -> invalidArg (nameof s) "The string is not valid Unicode."

    /// Writes s between quotation marks, so that characters without a visible shape can be read in errors.
    let private quoted (mark: string) (s: string) : string =
        let escape scalar =
            match Scalar.value scalar with
            | 0x09 -> "\\t"
            | 0x0A -> "\\n"
            | 0x0D -> "\\r"
            | 0x5C -> "\\\\"
            | _ ->
                let c = Scalar.toString [ scalar ]
                if c = mark then "\\" + c else c

        mark + String.concat "" (List.map escape (scalarsOf s)) + mark

    let private exactly (label: string) (scalar: Scalar) : Parser<Scalar, Scalar> = Parser.satisfy label ((=) scalar)

    // ---- Characters ----

    let private oneScalar (scalar: Scalar) : Parser<Scalar, Scalar> =
        exactly (quoted "'" (Scalar.toString [ scalar ])) scalar

    /// The character c. For characters outside the Basic Multilingual Plane, such as emoji, use string.
    /// Raises ArgumentException if c is a surrogate.
    let char (c: char) : Parser<Scalar, Scalar> =
        match scalarsOf (System.String [| c |]) with
        | [ scalar ] -> oneScalar scalar
        | _ -> invalidArg (nameof c) "Not a single character."

    /// Any one of the characters in chars. Each of them is reported as expected.
    let oneOf (chars: string) : Parser<Scalar, Scalar> =
        Parser.choice (List.map oneScalar (scalarsOf chars))

    /// Any one character that is not in chars.
    let noneOf (label: string) (chars: string) : Parser<Scalar, Scalar> =
        let excluded = scalarsOf chars
        Parser.satisfy label (fun scalar -> not (List.contains scalar excluded))

    /// Exactly s. If only a part of s is there, the error is still reported at the start: expected "let".
    /// Raises ArgumentException if s is not valid Unicode.
    let string (s: string) : Parser<Scalar, string> =
        let label = quoted "\"" s

        let all =
            List.foldBack (fun scalar rest -> exactly label scalar >>. rest) (scalarsOf s) (Parser.succeed s)

        Parser.orElse (Parser.quiet all) (Parser.expected label)

    /// One of the digits 0 to 9.
    let digitChar: Parser<Scalar, Scalar> =
        Parser.satisfy "digit" (fun scalar ->
            let n = Scalar.value scalar
            0x30 <= n && n <= 0x39)

    /// One of the hexadecimal digits 0 to 9, A to F and a to f.
    let hexDigitChar: Parser<Scalar, Scalar> =
        Parser.satisfy "hexadecimal digit" (fun scalar ->
            let n = Scalar.value scalar
            (0x30 <= n && n <= 0x39) || (0x41 <= n && n <= 0x46) || (0x61 <= n && n <= 0x66))

    /// Like hexDigitChar, but returns the value of the digit, from 0 to 15.
    let hexDigit: Parser<Scalar, int> =
        hexDigitChar
        |>> fun scalar ->
            let n = Scalar.value scalar

            if n <= 0x39 then n - 0x30
            elif n <= 0x46 then n - 0x41 + 10
            else n - 0x61 + 10

    // ---- White space ----

    /// The Unicode property White_Space, written out because the targets disagree on it.
    let private isSpace (scalar: Scalar) : bool =
        let n = Scalar.value scalar

        (0x09 <= n && n <= 0x0D)
        || n = 0x20
        || n = 0x85
        || n = 0xA0
        || n = 0x1680
        || (0x2000 <= n && n <= 0x200A)
        || n = 0x2028
        || n = 0x2029
        || n = 0x202F
        || n = 0x205F
        || n = 0x3000

    let private spaceChar = Parser.satisfy "white space" isSpace

    /// Skips white space, if there is any. Never reported as expected.
    let space: Parser<Scalar, unit> = Parser.quiet (Parser.skipMany spaceChar)

    /// Skips white space, of which there must be some.
    let space1: Parser<Scalar, unit> = spaceChar >>. space

    /// Runs p, then skips what follows it with skip, usually space.
    let lexeme (skip: Parser<Scalar, unit>) (p: Parser<Scalar, 'a>) : Parser<Scalar, 'a> = p .>> skip

    /// Exactly s, then skips what follows it with skip.
    let symbol (skip: Parser<Scalar, unit>) (s: string) : Parser<Scalar, string> = lexeme skip (string s)

    // ---- Numbers ----

    let private digits: Parser<Scalar, Scalar list> = Parser.some digitChar

    /// A non-negative integer in decimal digits, of any size. Leading zeros are allowed.
    let decimal: Parser<Scalar, bigint> =
        Parser.label
            "integer"
            (digits
             |>> List.fold (fun n digit -> n * bigint 10 + bigint (Scalar.value digit - 0x30)) (bigint 0))

    let private fraction: Parser<Scalar, Scalar list option> =
        Parser.optional (char '.' >>. digits)

    let private exponent: Parser<Scalar, string> = parser {
        let! _ = oneOf "eE"
        let! sign = Parser.option [] (oneOf "+-" |>> List.singleton)
        let! ds = digits
        return "e" + Scalar.toString (sign @ ds)
    }

    /// Fails with a committed failure if the number is too large. After a recoverable one, orElse could go on
    /// to read only the first digits of 1e999 as an integer.
    let private toFloat (whole: Scalar list) (fraction: Scalar list option) (exponent: string) : Parser<Scalar, float> =
        // On BEAM, a number with an exponent must also have a fraction.
        let fraction = fraction |> Option.map Scalar.toString |> Option.defaultValue "0"

        match tryToFloat (Scalar.toString whole + "." + fraction + exponent) with
        | Some x -> Parser.succeed x
        | None -> Parser.must (Parser.expected "number in the range of float")

    /// A non-negative number with a fraction, an exponent or both: 1.5, 1e3, 1.5e-3.
    /// An integer such as 1 is not accepted, so that it can be told apart. To accept both, use number.
    /// Fails with a committed failure if the number is too large for a float.
    let float: Parser<Scalar, float> = parser {
        let! whole = Parser.label "number" digits
        let! fraction = fraction

        let! exponent =
            if fraction.IsSome then
                Parser.option "" exponent
            else
                exponent

        return! toFloat whole fraction exponent
    }

    /// A non-negative number, with or without a fraction and an exponent: 1, 1.5, 1e3.
    /// Fails with a committed failure if the number is too large for a float.
    let number: Parser<Scalar, float> = parser {
        let! whole = Parser.label "number" digits
        let! fraction = fraction
        let! exponent = Parser.option "" exponent
        return! toFloat whole fraction exponent
    }

    /// Reads an optional + or -, skips what follows the sign with skip, and applies the sign to the result of p.
    /// To allow nothing between the sign and the number, let skip be Parser.succeed ().
    let inline signed (skip: Parser<Scalar, unit>) (p: Parser<Scalar, ^n>) : Parser<Scalar, ^n> =
        Parser.map2
            (fun negative n -> if negative then -n else n)
            (Parser.option
                false
                (lexeme
                    skip
                    (Parser.orElse (Parser.map (fun _ -> false) (char '+')) (Parser.map (fun _ -> true) (char '-')))))
            p

    // ---- Running parsers ----

    /// Parses s from the beginning and returns the result with the next position. Input may be left over.
    /// The position counts scalar values, so it is not always an index into s.
    /// All of s must be valid Unicode, also the part that is left over.
    /// The size of the input on BEAM and the depth of nesting are limited as in Parser.runPrefix.
    /// On BEAM, no array is left behind.
    let runPrefix (p: Parser<Scalar, 'a>) (s: string) : Result<'a * int, TextError> =
        match Scalar.listOfString s with
        | Ok scalars -> Parser.runPrefixOfList p scalars |> Result.mapError TextError.Syntax
        | Error position -> Error(TextError.InvalidUnicode position)

    /// Like runPrefix, but requires the whole of s to be consumed.
    let runAll (p: Parser<Scalar, 'a>) (s: string) : Result<'a, TextError> =
        runPrefix (Parser.complete p) s |> Result.map fst

    // ---- Positions ----

    /// The line and the column of a position in s, such as one from a ParseError. Both start at 1.
    /// Columns count scalar values, as positions do, so a tab is one column.
    /// A line ends with \n, \r\n or \r, which belongs to the line that it ends.
    /// The position at the end of s has a line and a column too. None if position is negative or beyond the end.
    /// If s is not valid Unicode, positions up to the first invalid place have a result, and later ones are None.
    /// Every call reads s from the beginning.
    let tryLineColumn (s: string) (position: int) : (int * int) option =
        let rec loop line column remaining codePoints =
            if remaining = 0 then
                Some(line, column)
            else
                match codePoints with
                // The line ends after the \n, not between the two.
                | 0x0D :: 0x0A :: rest -> loop line (column + 1) (remaining - 1) (0x0A :: rest)
                | 0x0D :: rest
                | 0x0A :: rest -> loop (line + 1) 1 (remaining - 1) rest
                | c :: rest when (Scalar.tryCreate c).IsSome -> loop line (column + 1) (remaining - 1) rest
                | _ -> None

        if position < 0 then
            None
        else
            loop 1 1 position (CodePoints.ofString s)

    // ---- Error messages ----

    /// How many scalar values formatError shows on each side of the position.
    let private excerptLength = 40

    let private isLineEnd (scalar: Scalar) : bool =
        let n = Scalar.value scalar
        n = 0x0A || n = 0x0D

    /// Characters that could break the layout of an error message: control characters except the tab,
    /// line and paragraph separators, and controls of the text direction.
    let private disturbsLayout (scalar: Scalar) : bool =
        let n = Scalar.value scalar

        (n <= 0x1F && n <> 0x09)
        || (0x7F <= n && n <= 0x9F)
        || n = 0x061C
        || n = 0x200E
        || n = 0x200F
        || (0x2028 <= n && n <= 0x202E)
        || (0x2066 <= n && n <= 0x2069)

    /// The part of a line around a position, and the white space that puts a caret below that position.
    /// before is the part of the line before the position, and rest is everything after it, also further lines.
    let private excerpt (before: Scalar list) (rest: Scalar list) : string * string =
        let show scalars =
            scalars
            |> List.map (fun scalar ->
                if disturbsLayout scalar then
                    "\uFFFD"
                else
                    Scalar.toString [ scalar ])
            |> String.concat ""

        let blank scalar =
            if Scalar.value scalar = 0x09 then "\t" else " "

        // Between \r and \n, the \r is before the position. It is not shown, but the caret still moves past it.
        let visible, lineEnd = List.partition (isLineEnd >> not) before
        let hidden = max 0 (List.length visible - excerptLength)
        let left = List.skip hidden visible
        // One more than is shown, to see whether the line goes on.
        let right =
            rest |> List.truncate (excerptLength + 1) |> List.takeWhile (isLineEnd >> not)

        let leftMark, leftBlank = if hidden > 0 then "\u2026", " " else "", ""
        let rightMark = if List.length right > excerptLength then "\u2026" else ""

        leftMark + show left + show (List.truncate excerptLength right) + rightMark,
        leftBlank + String.concat "" (List.map blank (left @ lineEnd))

    /// Describes an error for people, with its line and column in s and, for a syntax error, the line itself:
    ///
    ///     example.json:3:13: expected digit
    ///       |
    ///     3 |   "age": 12.,
    ///       |             ^
    ///
    /// name says where s comes from, for example a file name. s must be the string that was parsed.
    /// Lines are separated by \n, and there is none at the end. Lines and columns are those of tryLineColumn.
    /// If the position has none, its number is given instead. The line is only shown if all of s is valid Unicode.
    /// Of a long line, at most 40 scalar values on each side of the position are shown, with … for the rest.
    ///
    /// The caret is placed by counting scalar values. If wide or combining characters or emoji come before it,
    /// it may appear in a different place, because the width of characters on the screen is not considered.
    ///
    /// In the line from s, control characters except tabs, and characters that separate lines or change the text
    /// direction, are replaced by U+FFFD. This only protects the layout and does not make the message safe for every
    /// terminal. name and the labels are not changed at all, even if they contain line breaks.
    /// If they are not trusted, or for output such as HTML, the caller has to escape them or the message.
    let formatError (name: string option) (s: string) (error: TextError) : string =
        let place position lineColumn =
            match name, lineColumn with
            | Some name, Some(line, column) -> $"{name}:{line}:{column}: "
            | None, Some(line, column) -> $"{line}:{column}: "
            | Some name, None -> $"{name}: position {position}: "
            | None, None -> $"position {position}: "

        match error with
        | TextError.InvalidUnicode position -> place position (tryLineColumn s position) + "invalid Unicode"
        | TextError.Syntax Unexplained ->
            match name with
            | Some name -> $"{name}: parsing failed"
            | None -> "parsing failed"
        | TextError.Syntax(Expected(position, labels)) ->
            let lineColumn = tryLineColumn s position

            let header =
                place position lineColumn
                + "expected "
                + String.concat " or " (sortLabels labels)

            match lineColumn, Scalar.listOfString s with
            | Some(line, column), Ok scalars ->
                let before, rest =
                    scalars |> List.skip (position - (column - 1)) |> List.splitAt (column - 1)

                let source, blanks = excerpt before rest
                let number = $"{line}"
                let margin = String.replicate number.Length " " + " |"
                String.concat "\n" [ header; margin; $"{number} | {source}"; $"{margin} {blanks}^" ]
            | _ -> header
