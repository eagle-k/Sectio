namespace Sectio

// ---- Unicode scalar values ----

module internal CodePoints =
    /// The code points of s. Depending on the target, a char is a UTF-16 code unit or a whole code point,
    /// so surrogate pairs are combined where they occur. An unpaired surrogate counts as a code point.
    let ofString (s: string) : int list =
        let rec loop acc units =
            match units with
            | hi :: lo :: rest when 0xD800 <= hi && hi <= 0xDBFF && 0xDC00 <= lo && lo <= 0xDFFF ->
                loop (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) :: acc) rest
            | c :: rest -> loop (c :: acc) rest
            | [] -> List.rev acc

        s.ToCharArray() |> Array.toList |> List.map int |> loop []

    /// The chars that represent a code point: a surrogate pair where a char is a UTF-16 code unit.
    let toChars (codePoint: int) : char list =
#if FABLE_COMPILER_BEAM
        // Not char, which keeps only 16 bits (Fable 5.28.0). At run time a char is an integer there.
        [ unbox<char>(box codePoint) ]
#else
#if FABLE_COMPILER_PYTHON
        [ char codePoint ]
#else
        if codePoint < 0x10000 then
            [ char codePoint ]
        else
            let offset = codePoint - 0x10000
            [ char (0xD800 + offset / 0x400); char (0xDC00 + offset % 0x400) ]
#endif
#endif

/// A Unicode scalar value: any code point except the surrogates U+D800 to U+DFFF.
/// This is the token type for text. Unlike char, it means the same on every target, so positions do too.
/// System.Text.Rune is not used because Fable supports it only on some targets.
[<Struct>]
type Scalar = private ScalarValue of int

module Scalar =
    let tryCreate (codePoint: int) : Scalar option =
        if
            (0 <= codePoint && codePoint < 0xD800)
            || (0xDFFF < codePoint && codePoint <= 0x10FFFF)
        then
            Some(ScalarValue codePoint)
        else
            None

    /// The code point as an integer.
    let value (ScalarValue codePoint) : int = codePoint

    /// The scalar values of s, or None if s contains an unpaired surrogate.
    /// On BEAM, s must be valid UTF-8: invalid bytes raise an exception instead of returning None.
    let tryOfString (s: string) : Scalar[] option =
        let rec loop acc codePoints =
            match codePoints with
            | [] -> Some(acc |> List.rev |> List.toArray)
            | c :: rest ->
                match tryCreate c with
                | Some scalar -> loop (scalar :: acc) rest
                | None -> None

        loop [] (CodePoints.ofString s)

    /// The string made of these scalar values.
    let toString (scalars: Scalar seq) : string =
        System.String(scalars |> Seq.collect (value >> CodePoints.toChars) |> Seq.toArray)

// ---- Errors ----

type ParseError =
    | Expected of position: int * labels: Set<string>
    | Unexplained // failed with an empty log

/// Raised when a repeated parser succeeds without consuming input, because the repetition would never end.
/// This is a mistake in the grammar, not in the input, so it is not a ParseError.
exception EmptyRepetition of position: int

/// Opened automatically together with the namespace.
[<AutoOpen>]
module Errors =
    /// Compares labels lexicographically by Unicode code point.
    /// The built-in string comparison is avoided because its order differs between targets.
    let compareLabels (a: string) (b: string) : int =
        let rec loop (xs: int list) (ys: int list) =
            match xs, ys with
            | [], [] -> 0
            | [], _ -> -1
            | _, [] -> 1
            | x :: xs, y :: ys ->
                if x < y then -1
                elif x > y then 1
                else loop xs ys

        loop (CodePoints.ofString a) (CodePoints.ofString b)

    /// Lists labels in the order of compareLabels. Iterating over the set directly uses the target's own order.
    let sortLabels (labels: Set<string>) : string list =
        labels |> Set.toList |> List.sortWith compareLabels

    let formatError =
        function
        | Expected(k, labels) -> $"""position {k}: expected {String.concat " or " (sortLabels labels)}"""
        | Unexplained -> "parsing failed"
