namespace Sectio

#if FABLE_COMPILER_BEAM
/// On BEAM, Fable 5.28.0 keeps the contents of refs and arrays in the process dictionary and never removes them,
/// so whatever is created while parsing must be erased, or not be a ref or an array at all.
module internal Beam =
    /// Removes the contents of r, which must not be used afterwards.
    let erase (r: 'a ref) : unit =
        Fable.Core.BeamInterop.emitErlStatement r "erlang:erase($0)"

    /// Like s.ToCharArray(), but without an array. If s is not valid UTF-8, the list ends with -1
    /// in place of the first invalid byte and everything after it.
    let codePointsOf (s: string) : int list =
        Fable.Core.BeamInterop.emitErlExpr
            s
            "(fun() -> case unicode:characters_to_list($0) of {_, Valid, _} -> Valid ++ [-1]; All -> All end end)()"

    let stringOf (codePoints: int list) : string =
        Fable.Core.BeamInterop.emitErlExpr codePoints "unicode:characters_to_binary($0)"

    /// The tokens of one input as an Erlang tuple. Fable represents an array as a list in the process dictionary,
    /// where both the length and access by index take time proportional to the size of the input.
    type Tokens<'t> = interface end

    let tokensOf (input: 't list) : Tokens<'t> =
        Fable.Core.BeamInterop.emitErlExpr input "erlang:list_to_tuple($0)"

    /// Like tokensOf, but for an array. Array.toList would fail in generic code: Fable 5.28.0 looks up every array
    /// in the process dictionary there, but a byte[] is not in it. It is a tuple that refers to an atomics array.
    let tokensOfArray (input: 't[]) : Tokens<'t> =
        Fable.Core.BeamInterop.emitErlExpr
            input
            "erlang:list_to_tuple((fun(A) -> case fable_utils:is_byte_array(A) of true -> fable_utils:byte_array_to_list(A); false -> erlang:get(A) end end)($0))"

    let tokenCount (tokens: Tokens<'t>) : int =
        Fable.Core.BeamInterop.emitErlExpr tokens "erlang:tuple_size($0)"

    let tokenAt (tokens: Tokens<'t>) (i: int) : 't =
        Fable.Core.BeamInterop.emitErlExpr (tokens, i) "erlang:element($1 + 1, $0)"
#endif

// ---- Unicode scalar values ----

module internal CodePoints =
    /// The code points of s. Depending on the target, a char is a UTF-16 code unit or a whole code point,
    /// so surrogate pairs are combined where they occur. An unpaired surrogate counts as a code point.
    /// On BEAM, invalid UTF-8 becomes -1, as described at Beam.codePointsOf.
    let ofString (s: string) : int list =
        let rec loop acc units =
            match units with
            | hi :: lo :: rest when 0xD800 <= hi && hi <= 0xDBFF && 0xDC00 <= lo && lo <= 0xDFFF ->
                loop (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) :: acc) rest
            | c :: rest -> loop (c :: acc) rest
            | [] -> List.rev acc

#if FABLE_COMPILER_BEAM
        loop [] (Beam.codePointsOf s)
#else
        s.ToCharArray() |> Array.toList |> List.map int |> loop []
#endif

#if !FABLE_COMPILER_BEAM
    /// The chars that represent a code point: a surrogate pair where a char is a UTF-16 code unit.
    let toChars (codePoint: int) : char list =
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

    /// Like tryOfString, but returns a list, which unlike an array leaves nothing behind on BEAM.
    /// The error is the number of scalar values before the first one that is invalid.
    let internal listOfString (s: string) : Result<Scalar list, int> =
        let rec loop acc codePoints =
            match codePoints with
            | [] -> Ok(List.rev acc)
            | c :: rest ->
                match tryCreate c with
                | Some scalar -> loop (scalar :: acc) rest
                | None -> Error(List.length acc)

        loop [] (CodePoints.ofString s)

    /// The scalar values of s, or None if s contains an unpaired surrogate or, on BEAM, invalid UTF-8.
    /// To parse a string, use Text.runAll or Text.runPrefix, which need no array.
    /// On BEAM, each returned array leaves one entry in the process dictionary of the calling process, because
    /// Fable 5.28.0 keeps the contents of arrays there. Parsing itself leaves nothing.
    /// If a long-running process converts many strings, erase each array after use with erlang:erase,
    /// or convert and parse in short-lived processes.
    let tryOfString (s: string) : Scalar[] option =
        match listOfString s with
        | Ok scalars -> Some(List.toArray scalars)
        | Error _ -> None

    /// The string made of these scalar values.
    let toString (scalars: Scalar seq) : string =
#if FABLE_COMPILER_BEAM
        scalars |> Seq.toList |> List.map value |> Beam.stringOf
#else
        System.String(scalars |> Seq.collect (value >> CodePoints.toChars) |> Seq.toArray)
#endif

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
