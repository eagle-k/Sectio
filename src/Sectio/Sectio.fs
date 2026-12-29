/// Reference implementation of the Sectio core semantics.
/// Written for clarity; performance is not a goal.
module Sectio

// ---- Logs and outcomes ----

/// None is the empty log. Some(k, X) means "at position k, one of X was expected".
type Log = (int * Set<string>) option

type Outcome<'a> =
    | Success of 'a * int
    | Recoverable
    | Committed

/// Takes the input w and a start position i.
/// Precondition: 0 <= i <= w.Length. Parsers are pure functions and never mutate w.
/// Under this precondition, every primitive maintains these invariants:
///   1. If the outcome is Success(a, j), then i <= j <= w.Length.
///   2. If the log is Some(k, X), then i <= k <= w.Length and X is non-empty.
/// Parsers written directly as fun w i -> ... must uphold them on their own.
type P<'t, 'a> = 't[] -> int -> Log * Outcome<'a>

/// Joins two logs: keeps the one at the farther position, or merges them if the positions are equal.
let join (a: Log) (b: Log) : Log =
    match a, b with
    | None, x
    | x, None -> x
    | Some(k, x), Some(l, y) ->
        if k > l then a
        elif k < l then b
        else Some(k, Set.union x y)

// ---- Primitives ----

let pure' (a: 'a) : P<'t, 'a> = fun _ i -> None, Success(a, i)
let empty<'t, 'a> : P<'t, 'a> = fun _ _ -> None, Recoverable
let abort<'t, 'a> : P<'t, 'a> = fun _ _ -> None, Committed

let expected (label: string) : P<'t, 'a> =
    fun _ i -> Some(i, set [ label ]), Recoverable

let item<'t> : P<'t, 't> =
    fun w i ->
        if i < w.Length then
            None, Success(w[i], i + 1)
        else
            None, Recoverable

let bind (p: P<'t, 'a>) (k: 'a -> P<'t, 'b>) : P<'t, 'b> =
    fun w i ->
        match p w i with
        | log, Success(a, j) ->
            let log', r = k a w j
            join log log', r
        | log, Recoverable -> log, Recoverable
        | log, Committed -> log, Committed

let orElse (p: P<'t, 'a>) (q: P<'t, 'a>) : P<'t, 'a> =
    fun w i ->
        match p w i with
        | log, Recoverable ->
            let log', r = q w i
            join log log', r
        | other -> other

let quiet (p: P<'t, 'a>) : P<'t, 'a> = fun w i -> None, snd (p w i)

/// Replaces expectations at the start position with l.
/// Logs from farther positions and the outcome are left unchanged.
let label l (p: P<'t, 'a>) : P<'t, 'a> =
    fun w i ->
        match p w i with
        | Some(k, _), r when k = i -> Some(i, set [ l ]), r
        | other -> other

/// Defers construction so that recursive grammars can be written. Means the same as the parser it wraps.
let delay (f: unit -> P<'t, 'a>) : P<'t, 'a> = fun w i -> f () w i

// ---- Derived combinators ----

let map f p = bind p (fun a -> pure' (f a))

/// Turns a recoverable failure of p into a committed one. Only p itself is affected.
let must p = orElse p abort

let satisfy label f =
    orElse (bind item (fun t -> if f t then pure' t else empty)) (expected label)

let optional p = orElse (map Some p) (pure' None)

let not' p : P<'t, unit> =
    quiet (
        bind (optional p) (function
            | None -> pure' ()
            | Some _ -> empty)
    )

let eof<'t> : P<'t, unit> = orElse (not' item) (expected "end of input")

/// Hides the internals of p: any failure is reported only as "l was expected at the start position".
/// The expectation is recorded first, so the reason survives even if p fails with Committed.
/// It also stays in the log when p succeeds: if p consumes nothing and the next parser fails at the
/// same position, l appears in that error too.
let opaque l p = orElse (expected l) (quiet p)

exception EmptyRepetition of position: int

/// Zero or more repetitions of p, implemented as a loop but equivalent to the recursive definition
///   many p = orElse (some p) (pure' [])
/// If p succeeds without consuming input, the semantics is divergence. The exception is not part
/// of the semantics; it is a safeguard added by the implementation to avoid an infinite loop.
let many (p: P<'t, 'a>) : P<'t, 'a list> =
    fun w start ->
        let rec loop acc log i =
            match p w i with
            | _, Success(_, j) when j = i -> raise (EmptyRepetition i)
            | log', Success(a, j) -> loop (a :: acc) (join log log') j
            | log', Recoverable -> join log log', Success(List.rev acc, i)
            | log', Committed -> join log log', Committed

        loop [] None start

let some p =
    bind p (fun x -> map (fun xs -> x :: xs) (many p))

// ---- Unicode scalar values ----

/// The code points of s. Depending on the target, a char is a UTF-16 code unit or a whole code point,
/// so surrogate pairs are combined where they occur. An unpaired surrogate counts as a code point.
let private codePoints (s: string) : int list =
    let rec loop acc units =
        match units with
        | hi :: lo :: rest when 0xD800 <= hi && hi <= 0xDBFF && 0xDC00 <= lo && lo <= 0xDFFF ->
            loop (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) :: acc) rest
        | c :: rest -> loop (c :: acc) rest
        | [] -> List.rev acc

    s.ToCharArray() |> Array.toList |> List.map int |> loop []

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

        loop [] (codePoints s)

// ---- Running parsers ----

type ParseError =
    | Expected of position: int * labels: Set<string>
    | Unexplained // failed with an empty log

/// Parses from the beginning and returns the result with the next position. Input may be left over.
let runPrefix (p: P<'t, 'a>) (w: 't[]) : Result<'a * int, ParseError> =
    match p w 0 with
    | _, Success(a, j) -> Ok(a, j)
    | Some(k, labels), _ -> Error(Expected(k, labels))
    | None, _ -> Error Unexplained

/// Requires the whole input to be consumed.
let runAll (p: P<'t, 'a>) (w: 't[]) : Result<'a, ParseError> =
    runPrefix (bind p (fun a -> map (fun () -> a) eof)) w |> Result.map fst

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

    loop (codePoints a) (codePoints b)

/// Lists labels in the order of compareLabels. Iterating over the set directly uses the target's own order.
let sortLabels (labels: Set<string>) : string list =
    labels |> Set.toList |> List.sortWith compareLabels

let formatError =
    function
    | Expected(k, labels) -> $"""position {k}: expected {String.concat " or " (sortLabels labels)}"""
    | Unexplained -> "parsing failed"
