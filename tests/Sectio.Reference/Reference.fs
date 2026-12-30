/// Reference implementation of the Sectio core semantics.
/// Written for clarity; performance is not a goal.
module Sectio.Reference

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

let succeed (a: 'a) : P<'t, 'a> = fun _ i -> None, Success(a, i)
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

/// Returns the current position without consuming input.
let position<'t> : P<'t, int> = fun _ i -> None, Success(i, i)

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

let map f p = bind p (fun a -> succeed (f a))

let map2 f p q =
    bind p (fun a -> bind q (fun b -> succeed (f a b)))

let keepLeft p q = map2 (fun a _ -> a) p q
let keepRight p q = map2 (fun _ b -> b) p q
let between opening closing p = keepLeft (keepRight opening p) closing

/// Returns the result of p with the positions where p started and stopped.
let withSpan p =
    bind position (fun start -> bind p (fun a -> bind position (fun finish -> succeed (a, start, finish))))

let choice ps = List.foldBack orElse ps empty

/// Turns a recoverable failure of p into a committed one. Only p itself is affected.
let must p = orElse p abort

let satisfy label f =
    orElse (bind item (fun t -> if f t then succeed t else empty)) (expected label)

let optional p = orElse (map Some p) (succeed None)

let option a p = orElse p (succeed a)

/// Succeeds without consuming input if p fails recoverably, and fails recoverably if p succeeds.
/// If p fails with Committed, so does this parser. The log is always empty.
let notFollowedBy p : P<'t, unit> =
    quiet (
        bind (optional p) (function
            | None -> succeed ()
            | Some _ -> empty)
    )

let eof<'t> : P<'t, unit> = orElse (notFollowedBy item) (expected "end of input")

/// Hides the internals of p: any failure is reported only as "l was expected at the start position".
/// The expectation is recorded first, so the reason survives even if p fails with Committed.
/// It also stays in the log when p succeeds: if p consumes nothing and the next parser fails at the
/// same position, l appears in that error too.
let opaque l p = orElse (expected l) (quiet p)

/// Converts the result of p with f, and fails recoverably if f returns None. Any failure is reported as in opaque.
let validate l (f: 'a -> 'b option) (p: P<'t, 'a>) : P<'t, 'b> =
    opaque
        l
        (bind p (fun a ->
            match f a with
            | Some b -> succeed b
            | None -> empty))

/// Zero or more repetitions of p, implemented as a loop but equivalent to the recursive definition
///   many p = orElse (some p) (succeed [])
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

let skipMany p = map ignore (many p)

/// Zero or more repetitions of p until finish succeeds, implemented as a loop but equivalent to the recursive definition
///   manyTill p finish =
///       orElse (bind finish (fun _ -> succeed []))
///              (bind p (fun x -> map (fun xs -> x :: xs) (manyTill p finish)))
/// It raises EmptyRepetition where the semantics is divergence, as many does.
let manyTill (p: P<'t, 'a>) (finish: P<'t, 'e>) : P<'t, 'a list> =
    fun w start ->
        let rec loop acc log i =
            match finish w i with
            | log', Success(_, j) -> join log log', Success(List.rev acc, j)
            | log', Committed -> join log log', Committed
            | log', Recoverable ->
                let log = join log log'

                match p w i with
                | _, Success(_, j) when j = i -> raise (EmptyRepetition i)
                | log', Success(a, j) -> loop (a :: acc) (join log log') j
                | log', Recoverable -> join log log', Recoverable
                | log', Committed -> join log log', Committed

        loop [] None start

/// Exactly n repetitions of p, for n >= 0. p may succeed without consuming input.
let rec count n (p: P<'t, 'a>) : P<'t, 'a list> =
    if n = 0 then
        succeed []
    else
        bind p (fun x -> map (fun xs -> x :: xs) (count (n - 1) p))

let sepBy1 p sep =
    map2 (fun x xs -> x :: xs) p (many (keepRight sep p))

let sepBy p sep = orElse (sepBy1 p sep) (succeed [])

/// The parser for level n is f applied to the parser for level n + 1. Levels beyond maxDepth fail.
let recursiveUpTo maxDepth (f: P<'t, 'a> -> P<'t, 'a>) : P<'t, 'a> =
    let rec level n =
        if n > maxDepth then
            must (expected $"at most {maxDepth} levels of nesting")
        else
            f (delay (fun () -> level (n + 1)))

    level 0

/// Equivalent to the recursive definition, which Laws.fs spells out:
///   chainl1 p op = bind p rest
///   rest x = orElse (bind op (fun f -> bind p (fun y -> rest (f x y)))) (succeed x)
/// It uses many, so it raises EmptyRepetition where the semantics is divergence.
let chainl1 p op =
    map2 (List.fold (fun x (f, y) -> f x y)) p (many (map2 (fun f y -> f, y) op p))

/// Equivalent to the recursive definition, which Laws.fs spells out:
///   chainr1 p op = bind p (fun x ->
///       orElse (bind op (fun f -> map (fun y -> f x y) (chainr1 p op))) (succeed x))
/// It uses many, so it raises EmptyRepetition where the semantics is divergence.
let chainr1 p op =
    let rec combine x rest =
        match rest with
        | [] -> x
        | (f, y) :: rest -> f x (combine y rest)

    map2 combine p (many (map2 (fun f y -> f, y) op p))

/// Corresponds to Sectio.Operator. It has another name because Python code generated by Fable 5.28.0
/// cannot import two types with the same name into one file.
type Op<'t, 'a> =
    | InfixN of P<'t, 'a -> 'a -> 'a>
    | InfixL of P<'t, 'a -> 'a -> 'a>
    | InfixR of P<'t, 'a -> 'a -> 'a>
    | Prefix of P<'t, 'a -> 'a>
    | Postfix of P<'t, 'a -> 'a>

/// Each level is, with the operators of that level joined by orElse and each kind of infix operator labelled "operator":
///   operand = optional prefix, term, optional postfix
///   level   = bind operand (fun x -> rights x <+> lefts x <+> nons x <+> succeed x)
/// where rights, lefts and nons read at least one infix operator and an operand after each.
let makeExprParser (term: P<'t, 'a>) (table: Op<'t, 'a> list list) : P<'t, 'a> =
    let addLevel term operators =
        let infixN =
            label
                "operator"
                (choice [
                    for o in operators do
                        match o with
                        | InfixN op -> op
                        | _ -> ()
                ])

        let infixL =
            label
                "operator"
                (choice [
                    for o in operators do
                        match o with
                        | InfixL op -> op
                        | _ -> ()
                ])

        let infixR =
            label
                "operator"
                (choice [
                    for o in operators do
                        match o with
                        | InfixR op -> op
                        | _ -> ()
                ])

        let prefix =
            choice [
                for o in operators do
                    match o with
                    | Prefix op -> op
                    | _ -> ()
            ]

        let postfix =
            choice [
                for o in operators do
                    match o with
                    | Postfix op -> op
                    | _ -> ()
            ]

        let operand =
            bind (option id prefix) (fun before ->
                bind term (fun x -> map (fun after -> after (before x)) (option id postfix)))

        // A chain from which the first operand x has already been read.
        let continued chain op x =
            bind op (fun f ->
                bind operand (fun y ->
                    map (fun rest -> chain x ((f, y) :: rest)) (many (map2 (fun f y -> f, y) op operand))))

        let left x rest =
            List.fold (fun x (f, y) -> f x y) x rest

        let rec right x rest =
            match rest with
            | [] -> x
            | (f, y) :: rest -> f x (right y rest)

        bind operand (fun x ->
            orElse
                (continued right infixR x)
                (orElse (continued left infixL x) (orElse (map2 (fun f y -> f x y) infixN operand) (succeed x))))

    List.fold addLevel term table

// ---- Running parsers ----

/// Parses from the beginning and returns the result with the next position. Input may be left over.
let runPrefix (p: P<'t, 'a>) (w: 't[]) : Result<'a * int, ParseError> =
    match p w 0 with
    | _, Success(a, j) -> Ok(a, j)
    | Some(k, labels), _ -> Error(Expected(k, labels))
    | None, _ -> Error Unexplained

/// Requires the whole input to be consumed.
let runAll (p: P<'t, 'a>) (w: 't[]) : Result<'a, ParseError> =
    runPrefix (bind p (fun a -> map (fun () -> a) eof)) w |> Result.map fst
