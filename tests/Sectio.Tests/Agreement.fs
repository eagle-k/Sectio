/// Checks that Sectio.Parser agrees with the reference implementation:
/// the same grammar is built with both, and the results of running them are compared.
module Sectio.Tests.Agreement

open Scriptorium.Nib.Assertion
open Scriptorium.Quill.Configurers
open type Scriptorium.Quill.Test
open Sectio

// ---- Grammars as data ----

/// All parsers return this type, so that any two can be combined and no part of a result is lost.
type Value =
    | Unit
    | Char of char
    | Number of int
    | Maybe of Value option
    | Many of Value list
    | Pair of Value * Value

type Fixity =
    | InfixN
    | InfixL
    | InfixR
    | Prefix
    | Postfix

type Grammar =
    | Succeed
    | Empty
    | Abort
    | Expected of string
    | Item
    | Position
    | Satisfy of char
    | Eof
    /// Consumes one token, then runs the whole grammar again. Consuming first rules out left recursion.
    | Recurse
    /// The parser for the next level of the innermost RecursiveUpTo around it. Same as Empty if there is none.
    | Self
    | RecursiveUpTo of maxDepth: int * Grammar
    /// Continues with the second grammar if the first returned something "a"-like (see chooses), else the third.
    | Bind of Grammar * Grammar * Grammar
    | OrElse of Grammar * Grammar
    | Quiet of Grammar
    | Label of string * Grammar
    | Must of Grammar
    | Optional of Grammar
    | NotFollowedBy of Grammar
    | Opaque of string * Grammar
    /// Accepts what chooses accepts.
    | Validate of string * Grammar
    | Repeat of Grammar
    | RepeatSome of Grammar
    | SkipMany of Grammar
    | ManyTill of Grammar * Grammar
    | Count of int * Grammar
    | Option of Grammar
    | Map2 of Grammar * Grammar
    | KeepLeft of Grammar * Grammar
    | KeepRight of Grammar * Grammar
    | Between of Grammar * Grammar * Grammar
    | WithSpan of Grammar
    | Choice of Grammar list
    | SepBy of Grammar * Grammar
    | SepBy1 of Grammar * Grammar
    | Chainl1 of Grammar * Grammar
    | Chainr1 of Grammar * Grammar
    | MakeExprParser of Grammar * (Fixity * Grammar) list list

/// Decides how Bind continues, so that the continuation depends on the value.
let rec private chooses value =
    match value with
    | Unit
    | Maybe None
    | Many [] -> false
    | Char c -> c = 'a'
    | Number n -> n = 1
    | Maybe(Some v)
    | Many(v :: _)
    | Pair(v, _) -> chooses v

let private spanned (value, start, finish) =
    Pair(value, Pair(Number start, Number finish))

let private validated value =
    if chooses value then Some(Maybe(Some value)) else None

/// What an operator does with its operands. Keeps everything, so that the result shows the associativity.
let private operator op a b = Pair(op, Pair(a, b))

let private toReference (whole: Grammar) : Reference.P<char, Value> =
    let rec buildIn (self: Reference.P<char, Value>) grammar : Reference.P<char, Value> =
        let build = buildIn self

        match grammar with
        | Succeed -> Reference.succeed Unit
        | Empty -> Reference.empty
        | Abort -> Reference.abort
        | Expected l -> Reference.expected l
        | Item -> Reference.map Char Reference.item
        | Position -> Reference.map Number Reference.position
        | Satisfy c -> Reference.map Char (Reference.satisfy (string c) ((=) c))
        | Eof -> Reference.map (fun () -> Unit) Reference.eof
        | Recurse ->
            Reference.bind Reference.item (fun c ->
                Reference.map (fun v -> Pair(Char c, v)) (Reference.delay (fun () -> buildIn Reference.empty whole)))
        | Self -> self
        | RecursiveUpTo(maxDepth, p) -> Reference.recursiveUpTo maxDepth (fun self -> buildIn self p)
        | Bind(p, q, r) ->
            let p, q, r = build p, build q, build r
            Reference.bind p (fun v -> Reference.map (fun v' -> Pair(v, v')) (if chooses v then q else r))
        | OrElse(p, q) -> Reference.orElse (build p) (build q)
        | Quiet p -> Reference.quiet (build p)
        | Label(l, p) -> Reference.label l (build p)
        | Must p -> Reference.must (build p)
        | Optional p -> Reference.map Maybe (Reference.optional (build p))
        | NotFollowedBy p -> Reference.map (fun () -> Unit) (Reference.notFollowedBy (build p))
        | Opaque(l, p) -> Reference.opaque l (build p)
        | Validate(l, p) -> Reference.validate l validated (build p)
        | Repeat p -> Reference.map Many (Reference.many (build p))
        | RepeatSome p -> Reference.map Many (Reference.some (build p))
        | SkipMany p -> Reference.map (fun () -> Unit) (Reference.skipMany (build p))
        | ManyTill(p, q) -> Reference.map Many (Reference.manyTill (build p) (build q))
        | Count(n, p) -> Reference.map Many (Reference.count n (build p))
        | Option p -> Reference.option Unit (build p)
        | Map2(p, q) -> Reference.map2 (fun a b -> Pair(a, b)) (build p) (build q)
        | KeepLeft(p, q) -> Reference.keepLeft (build p) (build q)
        | KeepRight(p, q) -> Reference.keepRight (build p) (build q)
        | Between(p, q, r) -> Reference.between (build p) (build q) (build r)
        | WithSpan p -> Reference.map spanned (Reference.withSpan (build p))
        | Choice ps -> Reference.choice (List.map build ps)
        | SepBy(p, q) -> Reference.map Many (Reference.sepBy (build p) (build q))
        | SepBy1(p, q) -> Reference.map Many (Reference.sepBy1 (build p) (build q))
        | Chainl1(p, q) -> Reference.chainl1 (build p) (Reference.map operator (build q))
        | Chainr1(p, q) -> Reference.chainr1 (build p) (Reference.map operator (build q))
        | MakeExprParser(term, table) ->
            let toOperator (fixity, op) =
                let op = build op

                match fixity with
                | InfixN -> Reference.InfixN(Reference.map operator op)
                | InfixL -> Reference.InfixL(Reference.map operator op)
                | InfixR -> Reference.InfixR(Reference.map operator op)
                | Prefix -> Reference.Prefix(Reference.map (fun f x -> Pair(f, x)) op)
                | Postfix -> Reference.Postfix(Reference.map (fun f x -> Pair(x, f)) op)

            Reference.makeExprParser (build term) (List.map (List.map toOperator) table)

    buildIn Reference.empty whole

let private toParser (whole: Grammar) : Parser<char, Value> =
    let rec buildIn (self: Parser<char, Value>) grammar : Parser<char, Value> =
        let build = buildIn self

        match grammar with
        | Succeed -> Parser.succeed Unit
        | Empty -> Parser.empty
        | Abort -> Parser.abort
        | Expected l -> Parser.expected l
        | Item -> Parser.map Char Parser.item
        | Position -> Parser.map Number Parser.position
        | Satisfy c -> Parser.map Char (Parser.satisfy (string c) ((=) c))
        | Eof -> Parser.map (fun () -> Unit) Parser.eof
        | Recurse ->
            Parser.bind Parser.item (fun c ->
                Parser.map (fun v -> Pair(Char c, v)) (Parser.delay (fun () -> buildIn Parser.empty whole)))
        | Self -> self
        | RecursiveUpTo(maxDepth, p) -> Parser.recursiveUpTo maxDepth (fun self -> buildIn self p)
        | Bind(p, q, r) ->
            let p, q, r = build p, build q, build r
            Parser.bind p (fun v -> Parser.map (fun v' -> Pair(v, v')) (if chooses v then q else r))
        | OrElse(p, q) -> Parser.orElse (build p) (build q)
        | Quiet p -> Parser.quiet (build p)
        | Label(l, p) -> Parser.label l (build p)
        | Must p -> Parser.must (build p)
        | Optional p -> Parser.map Maybe (Parser.optional (build p))
        | NotFollowedBy p -> Parser.map (fun () -> Unit) (Parser.notFollowedBy (build p))
        | Opaque(l, p) -> Parser.opaque l (build p)
        | Validate(l, p) -> Parser.validate l validated (build p)
        | Repeat p -> Parser.map Many (Parser.many (build p))
        | RepeatSome p -> Parser.map Many (Parser.some (build p))
        | SkipMany p -> Parser.map (fun () -> Unit) (Parser.skipMany (build p))
        | ManyTill(p, q) -> Parser.map Many (Parser.manyTill (build p) (build q))
        | Count(n, p) -> Parser.map Many (Parser.count n (build p))
        | Option p -> Parser.option Unit (build p)
        | Map2(p, q) -> Parser.map2 (fun a b -> Pair(a, b)) (build p) (build q)
        | KeepLeft(p, q) -> Parser.keepLeft (build p) (build q)
        | KeepRight(p, q) -> Parser.keepRight (build p) (build q)
        | Between(p, q, r) -> Parser.between (build p) (build q) (build r)
        | WithSpan p -> Parser.map spanned (Parser.withSpan (build p))
        | Choice ps -> Parser.choice (List.map build ps)
        | SepBy(p, q) -> Parser.map Many (Parser.sepBy (build p) (build q))
        | SepBy1(p, q) -> Parser.map Many (Parser.sepBy1 (build p) (build q))
        | Chainl1(p, q) -> Parser.chainl1 (build p) (Parser.map operator (build q))
        | Chainr1(p, q) -> Parser.chainr1 (build p) (Parser.map operator (build q))
        | MakeExprParser(term, table) ->
            let toOperator (fixity, op) =
                let op = build op

                match fixity with
                | InfixN -> Operator.InfixN(Parser.map operator op)
                | InfixL -> Operator.InfixL(Parser.map operator op)
                | InfixR -> Operator.InfixR(Parser.map operator op)
                | Prefix -> Operator.Prefix(Parser.map (fun f x -> Pair(f, x)) op)
                | Postfix -> Operator.Postfix(Parser.map (fun f x -> Pair(x, f)) op)

            Parser.makeExprParser (build term) (List.map (List.map toOperator) table)

    buildIn Parser.empty whole

// ---- Comparison ----

type Observed<'r> =
    | Returned of 'r
    | RepeatedEmpty of position: int

let private observe (f: unit -> 'r) : Observed<'r> =
    try
        Returned(f ())
    with EmptyRepetition i ->
        RepeatedEmpty i

/// Compares values, next positions, error positions, labels and the positions of EmptyRepetition.
let agree (grammar: Grammar) (input: string) : bool =
    let w = input.ToCharArray()
    let reference, parser = toReference grammar, toParser grammar

    observe (fun () -> Reference.runPrefix reference w) = observe (fun () -> Parser.runPrefix parser w)
    && observe (fun () -> Reference.runAll reference w) = observe (fun () -> Parser.runAll parser w)
    // A success hides its log. Failing right after it, without a reason, reveals what was logged.
    && observe (fun () -> Reference.runPrefix (Reference.bind reference (fun _ -> Reference.abort<_, unit>)) w) =
        observe (fun () -> Parser.runPrefix (Parser.bind parser (fun _ -> Parser.abort<_, unit>)) w)

// ---- Tests ----

let private leaves = [
    Succeed
    Empty
    Abort
    Expected "x"
    Item
    Position
    Satisfy 'a'
    Eof
    Recurse
]

let private wrap p = [
    Quiet p
    Label("L", p)
    Must p
    Optional p
    NotFollowedBy p
    Opaque("O", p)
    Validate("V", p)
    Repeat p
    RepeatSome p
    SkipMany p
    Count(0, p)
    Count(2, p)
    Option p
    WithSpan p
]

/// Every way to combine a few leaves. Unlike the properties, these also run on BEAM.
let private smallGrammars = [
    yield! leaves
    yield! List.collect wrap leaves
    yield Choice []

    for p in leaves do
        for q in leaves do
            yield OrElse(p, q)
            yield! wrap (OrElse(p, q))
            yield! wrap (Bind(p, q, Succeed))
            yield Map2(p, q)
            yield KeepLeft(p, q)
            yield KeepRight(p, q)
            yield Between(p, q, Item)
            yield Choice [ p; q; Satisfy 'b' ]
            yield ManyTill(p, q)
            yield SepBy(p, q)
            yield SepBy1(p, q)
            yield Chainl1(p, q)
            yield Chainr1(p, q)

            for fixity in [ InfixN; InfixL; InfixR; Prefix; Postfix ] do
                yield MakeExprParser(p, [ [ fixity, q ] ])

            // What q logs is combined with what was logged before it, at the same or an earlier position.
            for q in wrap q do
                yield OrElse(p, q)
                yield Bind(Optional p, q, q)

            for maxDepth in 0..2 do
                yield RecursiveUpTo(maxDepth, OrElse(Bind(p, Self, Self), q))
                yield OrElse(RecursiveUpTo(maxDepth, Bind(p, Optional Self, q)), Item)
                yield RecursiveUpTo(maxDepth, SepBy(OrElse(p, Self), q))
]

let private returns name grammar input expected =
    test (
        name,
        fun _ ->
            assertThat
                (observe (fun () -> Parser.runPrefix (toParser grammar) ((input: string).ToCharArray())))
                (isEqualTo expected)
    )

let tests =
    testList (
        "Agreement with the reference",
        timeout 30_000,
        [
            test (
                "small grammars",
                fun _ ->
                    let disagreements = [
                        for grammar in smallGrammars do
                            for input in [ ""; "a"; "b"; "aa"; "ab" ] do
                                if not (agree grammar input) then
                                    grammar, input
                    ]

                    assertThat disagreements (isEqualTo [])
            )
            returns
                "quiet keeps what was logged before"
                (OrElse(Expected "x", Quiet(Expected "y")))
                ""
                (Returned(Error(ParseError.Expected(0, set [ "x" ]))))
            returns
                "label keeps what was logged before"
                (OrElse(Expected "x", Label("L", Expected "y")))
                ""
                (Returned(Error(ParseError.Expected(0, set [ "x"; "L" ]))))
            returns
                "many raises EmptyRepetition where it stops"
                (Bind(Item, Repeat Succeed, Empty))
                "a"
                (RepeatedEmpty 1)
            returns
                "manyTill raises EmptyRepetition where it stops"
                (Bind(Item, ManyTill(Succeed, Satisfy 'b'), Empty))
                "a"
                (RepeatedEmpty 1)
            test (
                "only a failing parse runs twice",
                fun _ ->
                    let count = ref 0

                    let p =
                        Parser.satisfy "a" (fun c ->
                            count.Value <- count.Value + 1
                            c = 'a')

                    Parser.runPrefix p [| 'a' |] |> ignore
                    assertThat count.Value (isEqualTo 1)
                    Parser.runPrefix p [| 'b' |] |> ignore
                    assertThat count.Value (isEqualTo 3)
            )
        ]
    )
