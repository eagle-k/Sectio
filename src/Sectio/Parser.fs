namespace Sectio

/// None is the empty log. Some(k, X) means "at position k, one of X was expected".
type internal Log = (int * Set<string>) option

type internal Outcome<'a> =
    | Success of 'a * int
    | Recoverable
    | Committed

/// The state of one run. Parsers add what they expected to Log instead of returning it.
/// If Logging is false, Log stays empty.
/// Log is a ref because assignments to mutable record fields are lost on BEAM (Fable 5.28.0).
type internal Run<'t> = {
#if FABLE_COMPILER_BEAM
    Input: Beam.Tokens<'t>
#else
    Input: 't[]
#endif
    Logging: bool
    Log: Log ref
}

module internal Run =
    /// Adds to the log: the farther position wins, and labels at equal positions are merged.
    let write (run: Run<'t>) (added: Log) : unit =
        match run.Log.Value, added with
        | _, None -> ()
        | None, _ -> run.Log.Value <- added
        | Some(k, x), Some(l, y) ->
            if l > k then
                run.Log.Value <- added
            elif l = k then
                run.Log.Value <- Some(k, Set.union x y)

    let expect (run: Run<'t>) (i: int) (label: string) : unit =
        if run.Logging then
            write run (Some(i, Set.singleton label))

    /// Runs p with an empty log, then restores the log from before.
    /// Returns the log written by p alone, together with its outcome.
    let isolate (run: Run<'t>) (p: Run<'t> -> int -> Outcome<'a>) (i: int) : Log * Outcome<'a> =
        let before = run.Log.Value
        run.Log.Value <- None
        let outcome = p run i
        let own = run.Log.Value
        run.Log.Value <- before
        own, outcome

/// A parser of tokens 't that returns an 'a. It means the same as its counterpart in tests/Sectio.Reference.
///
/// A failing parse runs twice: first without a log, then again from the beginning to collect the error.
/// Functions passed to parsers must therefore be pure.
type Parser<'t, 'a> = private Parser of (Run<'t> -> int -> Outcome<'a>)

/// An operator for Parser.makeExprParser. The parser reads the operator and returns what it does with its operands.
[<RequireQualifiedAccess>]
type Operator<'t, 'a> =
    /// Non-associative: a == b == c is not an expression.
    | InfixN of Parser<'t, 'a -> 'a -> 'a>
    | InfixL of Parser<'t, 'a -> 'a -> 'a>
    | InfixR of Parser<'t, 'a -> 'a -> 'a>
    | Prefix of Parser<'t, 'a -> 'a>
    | Postfix of Parser<'t, 'a -> 'a>

module Parser =

    // ---- Primitives ----

    /// Succeeds with a without consuming input.
    let succeed (a: 'a) : Parser<'t, 'a> = Parser(fun _ i -> Success(a, i))

    /// Fails recoverably, without a reason.
    let empty<'t, 'a> : Parser<'t, 'a> = Parser(fun _ _ -> Recoverable)

    /// Fails with a committed failure, without a reason.
    let abort<'t, 'a> : Parser<'t, 'a> = Parser(fun _ _ -> Committed)

    /// Fails recoverably and reports that label was expected here.
    let expected (label: string) : Parser<'t, 'a> =
        Parser(fun run i ->
            Run.expect run i label
            Recoverable)

    /// Consumes any one token.
    let item<'t> : Parser<'t, 't> =
        Parser(fun run i ->
#if FABLE_COMPILER_BEAM
            if i < Beam.tokenCount run.Input then
                Success(Beam.tokenAt run.Input i, i + 1)
#else
            if i < run.Input.Length then
                Success(run.Input[i], i + 1)
#endif
            else
                Recoverable)

    /// Returns the current position, the number of tokens before it, without consuming input.
    let position<'t> : Parser<'t, int> = Parser(fun _ i -> Success(i, i))

    /// Runs p, then the parser that k returns for its result.
    let bind (Parser p: Parser<'t, 'a>) (k: 'a -> Parser<'t, 'b>) : Parser<'t, 'b> =
        Parser(fun run i ->
            match p run i with
            | Success(a, j) ->
                let (Parser q) = k a
                q run j
            | Recoverable -> Recoverable
            | Committed -> Committed)

    /// Runs q at the same position if p fails recoverably.
    let orElse (Parser p: Parser<'t, 'a>) (Parser q: Parser<'t, 'a>) : Parser<'t, 'a> =
        Parser(fun run i ->
            match p run i with
            | Recoverable -> q run i
            | other -> other)

    /// Discards everything that p reports as expected.
    let quiet (Parser p: Parser<'t, 'a>) : Parser<'t, 'a> =
        Parser(fun run i -> snd (Run.isolate run p i))

    /// Replaces what p expected at its start position with l.
    /// Expectations at farther positions and the outcome are left unchanged.
    let label (l: string) (Parser p: Parser<'t, 'a>) : Parser<'t, 'a> =
        Parser(fun run i ->
            let own, outcome = Run.isolate run p i

            match own with
            | Some(k, _) when k = i -> Run.expect run i l
            | _ -> Run.write run own

            outcome)

    /// Defers construction so that recursive grammars can be written. Means the same as the parser it wraps.
    ///
    /// A grammar that refers to itself, through delay or parser { ... }, uses the call stack for every level of nesting
    /// in the input. Without a limit, input that is nested too deeply overflows it:
    ///   - On .NET, the whole process ends. The exception cannot be caught.
    ///   - On JavaScript and Python, an exception is raised (RangeError, RecursionError).
    ///   - On BEAM, the stack grows until memory runs out.
    /// How deep is too deep depends on the grammar and on the stack that the caller has left. With grammars like JSON,
    /// it was 60 to 140 levels on Python with its default settings, about 1000 on Node.js, and several thousand
    /// on the main thread of .NET on Linux. Other threads of .NET often have a smaller stack.
    /// For input that is not trusted, limit the depth with recursiveUpTo.
    /// Repetition, such as many, count, sepBy and chainl1, is a loop and does not use more stack for longer input.
    let delay (f: unit -> Parser<'t, 'a>) : Parser<'t, 'a> =
        Parser(fun run i ->
            let (Parser p) = f ()
            p run i)

    // ---- Derived combinators ----

    let map (f: 'a -> 'b) (p: Parser<'t, 'a>) : Parser<'t, 'b> = bind p (fun a -> succeed (f a))

    /// Runs p, then q, and combines their results with f.
    let map2 (f: 'a -> 'b -> 'c) (p: Parser<'t, 'a>) (q: Parser<'t, 'b>) : Parser<'t, 'c> =
        bind p (fun a -> map (fun b -> f a b) q)

    /// Runs p, then q, and returns the result of p.
    let keepLeft (p: Parser<'t, 'a>) (q: Parser<'t, 'b>) : Parser<'t, 'a> = map2 (fun a _ -> a) p q

    /// Runs p, then q, and returns the result of q.
    let keepRight (p: Parser<'t, 'a>) (q: Parser<'t, 'b>) : Parser<'t, 'b> = bind p (fun _ -> q)

    /// Runs opening, p and closing in this order, and returns the result of p.
    let between (opening: Parser<'t, 'o>) (closing: Parser<'t, 'c>) (p: Parser<'t, 'a>) : Parser<'t, 'a> =
        keepRight opening (keepLeft p closing)

    /// Runs p and returns its result with the range that it consumed: from start up to, but not including, finish.
    /// To leave out the white space after a token, write lexeme space (withSpan p), not withSpan (lexeme space p).
    let withSpan (p: Parser<'t, 'a>) : Parser<'t, 'a * int * int> =
        bind position (fun start -> map2 (fun a finish -> a, start, finish) p position)

    /// Tries the parsers in order until one does not fail recoverably. Same as empty if there are none.
    let choice (ps: Parser<'t, 'a> list) : Parser<'t, 'a> = List.foldBack orElse ps empty

    /// Turns a recoverable failure of p into a committed one. Only p itself is affected.
    let must (p: Parser<'t, 'a>) : Parser<'t, 'a> = orElse p abort

    /// Consumes one token for which f returns true.
    let satisfy (label: string) (f: 't -> bool) : Parser<'t, 't> =
        orElse (bind item (fun t -> if f t then succeed t else empty)) (expected label)

    let optional (p: Parser<'t, 'a>) : Parser<'t, 'a option> = orElse (map Some p) (succeed None)

    /// Returns a without consuming input if p fails recoverably.
    let option (a: 'a) (p: Parser<'t, 'a>) : Parser<'t, 'a> = orElse p (succeed a)

    /// Succeeds without consuming input if p fails recoverably, and fails recoverably if p succeeds.
    /// If p fails with a committed failure, so does this parser. Nothing is reported as expected.
    let notFollowedBy (p: Parser<'t, 'a>) : Parser<'t, unit> =
        quiet (
            bind (optional p) (function
                | None -> succeed ()
                | Some _ -> empty)
        )

    /// Succeeds only at the end of the input.
    let eof<'t> : Parser<'t, unit> =
        orElse (notFollowedBy item) (expected "end of input")

    /// Hides the internals of p: any failure is reported only as "l was expected at the start position".
    /// The expectation also stays when p succeeds: if p consumes nothing and the next parser fails at the
    /// same position, l appears in that error too.
    let opaque (l: string) (p: Parser<'t, 'a>) : Parser<'t, 'a> = orElse (expected l) (quiet p)

    /// Runs p and converts its result with f. If f returns None, the whole parser fails recoverably.
    /// A failure of p stays recoverable or committed, as it was.
    /// As with opaque, any failure is reported only as "l was expected at the start position",
    /// and the expectation also stays on success.
    let validate (l: string) (f: 'a -> 'b option) (p: Parser<'t, 'a>) : Parser<'t, 'b> =
        opaque
            l
            (bind p (fun a ->
                match f a with
                | Some b -> succeed b
                | None -> empty))

    /// Zero or more repetitions of p.
    /// Raises EmptyRepetition if p succeeds without consuming input, because the repetition would never end.
    let many (Parser p: Parser<'t, 'a>) : Parser<'t, 'a list> =
        Parser(fun run start ->
            let rec loop acc i =
                match p run i with
                | Success(_, j) when j = i -> raise (EmptyRepetition i)
                | Success(a, j) -> loop (a :: acc) j
                | Recoverable -> Success(List.rev acc, i)
                | Committed -> Committed

            loop [] start)

    /// One or more repetitions of p. Raises EmptyRepetition in the same case as many.
    let some (p: Parser<'t, 'a>) : Parser<'t, 'a list> =
        bind p (fun x -> map (fun xs -> x :: xs) (many p))

    /// Zero or more repetitions of p, without collecting the results. Raises EmptyRepetition in the same case as many.
    let skipMany (Parser p: Parser<'t, 'a>) : Parser<'t, unit> =
        Parser(fun run start ->
            let rec loop i =
                match p run i with
                | Success(_, j) when j = i -> raise (EmptyRepetition i)
                | Success(_, j) -> loop j
                | Recoverable -> Success((), i)
                | Committed -> Committed

            loop start)

    /// Zero or more repetitions of p, until finish succeeds. finish is tried before each repetition. It is consumed,
    /// and its result is discarded. Unlike in many, a recoverable failure of p makes the whole parser fail.
    /// Raises EmptyRepetition if p succeeds without consuming input, because the repetition would never end.
    let manyTill (Parser p: Parser<'t, 'a>) (Parser finish: Parser<'t, 'e>) : Parser<'t, 'a list> =
        Parser(fun run start ->
            let rec loop acc i =
                match finish run i with
                | Success(_, j) -> Success(List.rev acc, j)
                | Committed -> Committed
                | Recoverable ->
                    match p run i with
                    | Success(_, j) when j = i -> raise (EmptyRepetition i)
                    | Success(a, j) -> loop (a :: acc) j
                    | Recoverable -> Recoverable
                    | Committed -> Committed

            loop [] start)

    /// Exactly n repetitions of p. Same as succeed [] if n is 0. Any failure of p makes the whole parser fail in the
    /// same way. Unlike in many, p may succeed without consuming input, because the number of repetitions is finite.
    /// Raises ArgumentException if n is negative. If n is computed from the input, check it first, because the
    /// exception is then raised during the parse.
    let count (n: int) (Parser p: Parser<'t, 'a>) : Parser<'t, 'a list> =
        if n < 0 then
            invalidArg (nameof n) "The count must not be negative."

        Parser(fun run start ->
            let rec loop acc remaining i =
                if remaining = 0 then
                    Success(List.rev acc, i)
                else
                    match p run i with
                    | Success(a, j) -> loop (a :: acc) (remaining - 1) j
                    | Recoverable -> Recoverable
                    | Committed -> Committed

            loop [] n start)

    /// One or more p, separated by sep. If p fails recoverably after a separator, that separator is not consumed.
    /// A committed failure of sep or p makes the whole parser fail.
    /// Raises EmptyRepetition if sep and the p after it succeed without consuming input.
    let sepBy1 (p: Parser<'t, 'a>) (sep: Parser<'t, 's>) : Parser<'t, 'a list> =
        map2 (fun x xs -> x :: xs) p (many (keepRight sep p))

    /// Zero or more p, separated by sep. Treats separators in the same way as sepBy1.
    let sepBy (p: Parser<'t, 'a>) (sep: Parser<'t, 's>) : Parser<'t, 'a list> = option [] (sepBy1 p sep)

    /// A parser that can use itself, nested at most maxDepth levels deep, so that deep input is an error and does not
    /// overflow the stack. See delay for how many levels the targets can take. f receives the parser for the next level:
    ///   recursiveUpTo 32 (fun self -> choice [ digit; between (char '(') (char ')') self ])
    /// Level 0 is the parser that this function returns, and each self inside is one level deeper. Rules that refer to
    /// each other can be written inside f, as long as every cycle goes through self.
    /// Beyond maxDepth, self fails with a committed failure as soon as it is tried, whatever the input is, so that
    /// orElse cannot go on to read input that is nested too deeply as something else.
    /// f is called maxDepth + 1 times, once per level and before parsing. Build large parts that do not use self
    /// outside f, so that the levels share them.
    /// Raises ArgumentException if maxDepth is negative.
    let recursiveUpTo (maxDepth: int) (f: Parser<'t, 'a> -> Parser<'t, 'a>) : Parser<'t, 'a> =
        if maxDepth < 0 then
            invalidArg (nameof maxDepth) "The depth must not be negative."

        let tooDeep = must (expected $"at most {maxDepth} levels of nesting")
        // From the deepest level to level 0.
        List.fold (fun self _ -> f self) tooDeep [ 0..maxDepth ]

    /// An operator and the operand after it.
    let private operation (p: Parser<'t, 'a>) (op: Parser<'t, 'a -> 'a -> 'a>) = map2 (fun f y -> f, y) op p

    let private combineLeft (first: 'a) (rest: (('a -> 'a -> 'a) * 'a) list) : 'a =
        List.fold (fun x (f, y) -> f x y) first rest

    let private combineRight (first: 'a) (rest: (('a -> 'a -> 'a) * 'a) list) : 'a =
        // Pair each operator with its left operand, last operator first. This avoids deep recursion.
        let last, pending =
            List.fold (fun (x, pending) (f, y) -> y, (x, f) :: pending) (first, []) rest

        List.fold (fun y (x, f) -> f x y) last pending

    /// One or more p, separated by op. Combines the results from the left with the functions that op returns.
    /// If p fails recoverably after an operator, that operator is not consumed.
    /// A committed failure of op or p makes the whole parser fail.
    /// Raises EmptyRepetition if op and the p after it succeed without consuming input.
    let chainl1 (p: Parser<'t, 'a>) (op: Parser<'t, 'a -> 'a -> 'a>) : Parser<'t, 'a> =
        map2 combineLeft p (many (operation p op))

    /// Like chainl1, but combines the results from the right.
    let chainr1 (p: Parser<'t, 'a>) (op: Parser<'t, 'a -> 'a -> 'a>) : Parser<'t, 'a> =
        map2 combineRight p (many (operation p op))

    /// Adds one level of operators, all with the same precedence, to the operands that term reads.
    let private addPrecedenceLevel (term: Parser<'t, 'a>) (operators: Operator<'t, 'a> list) : Parser<'t, 'a> =
        let select chooser = choice (List.choose chooser operators)

        // Labels the operators themselves, so that later operators of a chain are covered too.
        let selectInfix chooser = label "operator" (select chooser)

        let nons =
            selectInfix (function
                | Operator.InfixN op -> Some op
                | _ -> None)

        let lefts =
            selectInfix (function
                | Operator.InfixL op -> Some op
                | _ -> None)

        let rights =
            selectInfix (function
                | Operator.InfixR op -> Some op
                | _ -> None)

        let prefixes =
            select (function
                | Operator.Prefix op -> Some op
                | _ -> None)

        let postfixes =
            select (function
                | Operator.Postfix op -> Some op
                | _ -> None)

        let operand =
            bind (optional prefixes) (fun before ->
                bind term (fun x ->
                    map
                        (fun after ->
                            let x =
                                match before with
                                | Some f -> f x
                                | None -> x

                            match after with
                            | Some f -> f x
                            | None -> x)
                        (optional postfixes)))

        bind operand (fun x ->
            choice [
                map (combineRight x) (some (operation operand rights))
                map (combineLeft x) (some (operation operand lefts))
                map (fun (f, y) -> f x y) (operation operand nons)
                succeed x
            ])

    /// Expressions made of term and the operators in table. Each inner list holds operators of the same precedence,
    /// and the lists are ordered from the tightest binding to the loosest.
    /// An operand takes at most one prefix and one postfix operator of each level, so --x needs a parser that
    /// reads several signs at once. Operators of one level are chained only with the same associativity.
    /// Where an infix operator could follow, errors say "operator" instead of listing them all.
    let makeExprParser (term: Parser<'t, 'a>) (table: Operator<'t, 'a> list list) : Parser<'t, 'a> =
        List.fold addPrecedenceLevel term table

    // ---- Running parsers ----

    let private run
        (Parser p: Parser<'t, 'a>)
#if FABLE_COMPILER_BEAM
        (input: Beam.Tokens<'t>)
#else
        (input: 't[])
#endif
        : Result<'a * int, ParseError> =
        let start logging =
            let run = {
                Input = input
                Logging = logging
                Log = ref None
            }

#if FABLE_COMPILER_BEAM
            // Erased also when p raises an exception.
            try
                let outcome = p run 0
                run.Log.Value, outcome
            finally
                Beam.erase run.Log
#else
            let outcome = p run 0
            run.Log.Value, outcome
#endif

        // The log never affects the outcome, so the second run fails in the same way as the first.
        match start false with
        | _, Success(a, j) -> Ok(a, j)
        | _ ->
            match start true with
            | _, Success(a, j) -> Ok(a, j) // only if a function passed to the parser is impure
            | Some(k, labels), _ -> Error(Expected(k, labels))
            | None, _ -> Error Unexplained

    /// Parses from the beginning and returns the result with the next position. Input may be left over.
    /// On BEAM, an input of more than 16,777,215 tokens raises badarg, because it is converted to an Erlang tuple,
    /// which cannot be larger.
    /// Deeply nested input can overflow the stack, as described at delay.
    let runPrefix (p: Parser<'t, 'a>) (input: 't[]) : Result<'a * int, ParseError> =
#if FABLE_COMPILER_BEAM
        run p (Beam.tokensOfArray input)
#else
        run p input
#endif

    /// Like runPrefix, but reads a list without creating an array that would stay behind on BEAM.
    let internal runPrefixOfList (p: Parser<'t, 'a>) (input: 't list) : Result<'a * int, ParseError> =
#if FABLE_COMPILER_BEAM
        run p (Beam.tokensOf input)
#else
        run p (List.toArray input)
#endif

    /// Runs p, then requires the end of the input.
    let internal complete (p: Parser<'t, 'a>) : Parser<'t, 'a> = bind p (fun a -> map (fun () -> a) eof)

    /// Requires the whole input to be consumed.
    /// The size of the input on BEAM and the depth of nesting are limited as in runPrefix.
    let runAll (p: Parser<'t, 'a>) (input: 't[]) : Result<'a, ParseError> =
        runPrefix (complete p) input |> Result.map fst

/// The type of parser { ... }.
type ParserBuilder internal () =
    member _.Bind(p: Parser<'t, 'a>, k: 'a -> Parser<'t, 'b>) : Parser<'t, 'b> = Parser.bind p k
    member _.Return(a: 'a) : Parser<'t, 'a> = Parser.succeed a
    member _.ReturnFrom(p: Parser<'t, 'a>) : Parser<'t, 'a> = p

    /// The missing else branch of an if.
    member _.Zero() : Parser<'t, unit> = Parser.succeed ()

    /// Continues after an if without else.
    member _.Combine(p: Parser<'t, unit>, q: Parser<'t, 'a>) : Parser<'t, 'a> = Parser.keepRight p q

    /// The body is built when the parser runs, so rules that are functions can refer to themselves.
    /// Nothing limits how deep they go: see Parser.delay and Parser.recursiveUpTo.
    member _.Delay(f: unit -> Parser<'t, 'a>) : Parser<'t, 'a> = Parser.delay f

/// Opened automatically together with the namespace.
[<AutoOpen>]
module ParserSyntax =
    /// Writes parsers in sequence: let! runs a parser and names its result, return gives the result of the whole.
    let parser = ParserBuilder()

/// Operators for the functions in Parser. Not opened automatically.
module Operators =
    /// Same as Parser.map with the arguments swapped.
    let (|>>) (p: Parser<'t, 'a>) (f: 'a -> 'b) : Parser<'t, 'b> = Parser.map f p

    /// Same as Parser.keepLeft.
    let (.>>) (p: Parser<'t, 'a>) (q: Parser<'t, 'b>) : Parser<'t, 'a> = Parser.keepLeft p q

    /// Same as Parser.keepRight.
    let (>>.) (p: Parser<'t, 'a>) (q: Parser<'t, 'b>) : Parser<'t, 'b> = Parser.keepRight p q
