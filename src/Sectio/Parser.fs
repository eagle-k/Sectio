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
    Input: 't[]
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
            if i < run.Input.Length then
                Success(run.Input[i], i + 1)
            else
                Recoverable)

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
    let delay (f: unit -> Parser<'t, 'a>) : Parser<'t, 'a> =
        Parser(fun run i ->
            let (Parser p) = f ()
            p run i)

    // ---- Derived combinators ----

    let map (f: 'a -> 'b) (p: Parser<'t, 'a>) : Parser<'t, 'b> = bind p (fun a -> succeed (f a))

    /// Turns a recoverable failure of p into a committed one. Only p itself is affected.
    let must (p: Parser<'t, 'a>) : Parser<'t, 'a> = orElse p abort

    /// Consumes one token for which f returns true.
    let satisfy (label: string) (f: 't -> bool) : Parser<'t, 't> =
        orElse (bind item (fun t -> if f t then succeed t else empty)) (expected label)

    let optional (p: Parser<'t, 'a>) : Parser<'t, 'a option> = orElse (map Some p) (succeed None)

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

    // ---- Running parsers ----

    /// Parses from the beginning and returns the result with the next position. Input may be left over.
    let runPrefix (Parser p: Parser<'t, 'a>) (input: 't[]) : Result<'a * int, ParseError> =
        let start logging =
            let run = {
                Input = input
                Logging = logging
                Log = ref None
            }

            let outcome = p run 0
            run.Log.Value, outcome

        // The log never affects the outcome, so the second run fails in the same way as the first.
        match start false with
        | _, Success(a, j) -> Ok(a, j)
        | _ ->
            match start true with
            | _, Success(a, j) -> Ok(a, j) // only if a function passed to the parser is impure
            | Some(k, labels), _ -> Error(Expected(k, labels))
            | None, _ -> Error Unexplained

    /// Requires the whole input to be consumed.
    let runAll (p: Parser<'t, 'a>) (input: 't[]) : Result<'a, ParseError> =
        runPrefix (bind p (fun a -> map (fun () -> a) eof)) input |> Result.map fst
