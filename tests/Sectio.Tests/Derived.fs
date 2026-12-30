/// Example-based tests of the derived combinators, the parser { ... } syntax and the operators.
/// They run Sectio.Parser and, unlike the properties, also run on BEAM.
module Sectio.Tests.Derived

open Scriptorium.Nib.Assertion
open type Scriptorium.Quill.Test
open Sectio
open Sectio.Operators

// On BEAM, string turns a char into its code (Fable 5.28.0), so the label is made from an array.
let private char (c: char) =
    Parser.satisfy (System.String [| c |]) ((=) c)

let private digit =
    Parser.satisfy "digit" (fun c -> '0' <= c && c <= '9')
    |>> fun c -> int c - int '0'

let private returns name (p: Parser<char, 'a>) (input: string) (expected: Result<'a * int, ParseError>) =
    test (name, fun _ -> assertThat (Parser.runPrefix p (input.ToCharArray())) (isEqualTo expected))

let private failsAt position labels = Error(Expected(position, set labels))

let private minus = char '-' |>> fun _ a b -> a - b

/// A digit, in parentheses if the flag is set. Uses if without else, both in the middle and at the end.
let private digitIn parentheses = parser {
    if parentheses then
        do! char '(' |>> ignore

    let! a = digit

    do! parser {
        if parentheses then
            do! char ')' |>> ignore
    }

    return a
}

// ---- A calculator: the rules refer to each other ----

let private binary c f = char c |>> fun _ -> f

// Not pown, which returns a float on BEAM (Fable 5.28.0).
let private power' a b = List.fold (*) 1 (List.replicate b a)

let rec private expression () : Parser<char, int> = parser {
    return! Parser.chainl1 (term ()) (Parser.orElse (binary '+' (fun a b -> a + b)) (binary '-' (fun a b -> a - b)))
}

and private term () = parser { return! Parser.chainl1 (power ()) (binary '*' (fun a b -> a * b)) }
and private power () = parser { return! Parser.chainr1 (atom ()) (binary '^' power') }

and private atom () = parser { return! Parser.choice [ digit; Parser.between (char '(') (char ')') (expression ()) ] }

let private calculates input expected =
    test (
        $"calculator: {input}",
        fun _ -> assertThat (Parser.runAll (expression ()) ((input: string).ToCharArray())) (isEqualTo expected)
    )

// ---- Bytes and nesting ----

/// A length, then as many bytes.
let private block = parser {
    let! length = Parser.item<byte>

    return! Parser.count (int length) Parser.item
}

/// Counts the parentheses around a digit.
let private nested maxDepth =
    Parser.recursiveUpTo maxDepth (fun self ->
        Parser.orElse (digit |>> fun _ -> 0) (Parser.between (char '(') (char ')') self |>> (+) 1))

/// Half of an even number.
let private half n = if n % 2 = 0 then Some(n / 2) else None

// ---- Tests ----

let tests =
    testList (
        "Derived combinators",
        [
            returns "map2 passes the results in order" (Parser.map2 (fun a b -> a - b) digit digit) "73" (Ok(4, 2))
            returns "between keeps the middle" (Parser.between (char '(') (char ')') digit) "(1)" (Ok(1, 3))
            returns
                "between needs the closing parser"
                (Parser.between (char '(') (char ')') digit)
                "(1"
                (failsAt 2 [ ")" ])
            returns "choice takes the first success" (Parser.choice [ digit |>> (+) 1; digit ]) "1" (Ok(2, 1))
            returns
                "choice reports every alternative"
                (Parser.choice [ char 'a'; char 'b' ])
                "c"
                (failsAt 0 [ "a"; "b" ])
            returns "option returns the default" (Parser.option 9 digit) "a" (Ok(9, 0))
            returns "skipMany consumes every repetition" (Parser.skipMany digit) "123a" (Ok((), 3))
            returns
                "manyTill collects in order and consumes the end"
                (Parser.manyTill digit (char ';'))
                "12;3"
                (Ok([ 1; 2 ], 3))
            returns
                "manyTill does not run the parser if the end comes first"
                (Parser.manyTill Parser.abort<char, int> (char ';'))
                ";"
                (Ok([], 1))
            returns
                "manyTill stops at the first end, even if the parser accepts it too"
                (Parser.manyTill Parser.item (char ';'))
                "a;b;"
                (Ok([ 'a' ], 2))
            returns
                "manyTill accepts an end that consumes nothing"
                (Parser.manyTill digit Parser.eof)
                "12"
                (Ok([ 1; 2 ], 2))
            returns
                "manyTill reports both the end and the parser"
                (Parser.manyTill digit (char ';'))
                "1a"
                (failsAt 1 [ ";"; "digit" ])
            returns
                "manyTill fails recoverably if the parser does"
                (Parser.option [] (Parser.manyTill digit (char ';')))
                "12a"
                (Ok([], 0))
            returns
                "manyTill fails with a committed failure if the parser does"
                (Parser.option [] (Parser.manyTill (Parser.must digit) (char ';')))
                "1a"
                (failsAt 1 [ ";"; "digit" ])
            returns
                "manyTill fails with a committed failure if the end does"
                (Parser.option [] (Parser.manyTill digit (char ';' >>. Parser.must (char '!'))))
                "1;2"
                (failsAt 2 [ "!" ])
            test (
                "manyTill does not overflow the stack on long input",
                fun _ ->
                    let n = 100_000
                    let input = Array.init (n + 1) (fun i -> if i < n then '1' else ';')

                    match Parser.runPrefix (Parser.manyTill digit (char ';')) input with
                    | Ok(xs, position) ->
                        assertThat (List.length xs) (isEqualTo n)
                        assertThat position (isEqualTo (n + 1))
                    | Error _ -> failwith "manyTill failed"
            )
            returns "validate converts the result" (Parser.validate "even" half digit) "42" (Ok(2, 1))
            returns
                "validate reports a rejected result at the start"
                (char 'a' >>. Parser.validate "even number" half (digit >>. digit))
                "a213"
                (failsAt 1 [ "even number" ])
            returns
                "validate hides what the parser expected"
                (Parser.validate "even number" half (digit >>. digit))
                "1a"
                (failsAt 0 [ "even number" ])
            returns
                "validate fails recoverably if the result is rejected"
                (Parser.option 9 (Parser.validate "even" half digit))
                "3"
                (Ok(9, 0))
            returns
                "validate fails recoverably if the parser does"
                (Parser.option 9 (Parser.validate "even" half digit))
                "a"
                (Ok(9, 0))
            returns
                "validate fails with a committed failure if the parser does"
                (Parser.option 9 (Parser.validate "even" half (Parser.must digit)))
                "a"
                (failsAt 0 [ "even" ])
            returns
                "validate keeps its label on success"
                (Parser.validate "nothing" Some (Parser.succeed 1) >>. char 'b')
                "c"
                (failsAt 0 [ "nothing"; "b" ])
            returns "count collects in order and stops after n" (Parser.count 2 digit) "123" (Ok([ 1; 2 ], 2))
            returns "count 0 does not run the parser" (Parser.count 0 Parser.abort<char, int>) "1" (Ok([], 0))
            returns "count fails if there are too few" (Parser.count 3 digit) "12a" (failsAt 2 [ "digit" ])
            returns
                "count fails recoverably if the parser does"
                (Parser.option [] (Parser.count 3 digit))
                "12a"
                (Ok([], 0))
            returns
                "count fails with a committed failure if the parser does"
                (Parser.option [] (Parser.count 3 (Parser.must digit)))
                "12a"
                (failsAt 2 [ "digit" ])
            returns
                "count keeps what successful repetitions expected"
                (Parser.count 2 (Parser.optional (char 'a')) >>. char 'b')
                "c"
                (failsAt 0 [ "a"; "b" ])
            returns
                "count accepts repetitions that consume nothing"
                (Parser.count 3 Parser.position)
                "a"
                (Ok([ 0; 0; 0 ], 0))
            test (
                "a large count does not overflow the stack",
                fun _ ->
                    let n = 100_000

                    match Parser.runPrefix (Parser.count n (Parser.succeed 1)) (Array.empty<char>) with
                    | Ok(xs, position) ->
                        assertThat (List.length xs) (isEqualTo n)
                        assertThat position (isEqualTo 0)
                    | Error _ -> failwith "count failed"
            )
            test (
                "count does not accept a negative number",
                fun _ ->
                    let raised =
                        try
                            Parser.count -1 digit |> ignore
                            false
                        with _ ->
                            true

                    assertThat raised isTrue
            )
            returns "sepBy accepts nothing" (Parser.sepBy digit (char ',')) "" (Ok([], 0))
            returns "sepBy1 needs one" (Parser.sepBy1 digit (char ',')) "" (failsAt 0 [ "digit" ])
            returns "sepBy collects in order" (Parser.sepBy digit (char ',')) "1,2,3" (Ok([ 1; 2; 3 ], 5))
            returns "sepBy leaves a trailing separator" (Parser.sepBy digit (char ',')) "1,2," (Ok([ 1; 2 ], 3))
            returns
                "a trailing separator is explained by what should follow it"
                (Parser.sepBy digit (char ',') .>> Parser.eof)
                "1,2,"
                (failsAt 4 [ "digit" ])
            returns
                "sepBy fails if an element commits"
                (Parser.sepBy (char '1' .>> Parser.must (char ';')) (char ','))
                "1;,1"
                (failsAt 4 [ ";" ])
            returns "chainl1 combines from the left" (Parser.chainl1 digit minus) "9-3-2" (Ok(4, 5))
            returns "chainr1 combines from the right" (Parser.chainr1 digit minus) "9-3-2" (Ok(8, 5))
            returns "chainl1 leaves a trailing operator" (Parser.chainl1 digit minus) "9-3-" (Ok(6, 3))
            returns "chainr1 leaves a trailing operator" (Parser.chainr1 digit minus) "9-3-" (Ok(6, 3))
            returns ".>> keeps the left result" (digit .>> char ';') "1;" (Ok(1, 2))
            returns ">>. keeps the right result" (char '#' >>. digit) "#1" (Ok(1, 2))
            returns
                "parser { ... } runs its steps in order"
                (parser {
                    let! a = digit
                    do! Parser.skipMany (char ' ')
                    let! b = digit
                    return a, b
                })
                "1  2"
                (Ok((1, 2), 4))
            returns "position is 0 at the beginning" Parser.position "1" (Ok(0, 0))
            returns "position also succeeds at the end of the input" (digit >>. Parser.position) "1" (Ok(1, 1))
            returns
                "withSpan gives the range that was consumed"
                (char ' ' >>. Parser.withSpan (Parser.some digit))
                " 12;"
                (Ok(([ 1; 2 ], 1, 3), 3))
            returns
                "withSpan gives an empty range if nothing was consumed"
                (digit >>. Parser.withSpan (Parser.many digit))
                "1;"
                (Ok(([], 1, 1), 1))
            returns
                "the range of an operation is made from those of its operands"
                (Parser.chainl1
                    (Parser.withSpan digit)
                    (char '-' |>> fun _ (a, start, _) (b, _, finish) -> a - b, start, finish))
                "9-3-2"
                (Ok((4, 0, 5), 5))
            returns
                "position adds nothing to the error"
                (Parser.orElse (char 'a') (Parser.position >>. char 'b'))
                "c"
                (failsAt 0 [ "a"; "b" ])
            returns "if without else runs its body" (digitIn true) "(1)" (Ok(1, 3))
            returns "if without else does nothing if the condition is false" (digitIn false) "1)" (Ok(1, 1))
            returns "a failure in if without else is a failure of the whole" (digitIn true) "(1" (failsAt 2 [ ")" ])
            test (
                "long chains do not overflow the stack",
                fun _ ->
                    // 1-1-...-1 with 5,001 ones.
                    let input = Array.init 10_001 (fun i -> if i % 2 = 0 then '1' else '-')
                    assertThat (Parser.runAll (Parser.chainl1 digit minus) input) (isEqualTo (Ok -4_999))
                    assertThat (Parser.runAll (Parser.chainr1 digit minus) input) (isEqualTo (Ok 1))
            )
            test (
                "the tokens can be bytes",
                fun _ ->
                    let ok: Result<byte list, ParseError> = Ok [ 0uy; 255uy ]
                    assertThat (Parser.runAll block [| 2uy; 0uy; 255uy |]) (isEqualTo ok)
                    assertThat (Parser.runPrefix block [| 1uy; 7uy; 8uy |]) (isEqualTo (Ok([ 7uy ], 2)))
                    assertThat (Parser.runAll block (Array.map byte [| 1; 128 |])) (isEqualTo (Ok [ 128uy ]))
                    assertThat (Parser.runAll block (Array.zeroCreate 1)) (isEqualTo (Ok []))
                    assertThat (Parser.runAll block [| 0uy; 1uy |]) (isEqualTo (failsAt 1 [ "end of input" ]))
                    assertThat (Parser.runAll Parser.eof (Array.empty<byte>)) (isEqualTo (Ok()))
            )
            returns "recursiveUpTo accepts nesting up to the limit" (nested 2) "((1))" (Ok(2, 5))
            returns
                "recursiveUpTo fails where the nesting is too deep"
                (nested 2)
                "(((1)))"
                (failsAt 3 [ "at most 2 levels of nesting" ])
            returns
                "orElse does not hide that the nesting is too deep"
                (Parser.orElse (nested 0) (Parser.item |>> fun _ -> 9))
                "(1)"
                (failsAt 1 [ "at most 0 levels of nesting" ])
            returns
                "recursiveUpTo stops left recursion"
                (Parser.recursiveUpTo 5 (fun self -> Parser.orElse (self .>> char '-') digit))
                "1"
                (failsAt 0 [ "at most 5 levels of nesting" ])
            returns
                "levels are counted by nesting, not by repetition"
                (Parser.sepBy (nested 1) (char ','))
                "(1),(1),(1)"
                (Ok([ 1; 1; 1 ], 11))
            test (
                "recursiveUpTo does not accept a negative depth",
                fun _ ->
                    let raised =
                        try
                            nested -1 |> ignore
                            false
                        with _ ->
                            true

                    assertThat raised isTrue
            )
            calculates "1+2*3" (Ok 7)
            calculates "(1+2)*3" (Ok 9)
            calculates "9-3-2" (Ok 4)
            calculates "2^3^2" (Ok 512)
            calculates "2*(3+)" (failsAt 5 [ "digit"; "(" ])
        ]
    )
