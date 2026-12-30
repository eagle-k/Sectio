/// Compares Sectio.Parser with the reference implementation on random grammars and inputs.
module Sectio.Tests.AgreementProperties

open Hedgehog
open Hedgehog.FSharp
open Scriptorium.Hedgehog
open type Scriptorium.Quill.Test
open Sectio.Tests.Agreement
open Sectio.Tests.Laws

let private genLabel = Gen.item [ "x"; "y"; "z" ]

let private genLeaf: Gen<Grammar> =
    Gen.frequency [
        1, Gen.constant Succeed
        1, Gen.constant Empty
        1, Gen.constant Abort
        2, Gen.map Expected genLabel
        2, Gen.constant Item
        1, Gen.constant Position
        6, Gen.map Satisfy (Gen.item [ 'a'; 'b' ])
        1, Gen.constant Eof
        1, Gen.constant Recurse
        2, Gen.constant Self
    ]

let rec private genGrammar depth : Gen<Grammar> =
    if depth = 0 then
        genLeaf
    else
        let sub = Gen.delay (fun () -> genGrammar (depth - 1))

        Gen.frequency [
            2, genLeaf
            4,
            gen {
                let! p = sub
                let! q = sub
                let! r = sub
                return Bind(p, q, r)
            }
            4, Gen.map OrElse (Gen.zip sub sub)
            2, Gen.map Quiet sub
            2, Gen.map Label (Gen.zip genLabel sub)
            1, Gen.map Must sub
            2, Gen.map RecursiveUpTo (Gen.zip (Gen.int32 (Range.constant 0 2)) sub)
            1, Gen.map Optional sub
            1, Gen.map NotFollowedBy sub
            1, Gen.map Opaque (Gen.zip genLabel sub)
            1, Gen.map Validate (Gen.zip genLabel sub)
            1, Gen.map Repeat sub
            1, Gen.map RepeatSome sub
            1, Gen.map SkipMany sub
            1, Gen.map ManyTill (Gen.zip sub sub)
            1, Gen.map Count (Gen.zip (Gen.int32 (Range.constant 0 3)) sub)
            1, Gen.map Option sub
            1, Gen.map Map2 (Gen.zip sub sub)
            1, Gen.map KeepLeft (Gen.zip sub sub)
            1, Gen.map KeepRight (Gen.zip sub sub)
            1, Gen.map Between (Gen.zip3 sub sub sub)
            1, Gen.map WithSpan sub
            1, Gen.map Choice (Gen.list (Range.constant 0 3) sub)
            1, Gen.map SepBy (Gen.zip sub sub)
            1, Gen.map SepBy1 (Gen.zip sub sub)
            1, Gen.map Chainl1 (Gen.zip sub sub)
            1, Gen.map Chainr1 (Gen.zip sub sub)
            2,
            gen {
                let fixity = Gen.item [ InfixN; InfixL; InfixR; Prefix; Postfix ]
                let! term = sub

                let! table =
                    Gen.list (Range.constant 0 2) (Gen.list (Range.constant 0 3) (Gen.zip fixity sub))

                return MakeExprParser(term, table)
            }
        ]

let private genInput = Gen.string (Range.constant 0 5) (Gen.item [ 'a'; 'b' ])

let tests =
    testList (
        "Agreement with the reference on random grammars",
        propertyTimeout,
        [
            Test.testPropertyWith (
                "results are the same",
                config,
                property {
                    let! grammar = genGrammar 4
                    let! input = genInput
                    return agree grammar input
                }
            )
        ]
    )
