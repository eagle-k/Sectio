module Sectio.Tests.Main

open type Scriptorium.Quill.Runner

[<EntryPoint>]
let main _ =
    runTests [
        Combinators.tests
        Derived.tests
        Scalars.tests
        Texts.tests
        JsonParser.tests
        Lambda.tests
        Agreement.tests

        // Property-based tests are deliberately left out on BEAM: the Erlang code that Fable 5.28.0
        // generates for Hedgehog 2.0.4 calls an undefined function (to_string/1) and does not compile.
        // To re-enable them once that is fixed, move them out of this #if and remove the matching step in tests/run.sh.
#if FABLE_COMPILER_BEAM
        ProcessDictionary.tests
#else
        Laws.tests
        LambdaProperties.tests
        AgreementProperties.tests
#endif
    ]
