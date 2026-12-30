# Proofs

Lean 4 proofs about the core semantics of Sectio. This page is a map: what the proofs are for, what
they show, how they depend on each other, what was known before, and what they do not cover.

1. [Aim](#1-aim)
2. [Two semantics](#2-two-semantics)
3. [Main theorems](#3-main-theorems)
4. [How the theorems depend on each other](#4-how-the-theorems-depend-on-each-other)
5. [Related work](#5-related-work)
6. [What Sectio adds](#6-what-sectio-adds)
7. [Open problems](#7-open-problems)
8. [Out of scope](#8-out-of-scope)

To check everything, run `proofs/check.sh` inside `nix develop .#proofs`. It builds the proofs, replays
them in the kernel, and allows only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## 1. Aim

A grammar describes which results are possible. A parser returns at most one of them. The two are
often taken to be the same, but `p ⊕ q` never returns to `q` once `p` has succeeded or committed, so
the parser may miss results that the grammar allows.

The proofs define both sides separately, and ask how far apart they are:

- **Soundness.** Is every result of the parser allowed by the grammar? Always.
- **Termination.** When does the parser return? There is an exact condition, and simpler sufficient ones.
- **Completeness.** When does the parser find what the grammar allows? Not always, so the question
  becomes: which results matter to what follows, and are those kept?
- **Equations.** Which rewritings of a grammar change nothing, for the parser and for the grammar?

## 2. Two semantics

There is one syntax, `Term`, with two interpretations. Both are defined in
[Soundness.lean](Sectio/Soundness.lean).

| | Relation: `Spec g t w i a j` | Parser: `Returns g t w i (log, outcome)` |
|---|---|---|
| Meaning | In the input `w`, `t` may start at `i`, produce `a` and stop at `j` | Started at `i`, `t` returns this log and this outcome |
| Results | Any number | At most one: a success, a recoverable failure or a committed failure |
| `p ⊕ q` | The union of both sides | `q` runs only if `p` fails recoverably |
| `abort` | No results, like `empty` | A committed failure, which no choice recovers from |
| Logs (what was expected, and where) | Not part of it | Kept at the farthest position |
| Rule names | Least fixed point, starting from the empty relation | Least fixed point, starting from divergence |

`must p` is `p ⊕ abort`: it turns a recoverable failure of `p` into a committed one.

Two consequences are easy to miss:

- The relation ignores lookahead. According to `Spec`, `not p` and `eof` succeed everywhere. So "the
  whole input is read" is expressed by the stop position, not by `eof`.
- A left-recursive rule has a relation, but its parser may diverge.

## 3. Main theorems

There are many more lemmas in the files. Most theorems assume that the start position is inside the
input (`i ≤ w.size`).

### The two semantics

| Theorem | Statement | File |
|---|---|---|
| `soundness` | Every success of the parser is allowed by the relation | [Soundness](Sectio/Soundness.lean) |
| `not_complete` | The converse is false | [Soundness](Sectio/Soundness.lean) |
| `Returns.unique` | A term returns at most one result | [Soundness](Sectio/Soundness.lean) |
| `Spec.least`, `Returns.least` | Both meanings of the rules are least fixed points | [Soundness](Sectio/Soundness.lean) |
| `Returns.bounds`, `Returns.log_bounds` | Stop positions and error positions are inside the input, and not before the start | [Soundness](Sectio/Soundness.lean) |

### Equations and erasure

| Theorem | Statement | File |
|---|---|---|
| `Laws.*` | Equations between parsers, including logs and divergence, and three equations that fail | [Laws](Sectio/Laws.lean) |
| `SpecLaws.*` | The same equations for relations, and where the two differ | [SpecLaws](Sectio/SpecLaws.lean) |
| `Laws.orElse_bind_must` | Right distributivity, which fails in general, holds if what follows is wrapped in `must` | [Laws](Sectio/Laws.lean) |
| `judge_eq` | Leaving out the logs changes neither outcomes nor divergence | [LogErasure](Sectio/LogErasure.lean) |
| `Returns.uncommit` | If the parser returns without committing, it returns the same outcome and log after every `abort` is turned into `empty` | [CommitErasure](Sectio/CommitErasure.lean) |
| `Returns.of_limit` | If the depth-limited parser returns without committing, the unlimited parser returns the same outcome and log | [DepthLimit](Sectio/DepthLimit.lean) |
| `Returns.exists_limit` | If the unlimited parser returns, every large enough limit gives the same result, also for a committed failure | [DepthLimit](Sectio/DepthLimit.lean) |

`Returns.uncommit` and `Returns.of_limit` go in one direction only. If the first parser commits, they say
nothing about the second one, which may even succeed or diverge.

### Termination

| Theorem | Statement | Kind | File |
|---|---|---|---|
| `Returns.iff_calls` | A term returns iff every chain of rule calls from it ends | Exact | [Termination](Sectio/Termination.lean) |
| `Returns.iff_stays` | It is enough to look at the chains that stay at one position, for each call that is reached | Exact | [Termination](Sectio/Termination.lean) |
| `Grammar.NoLeftRecursion.returns` | Without left recursion (see below), every term returns on every input. Terms may use `>>=` | Sufficient | [Termination](Sectio/Termination.lean) |
| `limit_returns` | With a depth limit, only the calls made by rules that do not count levels must satisfy this | Sufficient | [DepthLimit](Sectio/DepthLimit.lean) |
| `many_terminates`, `sepBy_terminates`, `chainl1_terminates`, `count_terminates` | Conditions for single combinators | Sufficient | [Termination](Sectio/Termination.lean), [Separated](Sectio/Separated.lean), [Count](Sectio/Count.lean) |
| `manyTill_returns_iff` | `manyTill` returns iff every iteration that it starts makes progress | Exact | [ManyTill](Sectio/ManyTill.lean) |
| `json_returns` | Example: a small JSON grammar, with values inside values, returns on every input | Example | [NestedTermination](Sectio/NestedTermination.lean) |

"Without left recursion" means that every chain of rule calls that consumes no input ends: the relation
between a rule and the rules it calls in this way is well-founded. Because a grammar may have infinitely
many rules, this is more than the absence of cycles. It also rules out an endless chain `r₀ → r₁ → r₂ → …`
in which no rule repeats. The theorem takes a table `ν` of the values that each rule may return without
consuming input, and assumes that nothing is missing from it (`Grammar.CoversNullable`). It may contain
too much. `limit_returns` makes the same assumption.

### Completeness

`C` is a set of *needed* results: those that what follows can use. An *observation* `K` says what a
result can lead to in the end, so that results with the same consequences count as equal.

| Theorem | Statement | Kind | File |
|---|---|---|---|
| `Lossless.returns_iff` | If no choice discards a needed result, parser and relation agree on `C` | Sufficient | [Completeness](Sectio/Completeness.lean) |
| `Lossless.complete_iff` | The same for reading the whole input with `eof` | Sufficient | [Completeness](Sectio/Completeness.lean) |
| `OrderedLL1.complete_iff` | A condition on the grammar alone, close to LL(1), that gives this for every input. Terms without `>>=` and lookahead only | Sufficient | [LL1](Sectio/LL1.lean) |
| `ll1_not_sufficient` | The usual LL(1) condition on choices is not enough, because it ignores the order of the sides | Counterexample | [LL1](Sectio/LL1.lean) |
| `resultComplete_iff` | Completeness for results is completeness for values and for positions together | Exact | [CompletenessKinds](Sectio/CompletenessKinds.lean) |
| `resultComplete_iff_context` | `p` is complete for all results iff `p >>= k` recognizes for every `k` that recognizes by itself | Exact | [CompletenessKinds](Sectio/CompletenessKinds.lean) |
| `Preserves.observable_iff` | If no choice loses anything observable, parser and relation allow the same observations | Sufficient | [Observation](Sectio/Observation.lean) |
| `retains_iff` | `Retains` holds iff the parser returns and is complete for the observation | Exact | [ObservationExact](Sectio/ObservationExact.lean) |
| `string_preserves` | Example: a string literal read in chunks, `'"' (raw+ \| escape)* '"'`, satisfies `Preserves` for whatever can be observed from the decoded string and the stop position, on every input | Example | [StringLiteral](Sectio/StringLiteral.lean) |
| `decoded_iff` | So the parser that decodes the chunks agrees with the relation | Example | [StringLiteral](Sectio/StringLiteral.lean) |
| `chunks_not_complete`, `decoded_not_lossless`, `decoded_not_orderedLL1` | It is not complete for the chunks themselves. `Lossless` and `OrderedLL1` fail, also if the chunks are decoded | Counterexample | [StringLiteral](Sectio/StringLiteral.lean) |
| `Lossless.manyTill` | When `manyTill` loses nothing | Sufficient | [ManyTill](Sectio/ManyTill.lean) |

The conditions of completeness, from strong to weak:

- `OrderedLL1` implies `Lossless` on every input, for reading the whole input.
- `Lossless` implies `Preserves`, for every observation of needed results.
- `Preserves` implies `Retains`, which is exact.

None of these can be reversed: see `orderedLL1_not_necessary`, `preserves_not_lossless` and
`preserves_not_necessary`.

String literals show that the step from `Lossless` to `Preserves` matters for an ordinary grammar.
`raw+` may stop early according to the relation, so "abc" can be split into chunks in four ways, and
the parser finds only one of them. All four decode to the same string.

### Loops and repetition

| Theorem | Statement | File |
|---|---|---|
| `countLoop_eq`, `manyTillLoop_iff` | Hand-written models of the F# loops agree with the recursive definitions | [Count](Sectio/Count.lean), [ManyTill](Sectio/ManyTill.lean) |
| `Laws.manyTill_eq_many` | `manyTill p q` has the same outcomes as `many (not q >>= fun _ => p)` followed by `q` | [ManyTill](Sectio/ManyTill.lean) |
| `Laws.manyTill_log` | The log of `manyTill` contains that of the other form, and may contain more | [ManyTill](Sectio/ManyTill.lean) |

## 4. How the theorems depend on each other

An arrow from A to B means that the proof of B uses A, directly or through lemmas. Arrows that follow
from others are left out.

```mermaid
flowchart TD
  unique["Returns.unique"]
  sound["soundness"]
  bounds["Returns.bounds"]
  sound --> bounds

  subgraph Termination
    calls["Returns.iff_calls"]
    stays["Returns.iff_stays"]
    nolr["NoLeftRecursion.returns"]
    limit["limit_returns"]
    calls --> stays --> nolr --> limit
  end
  unique --> calls
  bounds --> stays

  subgraph Completeness
    decides["Lossless.decides"]
    lossless["Lossless.returns_iff"]
    whole["Lossless.complete_iff"]
    ll1["OrderedLL1.lossless"]
    ll1c["OrderedLL1.complete_iff"]
    ctx["resultComplete_iff_context"]
    pres["Preserves.decides"]
    obs["Preserves.observable_iff"]
    ret["retains_iff"]
    decides --> lossless --> whole --> ll1c
    decides --> ll1 --> ll1c
    pres --> obs
    pres --> ret
  end
  unique --> decides
  unique --> ctx
  unique --> pres
  sound --> lossless
  sound --> ctx
  sound --> obs
  bounds --> whole
  bounds --> ll1
  bounds --> ret
```

- The results on termination and completeness rest on two facts: the parser is sound, and it returns at
  most one result.
- The arrow from `Preserves.decides` to `retains_iff` only covers the forms without subterms, such as
  `pure`. The cases for `>>=` and `⊕` are proved again, because the conditions differ there.
- `OrderedLL1.lossless` does not use the termination theorems, because `Lossless` already contains
  termination. `OrderedLL1.returns` shows separately that termination does not depend on the choices.
- The theorems on erasure and the depth limit (except `limit_returns`), and the equations in `Laws`
  and `SpecLaws`, use none of the theorems in the diagram. The exceptions are `Equiv.soundness` and
  the laws of `manyTill`.

The arrows were read off the compiled proofs at commit `2df1952`, not drawn from memory. Nothing
updates them automatically.

## 5. Related work

This is not a systematic survey. The papers in the first two tables were consulted for the points
listed, not read in full. There is no record that the proofs were based on any of them, so they are
listed as related work, not as sources. The ideas are theirs nevertheless.

### Parser combinators and failure

| Work | What it has in common with Sectio |
|---|---|
| Hutton, [Higher-order functions for parsing](https://www.cs.tufts.edu/~nr/cs257/archive/graham-hutton/parsing.pdf) (1992) | Section 5.3 separates `Fail` from `Error`: choice tries its right side after the first, but not after the second. `nofail` turns `Fail` into `Error`. These are `recoverable`, `committed` and `must` |
| Hutton and Meijer, [Monadic parser combinators](https://people.cs.nott.ac.uk/pszgmh/monparsing.pdf) (1996) | Parsers that return a list of results, and a deterministic choice `+++` that keeps only the first. They note that `+++` changes nothing if the full choice was deterministic already |
| Leijen and Meijer, [Parsec](https://www.cs.tufts.edu/~nr/cs257/archive/daan-leijen/parsec.pdf) (2001) | Restricts backtracking and merges expected items. Unlike in Sectio, consuming input is what stops a choice from trying its right side. `try` undoes this |
| Maidl et al., [Error reporting in parsing expression grammars](https://arxiv.org/abs/1405.6646) | Labeled failures, compared with `nofail`, `try` and cuts, with a formal semantics. It credits the farthest failure position, which Sectio's logs also use, to Ford |

### Formal semantics and verified parsers

| Work | What it has in common with Sectio |
|---|---|
| Ford, [Parsing expression grammars](https://bford.info/pub/lang/peg.pdf) (2004) | Ordered choice, with a proof that the result is unique. Choice is associative, and sequencing distributes over it on the left but not on the right. Well-formed grammars handle every input, and this is not necessary. Well-formedness rules out left recursion, and also repetitions `e*` whose `e` may succeed without consuming input. In Sectio, `many` is a recursive rule, so such a repetition counts as left recursion. Ford calls handling every input "complete"; here that is termination |
| Mascarenhas, Medeiros and Ierusalimschy, [On the relation between context-free grammars and parsing expression grammars](https://arxiv.org/abs/1304.3177) (2014) | **The closest work we found.** One grammar with a nondeterministic and an ordered semantics. Ordered success implies nondeterministic success (Lemma 2.3), and the ordered result is unique (Lemma 2.4). For LL(1) grammars the two agree if alternatives that match the empty string come last (Lemmas 3.1 and 3.2). They also agree if the language of every choice has the prefix property (Lemma 5.1) |
| Danielsson, [Total parser combinators](https://www.cse.chalmers.se/~nad/publications/danielsson-parser-combinators.pdf) (2010) | Combinators with `>>=` in Agda, proved to terminate and to be correct for an inductive relation, with laws. Choice is symmetric, and all results are returned |
| Koprowski and Binsztok, [TRX](https://arxiv.org/abs/1105.2576) (2011) | A PEG interpreter in Coq, proved to terminate and to be correct |
| Blaudeau and Shankar, [A verified packrat parser interpreter for PEGs](https://arxiv.org/abs/2001.04457) (2020) | PEG parsers in PVS, proved correct for the PEG semantics itself, with a check for termination |
| Lasser et al., [A verified LL(1) parser generator](https://drops.dagstuhl.de/storage/00lipics/lipics-vol141-itp2019/LIPIcs.ITP.2019.24/LIPIcs.ITP.2019.24.pdf) (2019) | Proved sound, complete and terminating in Coq. Includes that an LL(1) grammar has no left recursion |
| Edelmann, Hamza and Kunčak, [LL(1) parsing with derivatives and zippers](https://arxiv.org/abs/1911.12737) (2020) | An LL(1) parsing algorithm, proved correct in Coq |
| Krishnaswami and Yallop, [A typed, algebraic approach to parsing](https://www.cst.cam.ac.uk/~nk480/parsing.pdf) (2019) | Types built from sets like NULLABLE and FIRST, which rule out ambiguity and left recursion |
| Medeiros and Olarte, [A semantic framework for PEGs](https://arxiv.org/abs/2011.04360) (2020) | A semantics of PEGs with local and global cuts, in Maude. It has no semantic values, and does not compare PEGs with a nondeterministic semantics |

### Completeness and pruning

| Work | What it has in common with Sectio |
|---|---|
| Drabent, [Proving completeness of logic programs with the cut](https://arxiv.org/abs/1602.08778) (2017) | Asks the same question for Prolog: when does pruning keep the answers that a specification requires? The specification may require only some answers, like `C` here. Theorem 5.4 gives a sufficient condition for finite pruned trees, not a necessary one |
| Baanen and Swierstra, [Combining predicate transformer semantics for effects](https://arxiv.org/abs/2005.00197) | Relates nondeterministic and deterministic matchers for regular languages through predicate transformers, in Agda. `Observation.before` also carries a requirement backwards through `>>=` |

### Not consulted yet

These came up in the works above or in searches, and may be closer than they look:

- Partridge and Wright, "Predictive parser combinators need four values to report errors" (1996).
- Röjemo's cut combinator, and the work of Mizushima et al. on cuts in PEGs, both discussed by Maidl et al.
- Semantics of the cut in logic programming, such as those of Apt and of Spoto, both discussed by Drabent.
- Bove and Capretta, "Modelling general recursion in type theory" (2005), for termination through accessibility.

## 6. What Sectio adds

Each row extends a known idea. The right column says what we did not find in the works in the tables
above. This is not a claim that it is new: the search was limited, and some of it may be
a special case of a general theorem.

| Known idea | What is added here |
|---|---|
| A nondeterministic and an ordered semantics for one grammar (Mascarenhas et al.) | Values and a value-dependent `>>=`, explicit commits, and logs, all in one mechanized development |
| Failures that stop backtracking (Hutton) | One-directional theorems: a result other than a committed failure stays the same, including the log, when commits are erased or a depth limit is dropped |
| Laws of ordered choice (Ford) | Laws that include logs and divergence, each compared with its counterpart for relations. Right distributivity under `must` |
| Well-formed grammars handle every input (Ford) | A necessary and sufficient condition on the calls of one run, which takes the values passed by `>>=` into account |
| LL(1) with nullable alternatives last (Mascarenhas et al.) | A condition on choices that also covers commits before reading a token, and concludes that the values agree, not only how much of the input is matched |
| Completeness for a specification under pruning (Drabent) | Completeness for the results that what follows needs, and then for what can be observed from them. A comparison of four kinds of completeness |
| An exact condition for completeness: none found | `Retains`, a condition on the choices of one run that is necessary and sufficient for termination together with completeness for an observation |

About the last row: `retains_iff` is exact, but its proof is a case analysis that uses soundness and
the uniqueness of results. `Retains` still refers to `Spec`, so it explains where results are lost
rather than making completeness easier to decide.

## 7. Open problems

**Usefulness**

- Find a condition on the grammar alone that implies `Preserves` or `Retains`, as `OrderedLL1` does for
  `Lossless`. It should accept string literals read in chunks, for which `Preserves` is now proved by
  hand (`string_preserves`).
- Find a practical grammar that needs `Retains`, because `Preserves` fails. The only example so far is a
  small term made for the purpose (`preserves_not_necessary`).

**Decidability**

- Compute the tables for `OrderedLL1` from a finite grammar, decide the condition, and prove this
  correct. For now the tables are written by hand.
- Extend `OrderedLL1` to lookahead, and to some uses of `>>=`.

**Theory**

- Is `retains_iff` an instance of a known theorem about predicate transformers, relations or pruning in
  logic programs?
- Does `resultComplete_iff_context` still hold if only computable continuations are allowed? The proof
  uses a continuation that decides an arbitrary proposition classically.
- Are the equations in `Laws` complete? That is, can two terms without rule names that are equal as
  parsers always be rewritten into each other?

## 8. Out of scope

The theorems are about the definitions in Lean. They do not say that the F# library is correct.

- **The F# code.** Its agreement with the reference implementation is tested (`tests/`), not proved. Nor
  is there a proof that links either of them to the Lean definitions.
- **Loops.** The models of the loops of `count` and `manyTill` were written by hand from the F# code. The
  loop of `many` has no model: only its recursive definition is covered.
- **Repetition without progress.** The parser diverges here. The F# library raises `EmptyRepetition`
  instead. This is proved only for the model of `manyTill` (`manyTillLoop_emptyRepetition`).
- **Resources.** Nothing is proved about stack depth, running time or memory. Termination gives no bound
  on the number of steps.
- **Functions passed to the library.** Functions in Lean always return. In F#, a function passed to
  `bind` may diverge or raise an exception.
- **Text.** Conversion to Unicode scalar values, lines and columns, and the formatting of errors are not
  modeled.
- **Compilation.** Fable and the targets it compiles to are trusted.
- **Quality of errors.** The position of an error is proved to be inside the input. Whether a message
  helps the reader is not a theorem.
- **Ambiguity.** `Lossless.unique` says that the needed result is unique, not its derivation.
