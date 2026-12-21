# Findings from the bridge

Open-ontologies (OO) v2.2.0 (commit fa0a10f2) was run with both of its OWL 2 RL rule tables. The same answers were obtained for both rule tables. Nothing here has been filed with OO or with W3C.

| OO build | Rule tables | Corpus numbers |
|---|---|---|
| v2.2.0, fa0a10f2 | `--profile owl-rl`, `--profile owl-rl-ext` | `evidence/bridge/` |

## OO's missing rules that change an answer

Four of the missing rules in OO result in a wrong answer on the corpus or on a smallest repro. Without prp-key and prp-spo2, OO misses an entailment. Without prp-fp and cls-maxqc3, OO misses an inconsistency. Three of the missing rules are documented in OO's own documentation as not evaluated. pr1-cert refuses each one and names the check.

| Rule | OO misses | Corpus runs (both premises) | Smallest repro | OO answer | pr1-cert | OO's own record |
|---|---|---|---|---|---|---|
| prp-key | an entailment, and with prp-fp an inconsistency | Keys-003 positive entailment, refused 2; Keys-006 inconsistency, refused 2; the PR1-form question `SameIndividual(:Peter :Peter_Griffin)` on Keys-004, refused 1 | `scripts/bridge/repros/prp-key` | not-entailed | refused at `noCheck (engine closure, completed)`, not derived: `<http://example.org/a> owl:sameAs <http://example.org/b>` | OO's `docs/reasoning.md`: "this engine has neither" (prp-key, prp-spo2) |
| prp-spo2 | an entailment | ObjectPropertyChain-001 positive entailment, refused 2; the PR1-form question on `hasAunt`, refused 1 | `scripts/bridge/repros/prp-spo2` | not-entailed | refused at `noCheck (engine closure, completed)`, not derived: `<http://example.org/a> <http://example.org/t> <http://example.org/c>` | OO's `docs/reasoning.md` |
| prp-fp | an inconsistency | Keys-006 (with prp-key), refused 2 | `scripts/bridge/repros/prp-fp` | consistent | refused at `consCheck (engine closure, completed)`: eq-diff1 fires | OO's `docs/decisions/0018-conformance-is-not-truth.md`: "`prp-fp` is absent too" |
| cls-maxqc3 | an inconsistency | ObjectQCR-002 consistency runs: the rule fires in the completed closure, the answer does not change | `scripts/bridge/repros/cls-maxqc3` | consistent | refused at `consCheck (engine closure, completed)`: eq-diff1 fires | absent from `RULES_EVALUATED` in OO's `src/reason.rs` |

Each repro is the smallest ontology that we found that shows the gap. run_corpus.py --repros runs them, and the results sit under repros in each summary file.

```
prp-key     HasKey(:C (:r) ()), :a and :b in :C, r(:a :v), r(:b :v)          ⊨ SameIndividual(:a :b)
prp-spo2    SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t), r(:a :b), s(:b :c) ⊨ t(:a :c)
prp-fp      FunctionalObjectProperty(:p), p(:x :a), p(:x :b), DifferentIndividuals(:a :b)   inconsistent
cls-maxqc3  :x in ObjectMaxCardinality(1 :p :C), p(:x :a), p(:x :b), :a and :b in :C,
            DifferentIndividuals(:a :b)                                                    inconsistent
```


## Gaps that change no answer

Some of the missing rules never change an answer. For example, OO does not run eq-ref, cls-thing, cls-nothing1, prp-ap, or dt-type1. It also does not derive a sameAs a from a sameAs b. Its closure is therefore never closed.

pr1-cert completes the closure by saturation before the checker decides.

| Rule the engine closure is not closed under | Runs, of the 68 that reached a closure check |
|---|---|
| eq-ref | 68 |
| cls-thing | 68 |
| cls-nothing1 | 68 |
| prp-ap | 68 |
| dt-type1 | 68 |
| scm-cls | 36 |
| scm-op | 14 |
| scm-dp | 14 |
| prp-key | 12 |
| scm-sco | 8 |
| scm-eqc2 | 8 |
| eq-trans | 8 |
| eq-rep-s | 8 |
| eq-rep-o | 8 |
| prp-spo2 | 4 |
| prp-fp | 2 |
| cls-maxqc3 | 2 |

## Language tags in OO's functional-syntax reader

OO lowercases language tags when it reads OFN. For example, the tag "en-GB" will be converted to "en-gb". RDF(O1) does not change the tag. pr1-cert refuses all_constructs.ofn at the structural check and names the one triple on each side.

| Fixture | Check | Detail |
|---|---|---|
| OO's `tests/fixtures/ofn/all_constructs.ofn` | `structural: asserted graph = RDF(O1)` | 1 asserted triple not in RDF(O1), 1 triple of RDF(O1) not asserted; the literal is `"…"@en-gb` on OO's side and `"…"@en-GB` in RDF(O1) |

## W3C test metadata

Three W3C tests sit badly with their labels. ReflexiveProperty-001 is labelled OWL 2 RL, but OWL 2 RL does not have reflexive properties. Two FS2RDF tests are labelled OWL 2 RL, but their premises fail OWL 2 DL typing.

pr1-cert refuses all three and names the check.

| Test | W3C label | What the premise does | pr1-cert |
|---|---|---|---|
| New-Feature-ReflexiveProperty-001 | profiles EL, QL, RL | `ReflexiveObjectProperty`, which the OWL 2 RL grammar (Profiles §4.2) leaves out | refused at `O1.InRL: RLGrammar` |
| FS2RDF-domain-range-simple-ar | species DL, profiles EL, QL, RL | declares `:p3`, `:p4`, `:p5`, `:p6` as data properties and uses them in `ObjectPropertyRange`, `ObjectPropertyDomain`, `AnnotationPropertyDomain`, `AnnotationPropertyRange` | refused at `O1.InRL: Typing` |
| FS2RDF-equivalent-classes-3-annotation-ar | species DL, profiles EL, QL, RL | uses the classes `:a`, `:b`, `:c` with no declaration (Structural Specification §5.8.1) | refused at `O1.InRL: Typing` |

## Finding 10

OOCert accepts a cls-int1 step over the list rdf:nil with no typing premise, and thus concludes that x rdf:type c for any x. No pinned W3C rule licenses this, and Lean shows the conclusion does not follow. pr1-cert refuses such a step. A well-formed O1 never produces this list.

```lean
theorem Finding10.not_entailed (rd : Reading) :
    OOCert.checkCert A [step] = true ∧
    ¬ FOEntails ((RLTheory Sound.Gap.Dnil).add (rd.FO G)) (FOsk [t])
```

Source: `OwlRlPr1/Bridge/Finding.lean`. Refused by: `armOK`.

## The repaired statement

The corpus shows no new defect in the repaired statement of PR1. The only new finding is Finding 10, which is related to OOCert.
