# OWL 2 RL Theorem PR1 in Lean 4: the full definitions, counterexamples, and a proof of the corrected theorem

This project now has the full definitions needed to state Theorem PR1 of the OWL 2 Profiles Recommendation and to prove a repaired version. We have the whole OWL 2 syntax, with OWL 2 RL as checks, the Direct Semantics with the datatype map as a parameter, the RDF mapping with annotations, and all 78 rules. We have also stated PR1 as written and as a repaired version, and have refuted the original. We have also proved a corrected version of PR1, in both directions.

Lean 4.33.1, core only, no Mathlib, no dependencies. Local project.

## The claim

OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012, §4.3, https://www.w3.org/TR/owl2-profiles/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules:

> Theorem PR1. Let R be the OWL 2 RL/RDF rules as defined above. Furthermore, let O1 and O2 be OWL 2 RL ontologies satisfying the following properties: neither O1 nor O2 contains a IRI that is used for more than one type of entity (i.e., no IRIs is used both as, say, a class and an individual); O1 does not contain SubAnnotationPropertyOf, AnnotationPropertyDomain, and AnnotationPropertyRange axioms; and each axiom in O2 is an assertion of the form as specified below, for a, a1, ..., an named individuals: ClassAssertion( C a ) where C is a class, ObjectPropertyAssertion( OP a1 a2 ) where OP is an object property, DataPropertyAssertion( DP a v ) where DP is a data property, or SameIndividual( a1 ... an ). Furthermore, let RDF(O1) and RDF(O2) be translations of O1 and O2, respectively, into RDF graphs as specified in the OWL 2 Mapping to RDF Graphs [OWL 2 RDF Mapping]; and let FO(RDF(O1)) and FO(RDF(O2)) be the translation of these graphs into first-order theories in which triples are represented using the T predicate — that is, T(s, p, o) represents an RDF triple with the subject s, predicate p, and the object o. Then, O1 entails O2 under the OWL 2 Direct Semantics [OWL 2 Direct Semantics] if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2)) under the standard first-order semantics.

The Recommendation gives a proof sketch only.

## The corrected theorem (`OwlRlPr1/Full/Corrected/`)

We have proven the corrected version of Theorem PR1 in Lean. We have done this in both directions for every datatype map and both readings of the blank nodes. The theorem is pr1Corrected, over all 78 rules.

There are two variants. pr1CorrectedData adds the following rules: cls-maxdqc1 and cls-maxdqc2. pr1CorrectedGuarded keeps anonymous individuals in O1 and guards prp-key.

```lean
structure PR1CorrectedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop
    extends PR1RepairedHyp D O1 O2 where
  fresh1 : O1.FreshDatatypes D
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

def PR1Corrected (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1CorrectedHyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

theorem pr1Corrected (D : DatatypeMap) (rd : Reading) : PR1Corrected D rd
```

PR1CorrectedHyp adds three conditions to PR1RepairedHyp. The first one is repair (e) for datatype definitions. Finding 8 shows that this is necessary. The second and third conditions are the ones of Gaps A and B. The Recommendation asks for both, but our first formalisation did not include them. pr1Corrected_nonvacuous shows that the hypotheses can hold, with both sides of the theorem true, for a datatype map that meets the §2.1 requirement.

Witnesses.lean checks that no counterexample depends on the gaps. Every witness ontology meets Structural Spec §5. The datatype maps of Finding 8 meet the §2.1 requirement. Finding 8 still holds, with both gaps closed. PR1 is still false for a datatype map that meets the §2.1 requirement.

Xsd.lean gives a concrete datatype map, Dxsd. It contains xsd:integer, xsd:nonNegativeInteger and xsd:string. The lexical maps of XML Schema 1.1 are included in this map. The map meets CoincidesNNI. In Dxsd, `"5"` and `"6"` have distinct values and `"1"^^xsd:string` has a value. So, for a map that meets the §2.1 requirement, Finding 4 and the PROF-2 port hold.

| Theorem | Statement |
|---|---|
| `pr1Corrected` | `PR1Corrected D rd` for every `D` and `rd`: completeness from `Complete.pr1Repaired2_complete`, soundness from `Sound.pr1_sound` |
| `pr1CorrectedData` | `PR1CorrectedData D rd`, for `RLTheoryData D` under `PR1RepairedDataHyp` with the three conditions |
| `pr1CorrectedGuarded` | `PR1CorrectedGuarded D rd`, for `RLTheoryGuarded D` under `PR1RepairedGuardedHyp` with the three conditions, from `Complete.pr1RepairedGuarded_complete` and `Sound.pr1Guarded_sound` |
| `pr1Corrected_nonvacuous` | `PR1CorrectedHyp Sound.Gap.Dnni Onv O2nv`, and both the Direct and the first-order entailment hold |
| `Witnesses.witnesses_reservedOK` | the witnesses of Findings 1 to 4, of the PROF-2 port, of Finding 8 and of `GuardedNV` meet `ReservedOK` |
| `Witnesses.finding8_maps_coincide` | `D8`, `D9` and `Dbar` meet `CoincidesNNI`, since none contains xsd:nonNegativeInteger |
| `Witnesses.finding8_survives_gaps`, `finding8_nonempty_survives_gaps` | the Finding 8 witnesses meet `PR1SoundHyp`; the Direct entailment holds and the first-order one fails |
| `Witnesses.pr1_original_false_closed` | `¬ PR1Original Sound.Gap.Dnni rd`, with `CoincidesNNI Dnni` and a witness that meets `ReservedOK` |
| `Xsd.Dxsd_coincides`, `Dxsd_separates` | `Dxsd` meets `CoincidesNNI` and `SeparatesCards` |
| `Xsd.Dxsd_side_conditions` | `"5"` and `"6"` of xsd:integer have the values 5 and 6, and `"1"^^xsd:string` has a value |
| `Xsd.prof1_Dxsd`, `pr1_fails_Dxsd`, `pr1_original_false_Dxsd` | Finding 4, the PROF-2 port and `¬ PR1Original Dxsd rd` for `Dxsd` |

## The full development

The Direct Semantics tables and the rules are all fields in Lean. The docstring of each field is the exact cell text from w3c-pinned, and its check.py passes on both modules: 62 of 62 for Direct Semantics Tables 1 and 3 to 10, and 78 of 78 for Profiles Tables 4 to 9. The second gate makes sure that each rule field names the rule it states.

We use one syntax for all of OWL 2. We carve out OWL 2 RL with three decidable sort checks for subclass, superclass and equivalence positions. The profile itself restricts where constructs can be used. The semantics and the mapping are defined once for the entire language, so separate RL types would mean three copies of each, which is not what we want.

| Module | Lines | Contents |
|---|---|---|
| `OwlRlPr1/Full/Syntax.lean` | 321 | IRIs, literals, individuals, every class expression, data range, axiom and annotation of the structural specification |
| `OwlRlPr1/Full/Datatype.lean` | 147 | the datatype map as a parameter, with its assumptions as fields; the 32 RL datatypes |
| `OwlRlPr1/Full/Uses.lean` | 388 | entity uses, literals, datatypes and anonymous individuals of expressions and ontologies |
| `OwlRlPr1/Full/RL.lean` | 683 | RL sorts (`isSub`, `isSuper`, `isEquiv`), well-formedness, §5.8.1 typing, punning, §11.2 global restrictions incl. anonymous individuals, `InRL`, `OverMap` |
| `OwlRlPr1/Full/Direct.lean` | 325 | interpretations with NAMED, Tables 1 and 3-10, re-interpretation of anonymous individuals (§2.4), `DEntails` |
| `OwlRlPr1/Full/Pinned/DirectSemantics.lean` | 865 | the 62 pinned rows, proved to hold of the definitions |
| `OwlRlPr1/Full/RDF.lean` | 646 | T(O) for every construct (Table 1), TANN (Table 2), annotated axioms (§2.3), positional fresh blank nodes, SEQ |
| `OwlRlPr1/Full/FO.lean` | 406 | first-order syntax and semantics, FO(G) existential and Skolem, `false` as ⊥, `FOEntails.mono` |
| `OwlRlPr1/Full/Rules.lean` | 570 | the 78 rules, list rules as schemas by length, datatype rules over the map, `RLTheory`, `RLTheoryOn`, `RuleName.count` |
| `OwlRlPr1/Full/Pinned/Rules.lean` | 1395 | the 78 pinned rules; a structure satisfies R iff it satisfies Tables 4-9 |
| `OwlRlPr1/Full/Statement.lean` | 361 | `PR1Original`, `PR1Repaired` and the two alternative repairs |
| `OwlRlPr1/Full/SafeModel.lean`, `SafeModelRules.lean` | 397, 581 | a model of all 78 rules and FO(G) for every graph passing a decidable check |
| `OwlRlPr1/Full/Port.lean` | 520 | the fragment's counterexamples on the full definitions |
| `OwlRlPr1/Full/Findings.lean` | 438 | Findings 1-4 |
| `OwlRlPr1/Full/NonVacuity.lean` | 196 | a Direct model, a model of R ∪ FO(RDF(O)), and a repaired instance where both sides hold |
| `OwlRlPr1/Full/Sound/Model.lean`, `Basic.lean` | 501, 318 | the first-order structure built from a Direct model, and its basic lemmas |
| `OwlRlPr1/Full/Sound/Rules.lean` | 1576 | the 78 rules, `prpKeyNamed`, `cls-maxdqc1` and `cls-maxdqc2` hold in the structure |
| `OwlRlPr1/Full/Sound/Good.lean`, `Graph.lean`, `Axioms.lean` | 783, 530, 992 | RDF(O1) holds in the structure, under both readings |
| `OwlRlPr1/Full/Sound/ReadBack.lean` | 268 | J satisfies every O2 whose graph holds in the structure |
| `OwlRlPr1/Full/Sound/Main.lean` | 130 | `PR1Sound`, `PR1SoundData`, `PR1SoundGuarded` and their soundness direction |
| `OwlRlPr1/Full/Sound/Gaps.lean` | 548 | Gaps A and B; the two new conditions against Structural Spec §5 and Direct Semantics §2.1; non-vacuity |
| `OwlRlPr1/Full/Sound/Pins.lean` | 1758 | 430 axiom pins |
| `OwlRlPr1/Full/Pins.lean` | 1066 | 263 axiom pins |
| `OwlRlPr1/Full/Complete/Apply.lean` | 743 | the rules used by the completeness proof, as implications in a structure; `LIST` matching |
| `OwlRlPr1/Full/Complete/Interp.lean` | 437 | the term interpretation J read off a model of the rules |
| `OwlRlPr1/Full/Complete/ClassExpr.lean` | 705 | the subclass and superclass lemmas over the RL grammar, data ranges included |
| `OwlRlPr1/Full/Complete/Nary.lean`, `Axioms.lean` | 148, 771 | every RL axiom holds in J |
| `OwlRlPr1/Full/Complete/Vocab.lean`, `Lits.lean` | 239, 227 | the triples, datatypes and literals of an axiom in RDF(O) |
| `OwlRlPr1/Full/Complete/Statement.lean` | 68 | repair (e), `PR1Repaired2`, `PR1RepairedData2` |
| `OwlRlPr1/Full/Complete/Theorem.lean` | 738 | the completeness theorems and the inconsistency theorem |
| `OwlRlPr1/Full/Complete/Finding.lean` | 578 | Finding 8 and Theorem DS1, with empty and with nonempty value spaces, and for the guarded variant |
| `OwlRlPr1/Full/Complete/Lift.lean` | 879 | J with a fresh, isolated element for each IRI outside a chosen set |
| `OwlRlPr1/Full/Complete/Guarded.lean` | 564 | completeness of the guarded rule sets, and an instance with a key and an anonymous individual |
| `OwlRlPr1/Full/Complete/NonVacuity.lean` | 47 | `PR1Repaired2Hyp` and `PR1RepairedData2Hyp` with a non-trivial entailment |
| `OwlRlPr1/Full/Complete/Pins.lean` | 1467 | 362 axiom pins |
| `OwlRlPr1/Full/Corrected/Theorem.lean` | 102 | `PR1CorrectedHyp`, `pr1Corrected`, `pr1CorrectedData`, `pr1CorrectedGuarded`, `pr1Corrected_nonvacuous` |
| `OwlRlPr1/Full/Corrected/Witnesses.lean` | 84 | every counterexample meets Structural Spec §5 and the §2.1 requirement |
| `OwlRlPr1/Full/Corrected/Xsd.lean` | 194 | `Dxsd`, a datatype map with xsd:integer, xsd:nonNegativeInteger and xsd:string, and the findings for it |
| `OwlRlPr1/Full/Corrected/Pins.lean` | 83 | 18 axiom pins |

## The statements

PR1Original is the theorem as the Recommendation states it. PR1Repaired adds 4 repairs. The table below contains the repairs with their reasons. Both take a datatype map and a reading of blank nodes. Both statements are false. The counterexamples below refute PR1Original. Finding 8 and Gaps A and B refute PR1Repaired. PR1Corrected adds repair (e) and the two gap conditions to PR1Repaired. In Lean, we have proven PR1Corrected.

```lean
def PR1Conclusion (D : DatatypeMap) (R : Theory) (rd : Reading) (O1 O2 : Ontology) : Prop :=
  DEntails D O1 O2 ↔ FOEntails (R.add (rd.FO (RDF O1))) (FOex (RDF O2))

def PR1Original (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1Hyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

def PR1Repaired (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1RepairedHyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2
```

| `PR1RepairedHyp` fields kept from PR1 | |
|---|---|
| `rl1`, `rl2`, `map1`, `map2` | O1 and O2 are OWL 2 RL ontologies over D (`InRL`, `OverMap D`) |
| `pun1`, `pun2` | no punning |
| `noAnn1` | no SubAnnotationPropertyOf, AnnotationPropertyDomain, AnnotationPropertyRange in O1 |
| `imports1`, `imports2` | no imports (not modelled) |

| Repair | Field | Reason | Lean |
|---|---|---|---|
| (a) no anonymous individual in O1 | `anon1` | Table 9 needs x, y and zi in NAMED, and "NAMED is a subset of ΔI such that (a)I ∈ NAMED for each named individual a ∈ VI" (§2.2); prp-key has no guard | `Port.pr1_original_false`, `Findings.pr1_original_false_any` |
| (b) no `DataMaxCardinality( n DPE DR )` in O1 | `noQDMax1` | RL admits it (§4.2.3), Table 1 maps it to `owl:onDataRange`, which no rule reads | `Findings.prof1_letter` |
| (c) O2 may declare the classes and properties its assertions use | `o2` | §5.8.1: "If an object property with an IRI I occurs in some axiom in Ax, then I is declared in Ax as an object property"; an O2 of assertions declares nothing | `Port.only_assertions_untyped` |
| (d) O2 has no ontology IRI, no ontology annotations, no axiom annotations | `o2` | Table 1 header rows and §2.3.1 reification produce triples no rule derives | `Findings.finding2_iri`, `finding2_annotation`, `finding3` |
| (e) every datatype O1 defines is outside NDT, is not rdfs:Literal and is not in the OWL 2 datatype map | `fresh1` of `PR1Repaired2Hyp` | Direct Semantics §2.2: "⋅ DT is the same as in D for each datatype DT ∈ NDT"; Table 8: "(DT)DT = (DR)DT"; dt-type2 and dt-not-type range over RL datatypes only | `Complete.finding8` |

| Alternative | Change |
|---|---|
| `PR1RepairedDataRules` | (b) dropped; rules `cls-maxdqc1` and `cls-maxdqc2` added (`RLTheoryData`) |
| `PR1RepairedGuarded` | (a) dropped; prp-key guarded on `?x`, `?y` and every object-key value with `owl:NamedIndividual` (`prpKeyNamed`); O1 declares its named individuals; complete with repair (e), refuted without it by Finding 8 |
| `PR1RepairedGuardedXY` | as above with the guard on `?x`, `?y` only; complete with repair (e), not sound by Finding 1 |
| `PR1Repaired2` | `PR1Repaired` with repair (e) |
| `PR1RepairedData2` | `PR1RepairedDataRules` with repair (e) |
| `PR1Corrected` | `PR1Repaired2` with `reserved1` (Gap A) and `cards` (Gap B); proved, `pr1Corrected` |
| `PR1CorrectedData` | `PR1RepairedData2` with the two gap conditions; proved, `pr1CorrectedData` |
| `PR1CorrectedGuarded` | `PR1RepairedGuarded` with repair (e) and the two gap conditions; proved, `pr1CorrectedGuarded` |

## The completeness direction

We have proved the completeness direction in Lean. If O1 entails O2 under the Direct Semantics, then FO(RDF(O1)) together with the rules entails FO(RDF(O2)). This holds for every datatype map, for both readings of blank nodes, and over all 78 rules. It needs one more repair, (e), on datatype definitions. The statement with this repair is PR1Repaired2.

We have a proof that does not compute the closure of the rules. It takes any first-order model M of the rules and of FO(RDF(O1)) and reads a Direct interpretation J off it. The objects of J are RDF terms, identified when M has owl:sameAs between them. A class holds of x when M has the rdf:type triple, and properties work in the same way.

We have two lemmas over the RL grammar. The first one guarantees that for a subclass expression, membership in J gives the rdf:type triple in M. The second one guarantees that for a superclass expression, the triple gives membership in J. These lemmas together guarantee that for any RL axiom in O1, the axiom holds in J.

This means that J is a model of O1 and, therefore, a model of O2. This means that every triple in RDF(O2) holds in M.

The proof does not use repair (a), the punning condition, the ban on annotation property axioms in O1, or the import conditions. So completeness holds with anonymous individuals in O1. The datatype rules are required only for the literals of RDF(O1) and RDF(O2), which proves the sufficiency half of Finding 6.

We add two rules to the current set of rules, cls-maxdqc1 and cls-maxdqc2 (Hoehndorf's repair of PROF-1, see Prior art). With these rules, DataMaxCardinality with a data range can stay in O1 and completeness is preserved. This means that the second variant of repair (b) is also complete, once repair (e) is added. The statement is PR1RepairedData2.

The proof also provides for consistency checking. If an OWL 2 RL ontology O1 with repairs (b) and (e) is inconsistent under the Direct Semantics, then FO(RDF(O1)) together with the rules entails false. The datatype rules are necessary only for the literals of RDF(O1).

PROF-1 is a case where this fails without repair (b).

| Theorem | Statement |
|---|---|
| `Complete.pr1Repaired2_complete` | `PR1Repaired2Hyp D O1 O2 → DEntails D O1 O2 → FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2))` |
| `Complete.pr1Repaired2_complete_on` | the same with `RLTheoryOn D (RDF O1 ++ RDF O2)` for `RLTheory D` |
| `Complete.pr1RepairedData2_complete` | the same for `PR1RepairedData2Hyp` and `RLTheoryData D` |
| `Complete.complete`, `complete_on`, `complete_data` | the same under `CompleteHyp` and `CoreHyp`, which drop repair (a), punning, annotation property axioms and imports of O1 |
| `Complete.inconsistent_complete` | `RLOntologyHyp D O1 → ¬ Consistent D O1 → FOEntails ((RLTheoryOn D (RDF O1)).add (rd.FO (RDF O1))) .falsum` |
| `Complete.pr1Repaired2_of_sound`, `pr1RepairedData2_of_sound` | the soundness half of `PR1Repaired2` (`PR1RepairedData2`) gives `PR1Repaired2` (`PR1RepairedData2`) |
| `Complete.onv_complete`, `onv_complete_data` | the hypotheses hold for the pair of `NonVacuity` and the theorems give its entailment |

### Finding 8 and repair (e)

A datatype map can contain a datatype that O1 defines. If we have a :foo in NDT with an empty value space, then DatatypeDefinition( :foo rdfs:Literal ) makes O1 inconsistent. There are no rules that will fire, because dt-type2 and dt-not-type only cover the RL datatypes. This refutes PR1Repaired and PR1RepairedDataRules for this map. This is a new consequence for PR1.

The same example refutes Theorem DS1 of the Direct Semantics. Hoehndorf refuted DS1 first, as OWLSTRUCT-2 in lean-semantic-web, with a different witness and a repair of his own. Our ds1_false reproduces that finding. His repository does not connect it to PR1 and lists completeness of the repaired rule set as not done.

DS1 states that we can extend a datatype map without changing the entailment between ontologies whose datatypes are rdfs:Literal, defined in them, or in the map. If we have an empty map and we add :foo to it, a non-entailment turns into an entailment.

In the Structural Specification and the Direct Semantics, it is not required that the value spaces be nonempty. The only requirement is that the object domain and the data domain be nonempty. Direct Semantics §2.1 says: "For each datatype DT ∈ NDT, the interpretation function ⋅ DT assigns to DT a set (DT)DT called the value space of DT." Structural Specification §4 says: "The value space is the set of values of the datatype."

We don't need an empty value space for this. We can give :foo the value space {true} and a new datatype, :bar, the value space {false}. O1 and O2 will refute PR1Repaired, PR1RepairedDataRules and DS1, and the guarded variant will fail in the same way.

Repair (e) asks that every datatype O1 defines be outside of NDT, not rdfs:Literal, and not in the OWL 2 datatype map. The last two are what the global restriction on datatypes intends. For the OWL 2 datatype map, the repair is just that restriction, and an O1 without datatype definitions always meets it.

Read to the letter, the global restriction also lets rdfs:Literal or a datatype of the map be defined twice. Two definitions that agree on every literal but differ on a value with no literal make O1 inconsistent. The rules are unable to see this, which is why repair (e) has its last two conditions. It is argued, not proved in Lean.

### The guarded variant

The guarded variant is complete once repair (e) is added. In this variant anonymous individuals stay in O1, prp-key fires only when ?x, ?y and the object-key values are typed owl:NamedIndividual, and O1 declares its named individuals. We need repair (e) as well. Finding 8 also refutes PR1RepairedGuarded.

In the proof, NAMED becomes the terms typed owl:NamedIndividual in M. Every other IRI becomes a fresh element of its own, which is only in owl:Thing. O1 declares its named individuals, so they keep their terms, and every key of O1 holds because the guarded rule fires on them.

lean-semantic-web rejects the guard on ?x and ?y. Their reason is that named individuals don't have to be declared, so the guard would make the rules incomplete for PR1. Its `defects/logic/repairs/owl-profiles.md`, line 66, reads: "Rejected alternative 1: guard prp-key with `T(?x, rdf:type, owl:NamedIndividual)` and the same for ?y. Named individuals need not be declared (Schneider), so the guard would make the rules incomplete for PR1 and would change their RDF-Based behaviour."

When O1 declares its named individuals, the rules are complete with either guard. We have shown this in Lean. So their reason does not apply under our hypotheses. Without the declarations, their reason holds. The guard on ?x and ?y fails in the other direction. By Finding 1, it is not sound.

| Theorem | Statement |
|---|---|
| `Complete.pr1RepairedGuarded_complete` | `PR1RepairedGuardedHyp D O1 O2 → O1.FreshDatatypes D → DEntails D O1 O2 → FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1))) (FOex (RDF O2))` |
| `Complete.pr1RepairedGuardedXY_complete` | the same for `RLTheoryGuardedXY D` |
| `Complete.pr1RepairedGuarded_complete_of_noDatatypeDefinition` | the same as the first without `FreshDatatypes`, when `O1.definedDatatypes = []` |
| `Complete.complete_guarded_gen` | the same for any rule set whose models satisfy the rules other than prp-key and every `prpKeyNamed` instance |
| `Complete.GuardedNV.k_complete` | the first applies to `HasKey( :C ( :p ) () )` with `:C(:a)`, `:C(:b)`, `:C(_:x)`, `:p(:a :c)`, `:p(:b :c)`, `:p(_:x :c)` and O2 = `SameIndividual( :a :b )`; `k_not_anonFree`: `PR1RepairedHyp` excludes this O1 |
| `Complete.pr1RepairedGuarded_false_D8`, `pr1RepairedGuarded_false_nonempty` | without repair (e), Finding 8 refutes `PR1RepairedGuarded` |

## Findings

Findings 1 to 4 and 8 are defects of the Recommendation. Each of these is a Lean theorem. Finding 9 is about the Recommendation, but it is argued, not proved. Findings 5 to 7 record how we read parts of the text that are loose. The DS1 part of Finding 8 is Hoehndorf's OWLSTRUCT-2. The consequence for PR1 is ours. Gaps A and B are not about the Recommendation. They are gaps in our own first formalisation.

The most important of the findings is that the guarding of prp-key on the two key subjects is not enough, the key values must also be named. A guard on the key subjects alone is how some 2026 engines restrict the rule.

| # | Finding | Spec text it contradicts | Lean |
|---|---|---|---|
| 1 | A guard on `?x` and `?y` does not repair prp-key: with `HasKey( :C ( :p ) () )`, `:p(:a _:x)`, `:p(:b _:y)`, `FunctionalObjectProperty( :q )`, `:q(_:w _:x)`, `:q(_:w _:y)`, the rules derive `SameIndividual( :a :b )` and the Direct Semantics does not. The same witness refutes PR1Original for every datatype map, with named key subjects and no literal | Table 9: "( x , zi ) ∈ (OPEi)OP and ( y , zi ) ∈ (OPEi)OP and zi ∈ NAMED for each 1 ≤ i ≤ m"; §11.2 allows the anonymous tree `_:x - _:w - _:y` | `Findings.finding1`, `guardedXY_false`, `pr1_original_false_any` |
| 2 | O2 with an ontology IRI, or with only an ontology annotation, meets PR1's hypotheses, is entailed by every ontology, and its header triple is never derived, so the "only if" direction fails | Table 1: "ontologyIRI rdf:type owl:Ontology", "TANN(annotation1, ontologyIRI)"; Direct Semantics §1: annotations "have no semantic meaning" | `Findings.finding2_iri`, `finding2_annotation`, `pr1_original_false_only_if` |
| 3 | An annotated assertion in O2 is entailed but its reification triples are not, so "an assertion of the form ClassAssertion( C a )" must exclude axiom annotations | Mapping §2.3.1: "_:x rdf:type owl:Axiom . _:x owl:annotatedSource s ..." | `Findings.finding3` |
| 4 | PROF-1 (lean-semantic-web) holds to the letter with O2 = `ClassAssertion( owl:Nothing :a )`, which needs no declaration | Structural Spec §5.8, Table 5: "Declaration( Class( owl:Nothing ) )" is built in | `Findings.prof1_letter` |
| 8 | A datatype map may contain a datatype O1 defines: with `:foo` in NDT and an empty value space, `DatatypeDefinition( :foo rdfs:Literal )` is inconsistent and no rule fires; nonempty value spaces fail the same way, and so does the guarded variant; the same pairs refute Theorem DS1, which OWLSTRUCT-2 of lean-semantic-web refuted first | Direct Semantics §2.2: "⋅ DT is the same as in D for each datatype DT ∈ NDT"; Table 8: "(DT)DT = (DR)DT"; Theorem DS1: "each datatype mentioned in O1 and O2 is rdfs:Literal, a datatype defined in the respective ontology, or it occurs in NDT" | `Complete.finding8`, `finding8_data`, `pr1Repaired_false_D8`, `pr1RepairedDataRules_false_D8`, `ds1_false`; `finding8_nonempty`, `pr1Repaired_false_nonempty`, `pr1RepairedDataRules_false_nonempty`, `ds1_false_nonempty`; `pr1RepairedGuarded_false_D8`, `pr1RepairedGuarded_false_nonempty` |

| # | Recorded, not proved | Spec text | Where |
|---|---|---|---|
| 5 | The list of single-main-triple axiom types omits DatatypeDefinition, SubAnnotationPropertyOf, AnnotationPropertyDomain and AnnotationPropertyRange; the opening condition covers them | Mapping §2.3.1: "This is the case if ax' is of type SubClassOf, ..." | `AnnAxiom.toRDF` |
| 6 | dt-eq and dt-type2 must range over literals outside RDF(O1), or O2's other lexical forms of the same value are lost; `RLTheoryOn` must take RDF(O1) and RDF(O2) | Table 8: "for all literals lt1 and lt2 with the same data value" | `RLTheoryOn`; sufficiency proved: `Complete.complete_on` |
| 7 | `SameIndividual( :a :a )` with a fresh `:a` breaks completeness under a list reading; the set reading excludes it | Structural Spec §2.1: "By default, all associations are sets" | `Axiom.wf` |
| 9 | Under the letter of §11.2, rdfs:Literal or a datatype of the OWL 2 datatype map can be defined twice; two definitions that agree on every literal but not on a data value without one make O1 inconsistent unseen by the rules | Structural Spec §11.2: "Each datatype occurring in Ax satisfies exactly one of the following conditions: it is rdfs:Literal, or it is contained in the OWL 2 datatype map, or it is defined by a single datatype definition axiom in Ax" | repair (e), `Ontology.FreshDatatypes` |

## The counterexamples on the full definitions

The counterexamples carry over to the full definitions. The letter witness refutes PR1Original for every datatype map in which the literal 1 has a value, and a new witness with named key subjects refutes it for every datatype map. A third witness refutes the other direction.

| Theorem | Statement |
|---|---|
| `Port.pr1_fails_letter` | example 3 meets `PR1Hyp`; any rule set with prp-key, eq-rep-s and prp-fp entails FO(RDF(O2)) under both readings; the Direct Semantics does not |
| `Port.pr1_original_false` | `¬ PR1Original D rd`, from `pr1_fails_letter` at R = `RLTheory D`, which contains the three rules |
| `Port.pr1_false` | example 2 refutes PR1 for every rule set with prp-key and eq-rep-s, both readings |
| `Findings.pr1_original_false_any` | `¬ PR1Original D rd` for every D |
| `Findings.pr1_original_false_only_if` | the "only if" direction fails too |

repaired_sound is the soundness direction for the fragment, with 8 of the 78 rules. The soundness direction for the full syntax and all 78 rules is Sound.pr1_sound, in the next section.

## The soundness direction (`OwlRlPr1/Full/Sound/`)

We have proven the soundness direction of PR1Sound. This holds for every datatype map, under both readings of FO(RDF(O1)), with all 78 rules. PR1Sound has two hypotheses that PR1Repaired does not: O1 uses reserved IRIs only as built-in entities, and the datatype map gives the literals 0 and 1 different values.

```lean
structure PR1SoundHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop extends PR1RepairedHyp D O1 O2 where
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

theorem pr1_sound (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1SoundHyp D O1 O2) :
    FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2
```

| Theorem | Rules | Hypotheses |
|---|---|---|
| `Sound.pr1_sound` | `RLTheory D`, all 78 | `PR1SoundHyp` |
| `Sound.pr1Data_sound` | `RLTheoryData D`, with `cls-maxdqc1` and `cls-maxdqc2` | `PR1SoundDataHyp`, `PR1RepairedDataHyp` with the two conditions |
| `Sound.pr1Guarded_sound` | `RLTheoryGuarded D`, with `prpKeyNamed` | `PR1SoundGuardedHyp`, `PR1RepairedGuardedHyp` with the two conditions |
| `Sound.pr1Sound_iff_complete` | | `PR1Sound D rd` is equivalent to its completeness direction |
| `Sound.Gap.pr1Sound_hyp_onv`, `pr1Sound_hyp_Dnni` | | `PR1SoundHyp` holds of the non-vacuity instance and both sides hold |

Each footprint is `[propext, Classical.choice, Quot.sound]`.

The proof takes a Direct model J of O1 and builds a first order structure from it. The domain of the structure consists of the objects of J that we keep, the data values in J, terms for IRIs, inverse properties, class expressions, data ranges, and lists. The structure reads rdf:type as membership, owl:sameAs as identity, and the schema vocabulary as inclusion.

All 78 rules hold in the structure, and RDF(O1) holds in it under both readings. Therefore, FO(RDF(O2)) holds in it, by the entailment. We read the triples of O2 back, and that means that J satisfies O2.

The structure of the repaired theorem keeps only the objects in NAMED, because prp-key needs it. In the guarded variant the structure keeps every object. The data-rules variant uses the same structure as the repaired theorem.

## Formalisation gaps

The soundness proof found two gaps in our first formalisation: Gap A and Gap B. InRL was weaker than Structural Spec §5, and DatatypeMap was weaker than Direct Semantics §2.1. Neither is a defect in the Recommendation. Each of these gaps provides a counterexample to the soundness direction of PR1Repaired and both alternatives, so PR1Sound adds the missing condition as a hypothesis.

| Gap | Counterexample | Spec text | Lean |
|---|---|---|---|
| A, reserved IRIs used as entities | O1 = `Declaration( ObjectProperty( owl:sameAs ) )`, `:C(:a)`, `owl:sameAs(:a :b)` meets `PR1RepairedHyp` and both alternatives for every datatype map; eq-rep-s derives `:C(:b)`, and the Direct Semantics does not, since it reads `owl:sameAs` as an ordinary object property | Structural Spec §5.3: "IRIs from the reserved vocabulary other than owl:topObjectProperty and owl:bottomObjectProperty MUST NOT be used to identify object properties in an OWL 2 DL ontology."; §5.1, §5.2, §5.4, §5.5 and §5.6.1 say the same for the other entity types | `Sound.Gap.gapA`, `O1r_not_reservedOK`; condition `reserved1 : O1.ReservedOK` |
| B, a datatype map that identifies the cardinality literals | a map that gives `"0"` and `"1"` of `xsd:nonNegativeInteger` the same value; dt-eq makes the cardinality nodes equal, cls-maxc1 reads `ObjectMaxCardinality( 1 :p )` as `ObjectMaxCardinality( 0 :p )`, and `:C(:a)`, `:p(:a :b)` is inconsistent under the rules but not under the Direct Semantics | Direct Semantics §2.1: "If, however, D contains a datatype DT from the OWL 2 datatype map, then NLS(DT), NFS(DT), (DT)DT, ( LV , DT )LS for each LV ∈ NLS(DT), and ( F , v )FS for each ( F , v ) ∈ NFS(DT) are required to coincide with the definitions for DT in the OWL 2 datatype map." | `Sound.Gap.gapB`, `D01_not_separates`; condition `cards : D.SeparatesCards` |

ReservedOK is exactly Structural Spec §5.1 to §5.6. The theorem reservedOK_iff_sec5 proves it equal to the six sentences of those sections, which Sec5 quotes one by one.

CoincidesNNI states the §2.1 requirement for xsd:nonNegativeInteger. separates_of_coincides proves that this implies SeparatesCards. Val is abstract, so the values can only coincide up to an injective renaming, and we leave facets out. Dnni is a datatype map with xsd:nonNegativeInteger that meets the requirement, and with it, the hypotheses of PR1Sound hold for the non-vacuity instance.

| Theorem | Statement |
|---|---|
| `Sound.Gap.reservedOK_iff_sec5` | `O.ReservedOK ↔ Sec5 O`, with `Sec5` the sentences of Structural Spec §5.1-§5.6 over every entity use |
| `Sound.Gap.separates_of_coincides` | `CoincidesNNI D → D.SeparatesCards`; `CoincidesNNI` takes NLS and ⋅LS from XML Schema 1.1 Part 2 §3.4.20.1 (`xsdNNILex`) and (DT)DT = {0,1,2,...} |
| `Sound.Gap.Dnni_coincides`, `Dnni_contains` | `Dnni` contains `xsd:nonNegativeInteger` and meets `CoincidesNNI` |

## The fragment (`OwlRlPr1/Fragment/`)

This project checks two things in Lean 4: the OWL 2 RL/RDF rules derive an assertion that is not entailed by the Direct Semantics, in three counterexamples, and the OWL 2 RL/RDF rules are sound when we leave out the anonymous individuals. Theorem PR1 of the W3C OWL 2 Profiles Recommendation states that the OWL 2 RL/RDF rules provide exactly the Direct Semantics entailments for assertions about named individuals.

### Why the rules and the Direct Semantics disagree

The rules and the Direct Semantics disagree as to what constitutes a key in the context of NAMED. The Direct Semantics states that a key only applies to elements of NAMED, and that an anonymous individual does not have to be an element of NAMED. The rule prp-key does not have such a guard.

In RDF(O1), the anonymous individual `_:x` is a blank node and prp-key matches it and derives `_:x owl:sameAs :a`. The eq-rep-s rule then copies the other triples of `_:x` onto `:a`.

### Specification text the formalisation rests on

- Direct Semantics §2.2 (https://www.w3.org/TR/owl2-direct-semantics/): "NAMED is a subset of ΔI such that (a)I ∈ NAMED for each named individual a ∈ VI." Named and anonymous individuals are interpreted by the same function ⋅I.
- Direct Semantics §2.3.5, Table 9: "HasKey( CE ( OPE1 ... OPEm ) ( DPE1 ... DPEn ) ) | ∀ x , y , z1 , ... , zm , w1 , ... , wn : if x ∈ (CE)C and x ∈ NAMED and y ∈ (CE)C and y ∈ NAMED and ( x , zi ) ∈ (OPEi)OP and ( y , zi ) ∈ (OPEi)OP and zi ∈ NAMED for each 1 ≤ i ≤ m and ( x , wj ) ∈ (DPEj)DP and ( y , wj ) ∈ (DPEj)DP for each 1 ≤ j ≤ n then x = y"
- Direct Semantics §2.3.2: "FunctionalObjectProperty( OPE ) | ∀ x , y1 , y2 : ( x , y1 ) ∈ (OPE)OP and ( x , y2 ) ∈ (OPE)OP imply y1 = y2"
- Direct Semantics §2.4: I is a model of O "if an interpretation J = ( ΔI , ΔD , ⋅ C , ⋅ OP , ⋅ DP , ⋅ J , ⋅ DT , ⋅ LT , ⋅ FA , NAMED ) for D exists such that ⋅ J coincides with ⋅ I on all named individuals and J satisfies O."
- Direct Semantics: "OWL 2 declarations ... are not mentioned explicitly in this document", and annotations "have no semantic meaning in OWL 2 and are ignored".
- Profiles Appendix 6.3 (OWL 2 RL grammar): "Individual := NamedIndividual | AnonymousIndividual". By contrast §2.2.1 and §3.2.1: "OWL 2 EL does not support anonymous individuals.", "OWL 2 QL does not support anonymous individuals."
- Profiles §4.2.5: "HasKey := 'HasKey' '(' axiomAnnotations subClassExpression '(' { ObjectPropertyExpression } ')' '(' { DataPropertyExpression } ')' ')'"
- Profiles §4.3: "The rules are given as universally quantified first-order implications over a ternary predicate T. This predicate represents a generalization of RDF triples in which bnodes and literals are allowed in all positions".
- Profiles Table 3: "LIST[h, e1, ..., en] is used as an abbreviation for the conjunction of triples shown in Table 3, where z2, ..., zn are fresh variables".
- Profiles Table 4, eq-rep-s: "T(?s, owl:sameAs, ?s') T(?s, ?p, ?o) | T(?s', ?p, ?o)".
- Profiles Table 5, prp-key: "T(?c, owl:hasKey, ?u) LIST[?u, ?p1, ..., ?pn] T(?x, rdf:type, ?c) T(?x, ?p1, ?z1) ... T(?x, ?pn, ?zn) T(?y, rdf:type, ?c) T(?y, ?p1, ?z1) ... T(?y, ?pn, ?zn) | T(?x, owl:sameAs, ?y)".
- Profiles Table 5, prp-fp: "T(?p, rdf:type, owl:FunctionalProperty) T(?x, ?p, ?y1) T(?x, ?p, ?y2) | T(?y1, owl:sameAs, ?y2)".
- Mapping to RDF Graphs, Table 1 (https://www.w3.org/TR/owl2-mapping-to-rdf/): "HasKey( CE ( OPE1 ... OPEm ) ( DPE1 ... DPEn ) ) | T(CE) owl:hasKey T(SEQ OPE1 ... OPEm DPE1 ... DPEn ) ."; "ClassAssertion( CE a ) | T(a) rdf:type T(CE) ."; "ObjectPropertyAssertion( OP a1 a2 ) | T(a1) T(OP) T(a2) ."; "DataPropertyAssertion( DPE a lt ) | T(a) T(DPE) T(lt) ."; "SameIndividual( a1 ... an ) | T(a1) owl:sameAs T(a2) . ... T(an-1) owl:sameAs T(an) ."; "FunctionalObjectProperty( OPE ) | T(OPE) rdf:type owl:FunctionalProperty ."; and "each generated blank node (i.e., each blank node that does not correspond to an anonymous individual) is fresh in each application of a mapping rule".
- Structural Specification §5.8.1 (https://www.w3.org/TR/owl2-syntax/): "If an object property with an IRI I occurs in some axiom in Ax, then I is declared in Ax as an object property." and "An IRI I can be used as an individual in O even if I is not declared as an individual in O."
- Structural Specification §9.5: "The semantics of key axioms is specific in that these axioms apply only to individuals explicitly introduced in the ontology by name, and not to unnamed individuals".
- Structural Specification §11.2, restrictions on anonymous individuals: none in SameIndividual, DifferentIndividuals or negative assertions, and the anonymous individual graph must be a forest with the stated side conditions.

### The three counterexamples

| | O1 (besides declarations) | O2 | Rules used | Lean |
|---|---|---|---|---|
| 1 | `HasKey( :C () ( :dp ) )`, `:C(:a)`, `:C(_:x)`, `:dp(:a "1")`, `:dp(_:x "1")`, `:op(_:x :b)` | `ObjectPropertyAssertion( :op :a :b )` | prp-key, eq-rep-s | `pr1_fails`, `pr1_fails_declared` |
| 2 | `HasKey( :C () ( :dp ) )`, `:C(:a)`, `:C(:b)`, `:C(_:x)`, `:dp(:a "1")`, `:dp(_:x "1")`, `:dp(_:x "2")`, `:dp(:b "2")` | `SameIndividual( :a :b )` | prp-key, eq-rep-s | `pr1_fails_strict` |
| 3 | `HasKey( :C () ( :dp ) )`, `:C(:a)`, `:C(_:x)`, `:dp(:a "1")`, `:dp(_:x "1")`, `FunctionalObjectProperty( :f )`, `:f(_:x :c)`, `:f(:a :d)` | `SameIndividual( :c :d )` | prp-key, eq-rep-s, prp-fp | `pr1_fails_letter` |

Each O1 declares every class and property it uses. Each comes with a finite countermodel in which `_:x` denotes an object outside NAMED (`Iw`, `Iws`, `Iwf`), a proof that O1 is consistent, and a proof that FO(RDF(O2)) holds in every first-order structure that satisfies FO(RDF(O1)) and the rules.

The O2 with a property assertion is open to an objection, because it does not meet the typing constraints of OWL 2 DL. PR1 lets O2 contain only assertions. In the case of Example 1, the property assertion would not be allowed because the property has not been declared. In Examples 2 and 3, the use of SameIndividual in O2 is appropriate because individuals do not need to be declared. These examples meet every hypothesis.

`only_assertions_untyped` proves the general point: an O2 made only of PR1 assertions that uses any class or property fails the typing constraints. `pr1_fails_declared` shows example 1 still refutes PR1 when O2 is given the declaration of `:op`.

The headline statement, as written in `OwlRlPr1/Fragment/Counterexample.lean`:

```lean
theorem pr1_fails_letter (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula)
    (hf : R prpFp.toFormula) :
    PR1HypStrict O1f O2f ∧
    FOEntails (R.add (FOex (RDF O1f))) (FOex (RDF O2f)) ∧
    FOEntails (R.add (FOsk (RDF O1f))) (FOex (RDF O2f)) ∧
    ¬ DEntails O1f O2f
```

`R` is any set of first-order sentences containing the three rules, so in particular the OWL 2 RL/RDF rules: adding rules can only add entailments (`FOEntails.mono`).

### How FO of a graph is read

PR1 never defines FO of a graph beyond writing triples with the predicate T. We formalise three readings of blank nodes in the premise: existential variables (`FOex`, the usual RDF reading and the weakest premise), Skolem constants (`FOsk`) and free variables (`FOfree`). The entailment is proved under all three.

Conclusions are always read existentially.

### Modelling choices

We have to make some choices about what we want to model. We have no IRI or imports in our ontologies, so the header is a blank node on both sides. The axiom closure is the ontology itself. We read the typing constraints as stated: every class and property used must be declared, and individuals need not be declared.

In each of the countermodels, NAMED is exactly the set of objects that interpret named individuals. So the result holds whether NAMED means that set or any larger set. Literals denote themselves, so "1" and "2" are distinct data values.

The rest of the encoding: ΔI and ΔD are separate Lean types, so they are disjoint; `Interp.reinterp` is the J of §2.4; the keys of Table 9 are stated with the universally quantified zi and wj moved into the antecedent as existentials; the rules are deep-embedded first-order sentences (`Rule.toFormula`, the universal closure of body → head) with Tarski satisfaction (`Formula.sat`); list cells of `T(SEQ ...)` are the fresh blank nodes `cell k j` (axiom index, position).

### The repaired statement

`repaired_sound` proves the soundness direction for any O1 in the fragment with no anonymous individual and no punning, any O2 of PR1 assertions, and any rule set built from prp-key for every key length, prp-fp and six equality rules. The proof builds a first-order model from a Direct model whose domain holds only NAMED objects.

```lean
theorem repaired_sound (O1 O2 : Ontology) (R : Theory) (hR : ∀ φ, R φ → SafeRule φ)
    (hpun : PunningFree O1) (hanon : AnonFree O1) (h2 : OnlyPR1Assertions O2)
    (hent : FOEntails (R.add (FOsk (RDF O1))) (FOex (RDF O2))) : DEntails O1 O2
```

The six equality rules are eq-ref, eq-sym, eq-trans, eq-rep-s, eq-rep-p and eq-rep-o. `repaired_sound_ex` is the same with the existential reading. `repaired_direct` and `repaired_direct_s` check the counterexample shapes with `_:x` replaced by a fresh named `:n`: the Direct entailment then holds, and `repaired_direct_via_general` gets the first one from `repaired_sound`.

## What is not proved

We have done the proof in both directions of PR1Corrected, and of its two variants. PR1Repaired itself is false. Finding 8 refutes it, and so do Gaps A and B. We have not proved Finding 9 in Lean. We have also not proved the witness that shows the guards are not complete without declarations. We have not modelled imports. Every statement assumes there are no imports. We have formalised the XSD value spaces only for xsd:nonNegativeInteger, which Gap B needs. We have also formalised the XSD value spaces for xsd:integer and xsd:string in Dxsd. We haven't formalised the facets. Therefore, every result holds for any datatype map that has the stated fields and meets the stated conditions.

## Prior art

The prp-key counterexample is an independent reproduction, not a discovery. Robert Hoehndorf published the same defect as PROF-2 in bio-ontology-research-group/lean-semantic-web, commit 061a7181d1, on 10 December 2026. In April 2009 the OWL Working Group discussed that the hasKey rule fires on blank nodes. In 2011 Boris Motik said that keys do not take blank nodes into account.

Hoehndorf also refuted Theorem DS1 first as OWLSTRUCT-2 in the same repository and same commit. His witness is different from the one we use in ds1_false.

PROF-1 is in Hoehndorf's repository too. His repair for it adds two rules, cls-maxdqc1 and cls-maxdqc2. Our two rules are the same. They have the same names. pr1CorrectedData proves both directions with those two rules, given repair (e) and the two gap conditions.

- PROF-2: https://github.com/bio-ontology-research-group/lean-semantic-web/commit/061a7181d1 (witness O2 = `ClassAssertion( :D :a )`, with a declaration in the conclusion file).
- OWLSTRUCT-2, same commit, now in `defects/logic/owl-structural.md`, Lean `TheoremDS1_false` in `LeanSemanticWeb/Specs/OwlDirectSemantics/Findings.lean`: D = {xsd:integer}, D' = D with ex:dt, O1 = { Declaration( Datatype( ex:dt ) ), DatatypeDefinition( ex:dt xsd:integer ) }, O2 = { SubClassOf( owl:Thing owl:Nothing ) }; repair: "require that datatypes defined in O1, O2 are not in NDT'".
- PROF-1 and its repair: `defects/logic/owl-profiles.md` and `defects/logic/repairs/owl-profiles.md` in the same repository, where the two rules are new rows of Profiles Table 6.
- Michael Schneider, 6 April 2009: "the OWL 2 RL rules would become unsound w.r.t. OWL 2 Full, because they would fire "without restriction" (even on bNodes, for example)", if owl:hasKey were restricted to owl:NamedIndividual; Peter Patel-Schneider replied "This is fine by me." https://lists.w3.org/Archives/Public/public-owl-wg/2009Apr/0096.html and https://lists.w3.org/Archives/Public/public-owl-wg/2009Apr/0099.html
- "Scope of haskey?" thread, September 2011, where Boris Motik wrote "The ontology should be consistent because keys don't take into account blank nodes": https://lists.w3.org/Archives/Public/public-owl-comments/2011Sep/0001.html to 0003.html

## Files

The full development is listed above. The fragment:

| File | Contents |
|---|---|
| `OwlRlPr1/Fragment/Syntax.lean` | IRIs, individuals, axioms, PR1's hypotheses, RL restrictions, typing constraints |
| `OwlRlPr1/Fragment/Direct.lean` | Direct Semantics interpretations, satisfaction, models, entailment |
| `OwlRlPr1/Fragment/RDF.lean` | The mapping RDF(O) |
| `OwlRlPr1/Fragment/FO.lean` | First-order syntax and semantics, FO(G) in three readings, the rules |
| `OwlRlPr1/Fragment/Counterexample.lean` | The three counterexamples and `pr1_false` |
| `OwlRlPr1/Fragment/Repair.lean` | The named variants and `repaired_sound` |
| `OwlRlPr1/Fragment/Pins.lean` | One axiom pin per fragment theorem |
| `AxiomAudit.lean` | Walks every constant, module and pin of the library |
| `PinGate.lean` | Each pinned rule field carries its table label and states its rule |
| `scripts/gates.sh` | `lake clean`, `lake build`, and the two w3c-pinned checks |

## Build and gates

```
export PATH="$HOME/.elan/bin:$PATH"
lake clean && lake build
python3 ~/projects/w3c-pinned/check.py --doc ds --lean --module OwlRlPr1.Full.Pinned.DirectSemantics --project .
python3 ~/projects/w3c-pinned/check.py --doc profiles --lean --module OwlRlPr1.Full.Pinned.Rules --project .
```

We have a lake build with three gates: the axiom pins, the audit and the rule-name gate. We broke each of them on purpose; the build failed every time, and then we reverted.

The gates are only valid from lake clean. The audit reads the pin files through IO, so an incremental lake build will not notice a deleted pin. We tested this: gates.sh caught a deleted pin, and an incremental build did not.

Every footprint is a subset of `[propext, Classical.choice, Quot.sound]`.
