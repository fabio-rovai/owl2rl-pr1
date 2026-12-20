# OWL 2 RL Theorem PR1: counterexamples and a repair, in Lean 4

This project checks two things in Lean 4: the OWL 2 RL/RDF rules derive an assertion that is not entailed by the Direct Semantics, in three counterexamples, and the OWL 2 RL/RDF rules are sound when we leave out the anonymous individuals. Theorem PR1 of the W3C OWL 2 Profiles Recommendation states that the OWL 2 RL/RDF rules provide exactly the Direct Semantics entailments for assertions about named individuals.

Lean 4.33.1, core only, no Mathlib, no dependencies. Local project.

## The claim

OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012, §4.3, https://www.w3.org/TR/owl2-profiles/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules:

> Theorem PR1. Let R be the OWL 2 RL/RDF rules as defined above. Furthermore, let O1 and O2 be OWL 2 RL ontologies satisfying the following properties: neither O1 nor O2 contains a IRI that is used for more than one type of entity (i.e., no IRIs is used both as, say, a class and an individual); O1 does not contain SubAnnotationPropertyOf, AnnotationPropertyDomain, and AnnotationPropertyRange axioms; and each axiom in O2 is an assertion of the form as specified below, for a, a1, ..., an named individuals: ClassAssertion( C a ) where C is a class, ObjectPropertyAssertion( OP a1 a2 ) where OP is an object property, DataPropertyAssertion( DP a v ) where DP is a data property, or SameIndividual( a1 ... an ). Furthermore, let RDF(O1) and RDF(O2) be translations of O1 and O2, respectively, into RDF graphs as specified in the OWL 2 Mapping to RDF Graphs [OWL 2 RDF Mapping]; and let FO(RDF(O1)) and FO(RDF(O2)) be the translation of these graphs into first-order theories in which triples are represented using the T predicate — that is, T(s, p, o) represents an RDF triple with the subject s, predicate p, and the object o. Then, O1 entails O2 under the OWL 2 Direct Semantics [OWL 2 Direct Semantics] if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2)) under the standard first-order semantics.

The Recommendation gives a proof sketch only.

## Why the rules and the Direct Semantics disagree

The rules and the Direct Semantics disagree as to what constitutes a key in the context of NAMED. The Direct Semantics states that a key only applies to elements of NAMED, and that an anonymous individual does not have to be an element of NAMED. The rule prp-key does not have such a guard.

In RDF(O1), the anonymous individual `_:x` is a blank node and prp-key matches it and derives `_:x owl:sameAs :a`. The eq-rep-s rule then copies the other triples of `_:x` onto `:a`.

## Specification text the formalisation rests on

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

## The three counterexamples

| | O1 (besides declarations) | O2 | Rules used | Lean |
|---|---|---|---|---|
| 1 | `HasKey( :C () ( :dp ) )`, `:C(:a)`, `:C(_:x)`, `:dp(:a "1")`, `:dp(_:x "1")`, `:op(_:x :b)` | `ObjectPropertyAssertion( :op :a :b )` | prp-key, eq-rep-s | `pr1_fails`, `pr1_fails_declared` |
| 2 | `HasKey( :C () ( :dp ) )`, `:C(:a)`, `:C(:b)`, `:C(_:x)`, `:dp(:a "1")`, `:dp(_:x "1")`, `:dp(_:x "2")`, `:dp(:b "2")` | `SameIndividual( :a :b )` | prp-key, eq-rep-s | `pr1_fails_strict` |
| 3 | `HasKey( :C () ( :dp ) )`, `:C(:a)`, `:C(_:x)`, `:dp(:a "1")`, `:dp(_:x "1")`, `FunctionalObjectProperty( :f )`, `:f(_:x :c)`, `:f(:a :d)` | `SameIndividual( :c :d )` | prp-key, eq-rep-s, prp-fp | `pr1_fails_letter` |

Each O1 declares every class and property it uses. Each comes with a finite countermodel in which `_:x` denotes an object outside NAMED (`Iw`, `Iws`, `Iwf`), a proof that O1 is consistent, and a proof that FO(RDF(O2)) holds in every first-order structure that satisfies FO(RDF(O1)) and the rules.

The O2 with a property assertion is open to an objection, because it does not meet the typing constraints of OWL 2 DL. PR1 lets O2 contain only assertions. In the case of Example 1, the property assertion would not be allowed because the property has not been declared. In Examples 2 and 3, the use of SameIndividual in O2 is appropriate because individuals do not need to be declared. These examples meet every hypothesis.

`only_assertions_untyped` proves the general point: an O2 made only of PR1 assertions that uses any class or property fails the typing constraints. `pr1_fails_declared` shows example 1 still refutes PR1 when O2 is given the declaration of `:op`.

The headline statement, as written in `OwlRlPr1/Counterexample.lean`:

```lean
theorem pr1_fails_letter (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula)
    (hf : R prpFp.toFormula) :
    PR1HypStrict O1f O2f ∧
    FOEntails (R.add (FOex (RDF O1f))) (FOex (RDF O2f)) ∧
    FOEntails (R.add (FOsk (RDF O1f))) (FOex (RDF O2f)) ∧
    ¬ DEntails O1f O2f
```

`R` is any set of first-order sentences containing the three rules, so in particular the OWL 2 RL/RDF rules: adding rules can only add entailments (`FOEntails.mono`).

## How FO of a graph is read

PR1 never defines FO of a graph beyond writing triples with the predicate T. We formalise three readings of blank nodes in the premise: existential variables (`FOex`, the usual RDF reading and the weakest premise), Skolem constants (`FOsk`) and free variables (`FOfree`). The entailment is proved under all three.

Conclusions are always read existentially.

## Modelling choices

We have to make some choices about what we want to model. We have no IRI or imports in our ontologies, so the header is a blank node on both sides. The axiom closure is the ontology itself. We read the typing constraints as stated: every class and property used must be declared, and individuals need not be declared.

In each of the countermodels, NAMED is exactly the set of objects that interpret named individuals. So the result holds whether NAMED means that set or any larger set. Literals denote themselves, so "1" and "2" are distinct data values.

The rest of the encoding: ΔI and ΔD are separate Lean types, so they are disjoint; `Interp.reinterp` is the J of §2.4; the keys of Table 9 are stated with the universally quantified zi and wj moved into the antecedent as existentials; the rules are deep-embedded first-order sentences (`Rule.toFormula`, the universal closure of body → head) with Tarski satisfaction (`Formula.sat`); list cells of `T(SEQ ...)` are the fresh blank nodes `cell k j` (axiom index, position).

## The repaired statement

`repaired_sound` proves the soundness direction for any O1 in the fragment with no anonymous individual and no punning, any O2 of PR1 assertions, and any rule set built from prp-key for every key length, prp-fp and six equality rules. The proof builds a first-order model from a Direct model whose domain holds only NAMED objects.

```lean
theorem repaired_sound (O1 O2 : Ontology) (R : Theory) (hR : ∀ φ, R φ → SafeRule φ)
    (hpun : PunningFree O1) (hanon : AnonFree O1) (h2 : OnlyPR1Assertions O2)
    (hent : FOEntails (R.add (FOsk (RDF O1))) (FOex (RDF O2))) : DEntails O1 O2
```

The six equality rules are eq-ref, eq-sym, eq-trans, eq-rep-s, eq-rep-p and eq-rep-o. `repaired_sound_ex` is the same with the existential reading. `repaired_direct` and `repaired_direct_s` check the counterexample shapes with `_:x` replaced by a fresh named `:n`: the Direct entailment then holds, and `repaired_direct_via_general` gets the first one from `repaired_sound`.

## What is not proved

We have not modelled the full set of OWL 2 RL/RDF rules. The soundness result covers prp-key, prp-fp and six equality rules, so it is not the soundness result for the whole rule set, which is still open. We do not address the completeness direction of PR1.

Class expressions other than class names, imports, ontology IRIs, annotations on axioms and datatype maps are outside the fragment. Another possible repair, guarding prp-key so it only fires on owl:NamedIndividual nodes, was not formalised.

## Prior art

This is an independent reproduction, not a discovery. Robert Hoehndorf published the same defect as PROF-2 in bio-ontology-research-group/lean-semantic-web, commit 061a7181d1, on 10 December 2026. In April 2009 the OWL Working Group discussed that the hasKey rule fires on blank nodes. In 2011 Boris Motik said that keys do not take blank nodes into account.

- PROF-2: https://github.com/bio-ontology-research-group/lean-semantic-web/commit/061a7181d1 (witness O2 = `ClassAssertion( :D :a )`, with a declaration in the conclusion file).
- Michael Schneider, 6 April 2009: "the OWL 2 RL rules would become unsound w.r.t. OWL 2 Full, because they would fire "without restriction" (even on bNodes, for example)", if owl:hasKey were restricted to owl:NamedIndividual; Peter Patel-Schneider replied "This is fine by me." https://lists.w3.org/Archives/Public/public-owl-wg/2009Apr/0096.html and https://lists.w3.org/Archives/Public/public-owl-wg/2009Apr/0099.html
- "Scope of haskey?" thread, September 2011, where Boris Motik wrote "The ontology should be consistent because keys don't take into account blank nodes": https://lists.w3.org/Archives/Public/public-owl-comments/2011Sep/0001.html to 0003.html

## Files

| File | Contents |
|---|---|
| `OwlRlPr1/Syntax.lean` | IRIs, individuals, axioms, PR1's hypotheses, RL restrictions, typing constraints |
| `OwlRlPr1/Direct.lean` | Direct Semantics interpretations, satisfaction, models, entailment |
| `OwlRlPr1/RDF.lean` | The mapping RDF(O) |
| `OwlRlPr1/FO.lean` | First-order syntax and semantics, FO(G) in three readings, the rules |
| `OwlRlPr1/Counterexample.lean` | The three counterexamples and `pr1_false` |
| `OwlRlPr1/Repair.lean` | The named variants and `repaired_sound` |
| `OwlRlPr1/Pins.lean` | One axiom pin per theorem |
| `AxiomAudit.lean` | Walks every constant of the library |

## Build and gates

```
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

The build checks are simple: every theorem has a pin that records its exact axiom footprint. AxiomAudit walks through the library, checking every constant. We tested the gates: one sorry in a proof breaks two pins and an unpinned sorry, a new axiom, or native_decide fails the audit.

Every footprint is a subset of `[propext, Classical.choice, Quot.sound]`.
