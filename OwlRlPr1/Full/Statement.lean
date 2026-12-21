import OwlRlPr1.Full.Direct
import OwlRlPr1.Full.Rules

/-!
# Theorem PR1, as stated and as repaired

OWL 2 Profiles (Second Edition) §4.3,
https://www.w3.org/TR/owl2-profiles/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules:

> Theorem PR1. Let R be the OWL 2 RL/RDF rules as defined above.
> Furthermore, let O1 and O2 be OWL 2 RL ontologies satisfying the following
> properties: neither O1 nor O2 contains a IRI that is used for more than one
> type of entity (i.e., no IRIs is used both as, say, a class and an
> individual); O1 does not contain SubAnnotationPropertyOf,
> AnnotationPropertyDomain, and AnnotationPropertyRange axioms; and each axiom
> in O2 is an assertion of the form as specified below, for a, a1, ..., an
> named individuals: ClassAssertion( C a ) where C is a class,
> ObjectPropertyAssertion( OP a1 a2 ) where OP is an object property,
> DataPropertyAssertion( DP a v ) where DP is a data property, or
> SameIndividual( a1 ... an ). Furthermore, let RDF(O1) and RDF(O2) be
> translations of O1 and O2, respectively, into RDF graphs as specified in the
> OWL 2 Mapping to RDF Graphs [OWL 2 RDF Mapping]; and let FO(RDF(O1)) and
> FO(RDF(O2)) be the translation of these graphs into first-order theories in
> which triples are represented using the T predicate — that is, T(s, p, o)
> represents an RDF triple with the subject s, predicate p, and the object o.
> Then, O1 entails O2 under the OWL 2 Direct Semantics [OWL 2 Direct
> Semantics] if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2)) under the
> standard first-order semantics.

`PR1Original` is that statement. `PR1Repaired` adds the repairs that the
counterexamples and the formalisation force, each motivated where it is
defined; `PR1RepairedDataRules` and `PR1RepairedGuarded` are the alternative
repairs. No proofs here: step 1 of the programme fixes the statements.

Readings PR1 leaves open, and how they are fixed:

* The Direct Semantics is relative to a datatype map, PR1 names none, so
  every statement takes the map `D` as a parameter (Direct Semantics
  Theorem DS1 makes entailment between OWL 2 DL ontologies independent of
  the map once it contains their datatypes, which `OverMap` requires).
* FO(G) is not defined beyond "triples are represented using the T
  predicate". The blank nodes of the premise are read either as existential
  variables or as Skolem constants (`Reading`); the conclusion FO(RDF(O2)) is
  always read existentially, as Skolem constants of RDF(O2) would be
  unrelated to those of RDF(O1).
* The Direct Semantics interprets the axiom closure (§2.3.7); our ontologies
  carry import IRIs but not the imported documents, so both statements
  require no imports. This only narrows `PR1Original`.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- How the blank nodes of FO(RDF(O1)) are read. -/
inductive Reading where
  | existential
  | skolem
  deriving DecidableEq, Repr

/-- FO(G) under a reading. -/
def Reading.FO : Reading → Graph → Formula
  | .existential => FOex
  | .skolem => FOsk

/-- PR1's assertion forms, "for a, a1, ..., an named individuals":
`ClassAssertion( C a )` "where C is a class", `ObjectPropertyAssertion( OP a1
a2 )` "where OP is an object property", `DataPropertyAssertion( DP a v )`
"where DP is a data property", or `SameIndividual( a1 ... an )`. -/
def Axiom.isPR1Assertion : Axiom → Bool
  | .classAssertion (.cls _) (.named _) => true
  | .objectPropertyAssertion (.op _) (.named _) (.named _) => true
  | .dataPropertyAssertion _ (.named _) _ => true
  | .sameIndividual as => as.all fun | .named _ => true | .anon _ => false
  | _ => false

/-- "O1 does not contain SubAnnotationPropertyOf, AnnotationPropertyDomain,
and AnnotationPropertyRange axioms". -/
def Axiom.isAnnotationPropertyAxiom : Axiom → Bool
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

namespace Ontology
variable (O : Ontology)

def NoAnnotationPropertyAxioms : Prop := ∀ ax ∈ O.axs, ax.isAnnotationPropertyAxiom = false

instance : Decidable O.NoAnnotationPropertyAxioms := by
  unfold NoAnnotationPropertyAxioms; exact inferInstance

/-- "each axiom in O2 is an assertion of the form as specified below". The
forms are written without axiom annotations, and that is the reading here
(the one that makes PR1 weakest: an annotated O2 assertion adds reification
triples that no rule derives, Finding 3). -/
def OnlyPR1Assertions : Prop := ∀ a ∈ O.axioms, a.anns = [] ∧ a.ax.isPR1Assertion = true

instance : Decidable O.OnlyPR1Assertions := by unfold OnlyPR1Assertions; exact inferInstance

end Ontology

/-- The hypotheses of PR1, as stated. "O1 and O2 be OWL 2 RL ontologies":
OWL 2 RL membership including the OWL 2 DL conditions (typing, global
restrictions, literals in the lexical space of their datatype). -/
structure PR1Hyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  rl1 : O1.InRL
  rl2 : O2.InRL
  map1 : O1.OverMap D
  map2 : O2.OverMap D
  pun1 : O1.NoPunning
  pun2 : O2.NoPunning
  noAnn1 : O1.NoAnnotationPropertyAxioms
  asserts2 : O2.OnlyPR1Assertions
  imports1 : O1.NoImports
  imports2 : O2.NoImports

/-- The conclusion of PR1 for a rule set `R`: "O1 entails O2 under the OWL 2
Direct Semantics if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2)) under the
standard first-order semantics". -/
def PR1Conclusion (D : DatatypeMap) (R : Theory) (rd : Reading) (O1 O2 : Ontology) : Prop :=
  DEntails D O1 O2 ↔ FOEntails (R.add (rd.FO (RDF O1))) (FOex (RDF O2))

/-- Theorem PR1 exactly as the Recommendation states it, for the datatype map
`D`, the OWL 2 RL/RDF rules `RLTheory D` and the reading `rd` of FO(RDF(O1)). -/
def PR1Original (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1Hyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

/-! ## The repairs -/

namespace Ontology
variable (O : Ontology)

mutual
/-- `DataMaxCardinality( n DPE DR )` occurs in a class expression. -/
def _root_.OwlRlPr1.Full.ClassExpr.hasQDataMax : ClassExpr → Bool
  | .objectIntersectionOf CEs | .objectUnionOf CEs => ClassExpr.hasQDataMaxL CEs
  | .objectComplementOf CE | .objectSomeValuesFrom _ CE | .objectAllValuesFrom _ CE
  | .objectMinCardinalityQ _ _ CE | .objectMaxCardinalityQ _ _ CE
  | .objectExactCardinalityQ _ _ CE => CE.hasQDataMax
  | .dataMaxCardinalityQ .. => true
  | _ => false
def _root_.OwlRlPr1.Full.ClassExpr.hasQDataMaxL : List ClassExpr → Bool
  | [] => false
  | CE :: CEs => CE.hasQDataMax || ClassExpr.hasQDataMaxL CEs
end

def _root_.OwlRlPr1.Full.Axiom.hasQDataMax : Axiom → Bool
  | .subClassOf CE1 CE2 => CE1.hasQDataMax || CE2.hasQDataMax
  | .equivalentClasses CEs | .disjointClasses CEs | .disjointUnion _ CEs =>
      ClassExpr.hasQDataMaxL CEs
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE
  | .hasKey CE _ _ | .classAssertion CE _ => CE.hasQDataMax
  | _ => false

/-- Repair (b), first variant: no qualified data maximum cardinality. -/
def NoQualifiedDataMax : Prop := ∀ ax ∈ O.axs, ax.hasQDataMax = false

instance : Decidable O.NoQualifiedDataMax := by unfold NoQualifiedDataMax; exact inferInstance

/-- An axiom of O2 under repair (c): a PR1 assertion, or the declaration of a
class, object property or data property that an assertion of O2 uses. -/
def repairedO2Axiom (ax : Axiom) : Bool :=
  ax.isPR1Assertion ||
  match ax with
  | .declaration e =>
      (match e with
        | .cls _ | .objectProperty _ | .dataProperty _ => true
        | _ => false) &&
      O.axs.any fun b => b.isPR1Assertion && b.uses.contains e.use
  | _ => false

/-- Repairs (c) and (d) for O2: every axiom is unannotated and a PR1
assertion or a needed declaration, and the ontology has no IRI and no
ontology annotations. -/
def RepairedO2 : Prop :=
  (∀ a ∈ O.axioms, a.anns = [] ∧ O.repairedO2Axiom a.ax = true) ∧
  O.header = none ∧ O.annotations = []

instance : Decidable O.RepairedO2 := by unfold RepairedO2; exact inferInstance

/-- Every named individual used in O is declared in O, for the guarded
variant of repair (a). -/
def DeclaresIndividuals : Prop :=
  ∀ u ∈ O.axiomUses, u.2 = .individual → (u.1, Kind.individual) ∈ O.decls

instance : Decidable O.DeclaresIndividuals := by unfold DeclaresIndividuals; exact inferInstance

end Ontology

/-- The hypotheses of the repaired theorem.

* `rl1 ... imports2`: as in PR1, with O2 now an OWL 2 RL ontology in the full
  sense, typing included, which repair (c) makes satisfiable.
* Repair (a), `anon1`: O1 has no anonymous individual. Direct Semantics
  Table 9 makes a key apply only to x, y and zi in NAMED, and "NAMED is a
  subset of ΔI such that (a)I ∈ NAMED for each named individual a ∈ VI"
  (§2.2), so an anonymous individual need not be in NAMED; prp-key matches
  every term. Counterexamples: `Port.pr1_original_false` (PROF-2, with the
  witness O2 = SameIndividual( :c :d )) and Finding 1.
* Repair (b), `noQDMax1`: O1 has no `DataMaxCardinality( n DPE DR )`. RL
  admits it ("superDataMaxCardinality := 'DataMaxCardinality' '(' zeroOrOne
  DataPropertyExpression [ DataRange ] ')'", Profiles §4.2.3), Table 1 maps
  it to `owl:maxQualifiedCardinality` with `owl:onDataRange T(DR)`, and
  `owl:onDataRange` occurs in no rule of Tables 4-9 (cls-maxqc1 to cls-maxqc4
  all need `owl:onClass`): PROF-1. `PR1RepairedDataRules` is the other
  variant.
* Repair (c), `o2`: O2 may declare the classes and properties its
  assertions use. Structural Spec §5.8.1 requires "If an object property with
  an IRI I occurs in some axiom in Ax, then I is declared in Ax as an object
  property" (likewise for classes and data properties), and PR1 allows only
  assertions in O2, so an O2 with a class or property assertion is never an
  OWL 2 RL ontology (`Port.only_assertions_untyped`). Only declarations that
  an assertion needs are allowed: a declaration triple of an entity O1 does
  not mention cannot be derived, while the declaration alone is entailed by
  every ontology (declarations "are not mentioned explicitly" in the Direct
  Semantics, §1), and `NamedIndividual` declarations are not allowed for the
  same reason (individuals need no declaration in O1, §5.8.1: "An IRI I can
  be used as an individual in O even if I is not declared as an individual
  in O").
* Repair (d), also in `o2`: O2 has no ontology IRI, no ontology annotations
  and no axiom annotations (Findings 2 and 3). -/
structure PR1RepairedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  rl1 : O1.InRL
  rl2 : O2.InRL
  map1 : O1.OverMap D
  map2 : O2.OverMap D
  pun1 : O1.NoPunning
  pun2 : O2.NoPunning
  noAnn1 : O1.NoAnnotationPropertyAxioms
  imports1 : O1.NoImports
  imports2 : O2.NoImports
  anon1 : O1.AnonFree
  noQDMax1 : O1.NoQualifiedDataMax
  o2 : O2.RepairedO2

/-- Theorem PR1, repaired: for every datatype map and both readings of the
premise, under the repaired hypotheses, O1 entails O2 under the Direct
Semantics if and only if FO(RDF(O1)) ∪ R entails FO(RDF(O2)). -/
def PR1Repaired (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1RepairedHyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

/-! ## Repair (b), second variant: two more rules -/

namespace Rules

/-- The missing rule for `DataMaxCardinality( 0 DPE DR )`, modelled on
cls-maxqc1 with `owl:onDataRange` for `owl:onClass`. Name and body are the
repair of PROF-1 in Hoehndorf's lean-semantic-web: named in
`audit/semweb/owl-profiles.md` at commit 061a7181d1 and given in full in
`audit/semweb/repairs/owl-profiles.md` at commit de3dfa264b (both 10 Dec 2026;
now `defects/logic/repairs/owl-profiles.md`). -/
def clsMaxdqc1 : Rule :=
  ⟨[tr (v "x") (owl "maxQualifiedCardinality") (nn 0), tr (v "x") onProperty (v "p"),
    tr (v "x") (owl "onDataRange") (v "d"), tr (v "u") rdfType (v "x"),
    tr (v "u") (v "p") (v "y"), tr (v "y") rdfType (v "d")], .bot⟩

/-- The missing rule for `DataMaxCardinality( 1 DPE DR )`, modelled on
cls-maxqc3. Name and body are the repair of PROF-1 in Hoehndorf's
lean-semantic-web: specified in `audit/semweb/owl-profiles.md` at commit
061a7181d1 and given in full in `audit/semweb/repairs/owl-profiles.md` at
commit de3dfa264b (both 10 Dec 2026; now `defects/logic/repairs/owl-profiles.md`). -/
def clsMaxdqc2 : Rule :=
  ⟨[tr (v "x") (owl "maxQualifiedCardinality") (nn 1), tr (v "x") onProperty (v "p"),
    tr (v "x") (owl "onDataRange") (v "d"), tr (v "u") rdfType (v "x"),
    tr (v "u") (v "p") (vi "y" 1), tr (vi "y" 1) rdfType (v "d"),
    tr (v "u") (v "p") (vi "y" 2), tr (vi "y" 2) rdfType (v "d")],
   .atoms [tr (vi "y" 1) sameAs (vi "y" 2)]⟩

end Rules

/-- R with the two data rules. -/
def RLTheoryData (D : DatatypeMap) : Theory :=
  fun φ => RLTheory D φ ∨ φ = Rules.clsMaxdqc1.toFormula ∨ φ = Rules.clsMaxdqc2.toFormula

/-- The repaired hypotheses without repair (b1). -/
structure PR1RepairedDataHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  rl1 : O1.InRL
  rl2 : O2.InRL
  map1 : O1.OverMap D
  map2 : O2.OverMap D
  pun1 : O1.NoPunning
  pun2 : O2.NoPunning
  noAnn1 : O1.NoAnnotationPropertyAxioms
  imports1 : O1.NoImports
  imports2 : O2.NoImports
  anon1 : O1.AnonFree
  o2 : O2.RepairedO2

/-- Repair (b), second variant: qualified data maximum cardinality stays in
O1 and the rule set gets cls-maxdqc1 and cls-maxdqc2. -/
def PR1RepairedDataRules (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1RepairedDataHyp D O1 O2 → PR1Conclusion D (RLTheoryData D) rd O1 O2

/-! ## Repair (a), second variant: prp-key guarded to named individuals -/

namespace Rules

/-- The guard atoms for key position `k`: `T(?z_k, rdf:type,
owl:NamedIndividual)` if the position holds an object property, and
`T(?p_k, rdf:type, owl:DatatypeProperty)` if it holds a data property
(`true` and `false` in `mask`). -/
def keyGuards (mask : List Bool) : List Atom :=
  (List.range mask.length).map fun k =>
    if mask.getD k true then tr (vi "z" (k + 1)) rdfType (owl "NamedIndividual")
    else tr (vi "p" (k + 1)) rdfType (owl "DatatypeProperty")

/-- prp-key guarded to named individuals: `?x`, `?y` and every object-key
value `?z_k` must be typed `owl:NamedIndividual`, so that each of them is a
named individual (in NAMED) when the guard atoms come from declarations. One
instance per key length and per choice of object or data property at each
position. -/
def prpKeyNamed (mask : List Bool) : Rule :=
  ⟨(prpKey mask.length).body ++
     [tr (v "x") rdfType (owl "NamedIndividual"), tr (v "y") rdfType (owl "NamedIndividual")] ++
     keyGuards mask,
   (prpKey mask.length).head⟩

/-- The guard of Schneider's 2009 remark and of the 2026 "merges named
individuals only" engines: `?x` and `?y` only. Finding 1 shows it does not
repair PR1. -/
def prpKeyXY (n : Nat) : Rule :=
  ⟨(prpKey n).body ++
     [tr (v "x") rdfType (owl "NamedIndividual"), tr (v "y") rdfType (owl "NamedIndividual")],
   (prpKey n).head⟩

end Rules

/-- R with prp-key replaced by `prpKeyNamed`. -/
def RLTheoryGuarded (D : DatatypeMap) : Theory :=
  fun φ => (∃ (nm : RuleName) (r : Rule), nm ≠ .prpKey ∧ nm.Inst D r ∧ φ = r.toFormula) ∨
    ∃ mask : List Bool, mask ≠ [] ∧ φ = (Rules.prpKeyNamed mask).toFormula

/-- R with prp-key replaced by `prpKeyXY`. -/
def RLTheoryGuardedXY (D : DatatypeMap) : Theory :=
  fun φ => (∃ (nm : RuleName) (r : Rule), nm ≠ .prpKey ∧ nm.Inst D r ∧ φ = r.toFormula) ∨
    ∃ n, 1 ≤ n ∧ φ = (Rules.prpKeyXY n).toFormula

/-- The repaired hypotheses with anonymous individuals allowed and every named
individual of O1 declared. -/
structure PR1RepairedGuardedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  rl1 : O1.InRL
  rl2 : O2.InRL
  map1 : O1.OverMap D
  map2 : O2.OverMap D
  pun1 : O1.NoPunning
  pun2 : O2.NoPunning
  noAnn1 : O1.NoAnnotationPropertyAxioms
  imports1 : O1.NoImports
  imports2 : O2.NoImports
  decl1 : O1.DeclaresIndividuals
  noQDMax1 : O1.NoQualifiedDataMax
  o2 : O2.RepairedO2

/-- Repair (a), second variant: anonymous individuals stay in O1, prp-key is
guarded on `?x`, `?y` and the object-key values, and O1 declares its named
individuals (otherwise the guard would block keys on undeclared named
individuals and the "if" direction would fail). -/
def PR1RepairedGuarded (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1RepairedGuardedHyp D O1 O2 → PR1Conclusion D (RLTheoryGuarded D) rd O1 O2

/-- The same with the weaker guard on `?x` and `?y` only; Finding 1 refutes
it. -/
def PR1RepairedGuardedXY (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1RepairedGuardedHyp D O1 O2 →
    PR1Conclusion D (RLTheoryGuardedXY D) rd O1 O2

end Full
end OwlRlPr1
