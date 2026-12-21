import OwlRlPr1.Full.Statement

/-!
# Repair (e) and `PR1Repaired2`

Formalising the completeness direction found one more condition the
repaired statement needs (Finding 8, `Complete/Finding.lean`): a datatype map
`D` may interpret a datatype that O1 defines with `DatatypeDefinition`, and
then O1 can be inconsistent with respect to `D` without any rule noticing.
Direct Semantics §2.2 fixes ⋅ DT "the same as in D for each datatype DT ∈
NDT", Table 8 requires "(DT)DT = (DR)DT" for `DatatypeDefinition( DT DR )`,
and the rules dt-type2 and dt-not-type only range over "each datatype dt
supported in OWL 2 RL", which a defined datatype is not.

Repair (e), `Ontology.FreshDatatypes D`: every datatype O1 defines is
outside NDT, is not rdfs:Literal and is not in the OWL 2 datatype map. The
last two are what Structural Spec §11.2 intends ("Each datatype occurring in
Ax satisfies exactly one of the following conditions: it is rdfs:Literal, or
it is contained in the OWL 2 datatype map, or it is defined by a single
datatype definition axiom in Ax"); read to the letter, that sentence also
admits rdfs:Literal or a datatype of the map defined by two definitions, and
two definitions that agree on every literal but not on a data value without
a literal make O1 inconsistent unseen by the rules. For the OWL 2 datatype
map itself, NDT is the map, so repair (e) is §11.2 under its intended
reading. An O1 without `DatatypeDefinition` axioms meets it for every D.

`PR1Repaired` is kept; `PR1Repaired2` adds repair (e), and
`PR1RepairedData2` adds it to `PR1RepairedDataRules`.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

namespace Ontology

/-- Repair (e): the datatypes O defines are new names: not in NDT, not
rdfs:Literal, not in the OWL 2 datatype map. -/
def FreshDatatypes (O : Ontology) (D : DatatypeMap) : Prop :=
  ∀ DT ∈ O.definedDatatypes, D.ndt DT = false ∧ DT ≠ V.rdfsLiteral ∧ DT ∉ owl2DatatypeMapIRIs

instance (O : Ontology) (D : DatatypeMap) : Decidable (O.FreshDatatypes D) := by
  unfold FreshDatatypes; exact inferInstance

end Ontology

/-- The repaired hypotheses with repair (e). -/
structure PR1Repaired2Hyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  base : PR1RepairedHyp D O1 O2
  fresh1 : O1.FreshDatatypes D

/-- Theorem PR1 with repairs (a) to (e). -/
def PR1Repaired2 (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1Repaired2Hyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

/-- The hypotheses of `PR1RepairedDataRules` with repair (e). -/
structure PR1RepairedData2Hyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  base : PR1RepairedDataHyp D O1 O2
  fresh1 : O1.FreshDatatypes D

/-- `PR1RepairedDataRules` with repair (e): qualified data maximum
cardinalities stay in O1, R has cls-maxdqc1 and cls-maxdqc2. -/
def PR1RepairedData2 (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1RepairedData2Hyp D O1 O2 → PR1Conclusion D (RLTheoryData D) rd O1 O2

end Full
end OwlRlPr1
