import OwlRlPr1.Fragment.Syntax

/-!
# The OWL 2 Direct Semantics, for the fragment

https://www.w3.org/TR/owl2-direct-semantics/

* §2.2: an interpretation has an object domain ΔI, a data domain ΔD disjoint
  from it, the class, object property, data property, individual and literal
  interpretation functions, and "NAMED is a subset of ΔI such that (a)I ∈ NAMED
  for each named individual a ∈ VI". Named and anonymous individuals are
  interpreted by the same function ⋅I.
* §2.3.2: `FunctionalObjectProperty( OPE )` is "∀ x , y1 , y2 : ( x , y1 ) ∈
  (OPE)OP and ( x , y2 ) ∈ (OPE)OP imply y1 = y2".
* §2.3.5, Table 9: keys hold only between elements of NAMED.
* §2.3.6, Table 10: the assertions.
* "OWL 2 declarations ... are not mentioned explicitly in this document", and
  annotations "have no semantic meaning in OWL 2 and are ignored": both are
  satisfied by every interpretation.
* §2.4: I is a model of O if an interpretation J that "coincides with ⋅I on
  all named individuals" satisfies O; anonymous individuals are re-interpreted
  existentially.
* §2.5: "O entails O1 ... if every model of O ... is also a model of O1".

ΔI and ΔD are separate Lean types, so they are disjoint by construction; both
are nonempty because `ind` and `lit` are total on inhabited types. The fixed
interpretations of `owl:Thing` and the other built-in entities are not needed:
no built-in entity is in the fragment.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1

/-- A Direct Semantics interpretation over the fragment's vocabulary. -/
structure Interp where
  /-- ΔI, the object domain. -/
  Obj : Type
  /-- ΔD, the data domain. -/
  Dat : Type
  /-- ⋅C -/
  cls : IRI → Obj → Prop
  /-- ⋅OP -/
  op : IRI → Obj → Obj → Prop
  /-- ⋅DP -/
  dp : IRI → Obj → Dat → Prop
  /-- ⋅I, on named and anonymous individuals alike. -/
  ind : Individual → Obj
  /-- ⋅LT -/
  lit : Lit → Dat
  /-- NAMED -/
  named : Obj → Prop
  /-- "(a)I ∈ NAMED for each named individual a ∈ VI" -/
  named_ok : ∀ i, named (ind (.named i))

/-- Satisfaction of one axiom.

`HasKey( CE ( OPE1 ... OPEm ) ( DPE1 ... DPEn ) )` is Table 9:

    ∀ x , y , z1 , ... , zm , w1 , ... , wn :
      if x ∈ (CE)C and x ∈ NAMED and
         y ∈ (CE)C and y ∈ NAMED and
         ( x , zi ) ∈ (OPEi)OP and ( y , zi ) ∈ (OPEi)OP and zi ∈ NAMED for each 1 ≤ i ≤ m and
         ( x , wj ) ∈ (DPEj)DP and ( y , wj ) ∈ (DPEj)DP for each 1 ≤ j ≤ n
      then x = y

with the universally quantified zi and wj moved into the antecedent as
existentials (`∀ z, (A z → B)` is `(∃ z, A z) → B`). -/
def Interp.sat (I : Interp) : Axiom → Prop
  | .declClass _ | .declObjectProperty _ | .declDataProperty _
  | .declAnnotationProperty _ | .declNamedIndividual _ => True
  | .hasKey c ops dps =>
      ∀ x y, I.cls c x → I.named x → I.cls c y → I.named y →
        (∀ p ∈ ops, ∃ z, I.op p x z ∧ I.op p y z ∧ I.named z) →
        (∀ p ∈ dps, ∃ w, I.dp p x w ∧ I.dp p y w) →
        x = y
  | .functionalObjectProperty p => ∀ x y₁ y₂, I.op p x y₁ → I.op p x y₂ → y₁ = y₂
  | .classAssertion c a => I.cls c (I.ind a)
  | .objectPropertyAssertion p a b => I.op p (I.ind a) (I.ind b)
  | .dataPropertyAssertion p a v => I.dp p (I.ind a) (I.lit v)
  | .sameIndividual xs => ∀ a ∈ xs, ∀ b ∈ xs, I.ind a = I.ind b
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => True

/-- `J` of §2.4: the same interpretation with anonymous individuals sent by
`f`. It "coincides with ⋅I on all named individuals" by definition, and every
such `J` is `I.reinterp f` for `f x := J(_:x)`. -/
def Interp.reinterp (I : Interp) (f : NodeID → I.Obj) : Interp where
  Obj := I.Obj
  Dat := I.Dat
  cls := I.cls
  op := I.op
  dp := I.dp
  ind := fun
    | .named i => I.ind (.named i)
    | .anon x => f x
  lit := I.lit
  named := I.named
  named_ok := I.named_ok

/-- §2.4: I is a model of O. -/
def IsModel (I : Interp) (O : Ontology) : Prop :=
  ∃ f : NodeID → I.Obj, ∀ ax ∈ O, (I.reinterp f).sat ax

/-- §2.5: O1 entails O2 under the Direct Semantics. -/
def DEntails (O1 O2 : Ontology) : Prop :=
  ∀ I : Interp, IsModel I O1 → IsModel I O2

/-- O has a model. -/
def Consistent (O : Ontology) : Prop :=
  ∃ I : Interp, IsModel I O

end OwlRlPr1
