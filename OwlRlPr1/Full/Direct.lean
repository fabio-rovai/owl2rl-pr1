import OwlRlPr1.Full.RL

/-!
# The OWL 2 Direct Semantics, in full

OWL 2 Web Ontology Language Direct Semantics (Second Edition), W3C
Recommendation 11 December 2012, https://www.w3.org/TR/owl2-direct-semantics/.

* §2.2: an interpretation for a datatype map D is "a 10-tuple" ( ΔI , ΔD ,
  ⋅ C , ⋅ OP , ⋅ DP , ⋅ I , ⋅ DT , ⋅ LT , ⋅ FA , NAMED ) (`Interp`);
* §2.2.1-§2.2.3: the extensions of ⋅ OP, ⋅ DT and ⋅ C to expressions, Tables
  1, 3 and 4 (`OPE.ext`, `DataRange.ext`, `ClassExpr.ext`);
* §2.3: satisfaction of axioms, Tables 5-10 (`Interp.sat`);
* §2.4: models, with anonymous individuals re-interpreted (`IsModel`);
* §2.5: entailment and consistency (`DEntails`, `Consistent`).

`Full/Pinned/DirectSemantics.lean` restates every row of Tables 1 and 3-10
as a structure field whose docstring is the content-pinned cell, and proves
that these definitions meet every row.

"OWL 2 allows ontologies, anonymous individuals, and axioms to be annotated
... All these types of annotations, however, have no semantic meaning in OWL
2 and are ignored in this document. OWL 2 declarations ... are not mentioned
explicitly in this document" (§1): declarations and annotation axioms are
satisfied by every interpretation.

ΔI and ΔD are separate Lean types, so "ΔD is a nonempty set disjoint with
ΔI" holds by construction. ΔD is `D.Val ⊕ Extra`: the data values of D (so
"(DT)DT ⊆ ΔD for each datatype DT ∈ VDT" for DT ∈ NDT, the value spaces being
subsets of `D.Val`) and any further elements an interpretation chooses.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- `#{ y | P y } ≥ n`: n distinct elements satisfy `P`. -/
def AtLeast {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ l : List α, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, P y

/-- `#{ y | P y } ≤ n`: no list of distinct elements satisfying `P` is longer
than n. -/
def AtMost {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∀ l : List α, l.Nodup → (∀ y ∈ l, P y) → l.length ≤ n

/-- `#{ y | P y } = n`. -/
def Exactly {α : Type} (n : Nat) (P : α → Prop) : Prop := AtLeast n P ∧ AtMost n P

/-- An interpretation I = ( ΔI , ΔD , ⋅ C , ⋅ OP , ⋅ DP , ⋅ I , ⋅ DT , ⋅ LT ,
⋅ FA , NAMED ) for D (Direct Semantics §2.2). The vocabulary V is every IRI:
an interpretation interprets every class, property and individual name. -/
structure Interp (D : DatatypeMap) where
  /-- ΔI: "a nonempty set called the object domain". -/
  Obj : Type
  /-- ΔD is `D.Val ⊕ Extra`. -/
  Extra : Type
  obj_ne : Nonempty Obj
  /-- "ΔD is a nonempty set". -/
  dat_ne : Nonempty (D.Val ⊕ Extra)
  /-- ⋅ C on classes. -/
  cls : IRI → Obj → Prop
  /-- ⋅ OP on object properties. -/
  op : IRI → Obj → Obj → Prop
  /-- ⋅ DP on data properties. -/
  dp : IRI → Obj → D.Val ⊕ Extra → Prop
  /-- ⋅ I, on named and anonymous individuals: "assigns to each individual a ∈
  VI an element (a)I ∈ ΔI". -/
  ind : Individual → Obj
  /-- ⋅ DT on datatypes outside NDT ∪ { rdfs:Literal }; on NDT and on
  rdfs:Literal it is fixed (`Interp.dt`). -/
  dtx : IRI → D.Val ⊕ Extra → Prop
  /-- NAMED. -/
  named : Obj → Prop
  /-- "NAMED is a subset of ΔI such that (a)I ∈ NAMED for each named
  individual a ∈ VI." -/
  named_ok : ∀ a, named (ind (.named a))
  /-- "(owl:Thing)C = ΔI". -/
  cls_thing : ∀ x, cls V.owlThing x
  /-- "(owl:Nothing)C = ∅". -/
  cls_nothing : ∀ x, ¬ cls V.owlNothing x
  /-- "(owl:topObjectProperty)OP = ΔI × ΔI". -/
  op_top : ∀ x y, op V.owlTopObjectProperty x y
  /-- "(owl:bottomObjectProperty)OP = ∅". -/
  op_bot : ∀ x y, ¬ op V.owlBottomObjectProperty x y
  /-- "(owl:topDataProperty)DP = ΔI × ΔD". -/
  dp_top : ∀ x y, dp V.owlTopDataProperty x y
  /-- "(owl:bottomDataProperty)DP = ∅". -/
  dp_bot : ∀ x y, ¬ dp V.owlBottomDataProperty x y
  /-- The value of a literal outside VLT. ⋅ LT is defined on VLT only; the
  ontologies of every statement here have their literals in VLT
  (`Ontology.OverMap`), so this value is never read. -/
  litDefault : Literal → D.Val ⊕ Extra

namespace Interp
variable {D : DatatypeMap} (I : Interp D)

/-- ΔD. -/
abbrev Dat := D.Val ⊕ I.Extra

/-- ⋅ DT (§2.2): "assigns to each datatype DT ∈ VDT a subset (DT)DT ⊆ ΔD such
that ⋅ DT is the same as in D for each datatype DT ∈ NDT, and
(rdfs:Literal)DT = ΔD." -/
def dt (DT : IRI) (d : I.Dat) : Prop :=
  if DT = V.rdfsLiteral then True
  else if D.ndt DT = true then ∃ v, d = .inl v ∧ D.vs DT v
  else I.dtx DT d

/-- ⋅ LT (§2.2): "(lt)LT = ( LV , DT )LS for each lt ∈ VLT, where LV is the
lexical form of lt and DT is the datatype of lt." -/
def lit (lt : Literal) : I.Dat :=
  match D.value lt with
  | some v => .inl v
  | none => I.litDefault lt

/-- ⋅ FA (§2.2): "( F , lt )FA = ( F , (lt)LT )FS for each ( F , lt ) ∈ VFA",
for the datatype `DT` being restricted. -/
def fa (DT F : IRI) (lt : Literal) (d : I.Dat) : Prop :=
  ∃ v w, D.value lt = some v ∧ D.nfs DT F v = true ∧ d = .inl w ∧ D.fs DT F v w

/-- Table 1, ⋅ OP on object property expressions:
`ObjectInverseOf( OP )` is `{ ( x , y ) | ( y , x ) ∈ (OP)OP }`. -/
def ope : OPE → I.Obj → I.Obj → Prop
  | .op P => I.op P
  | .inv P => fun x y => I.op P y x

/-- `( x , y_k ) ∈ (DPE_k)DP for each 1 ≤ k ≤ n`, for `Ps = [DPE_1, ..., DPE_n]`
and `ys = [y_1, ..., y_n]`. -/
def dpRel (I : Interp D) (x : I.Obj) : List IRI → List I.Dat → Prop
  | [], [] => True
  | P :: Ps, y :: ys => I.dp P x y ∧ dpRel I x Ps ys
  | _, _ => False

end Interp

mutual
/-- ⋅ DT on data ranges, Table 3. Data ranges are relations over ΔD, given
as predicates on tuples: §2.2.2, "An n-ary data range DR is interpreted as
an n-ary relation (DR)DT over ΔD"; datatypes are unary ("All datatypes in
OWL 2 are unary"), so `(DT)DT` holds of the 1-tuples `[y]` with `y ∈
(DT)DT`. -/
def DataRange.ext {D : DatatypeMap} (I : Interp D) : DataRange → List I.Dat → Prop
  | .datatype DT => fun ys => ∃ y, ys = [y] ∧ I.dt DT y
  | .intersectionOf DRs => DataRange.extAll I DRs
  | .unionOf DRs => DataRange.extAny I DRs
  | .complementOf DR => fun ys => ys.length = DR.arity ∧ ¬ DR.ext I ys
  | .oneOf lts => fun ys => ∃ lt ∈ lts, ys = [I.lit lt]
  | .datatypeRestriction DT fs => fun ys =>
      ∃ y, ys = [y] ∧ I.dt DT y ∧ ∀ f ∈ fs, I.fa DT f.1 f.2 y
def DataRange.extAll {D : DatatypeMap} (I : Interp D) : List DataRange → List I.Dat → Prop
  | [] => fun _ => True
  | DR :: DRs => fun ys => DR.ext I ys ∧ DataRange.extAll I DRs ys
def DataRange.extAny {D : DatatypeMap} (I : Interp D) : List DataRange → List I.Dat → Prop
  | [] => fun _ => False
  | DR :: DRs => fun ys => DR.ext I ys ∨ DataRange.extAny I DRs ys
end

mutual
/-- ⋅ C on class expressions, Table 4. -/
def ClassExpr.ext {D : DatatypeMap} (I : Interp D) : ClassExpr → I.Obj → Prop
  | .cls C => I.cls C
  | .objectIntersectionOf CEs => ClassExpr.extAll I CEs
  | .objectUnionOf CEs => ClassExpr.extAny I CEs
  | .objectComplementOf CE => fun x => ¬ CE.ext I x
  | .objectOneOf as => fun x => ∃ a ∈ as, x = I.ind a
  | .objectSomeValuesFrom P CE => fun x => ∃ y, I.ope P x y ∧ CE.ext I y
  | .objectAllValuesFrom P CE => fun x => ∀ y, I.ope P x y → CE.ext I y
  | .objectHasValue P a => fun x => I.ope P x (I.ind a)
  | .objectHasSelf P => fun x => I.ope P x x
  | .objectMinCardinality n P => fun x => AtLeast n fun y => I.ope P x y
  | .objectMaxCardinality n P => fun x => AtMost n fun y => I.ope P x y
  | .objectExactCardinality n P => fun x => Exactly n fun y => I.ope P x y
  | .objectMinCardinalityQ n P CE => fun x => AtLeast n fun y => I.ope P x y ∧ CE.ext I y
  | .objectMaxCardinalityQ n P CE => fun x => AtMost n fun y => I.ope P x y ∧ CE.ext I y
  | .objectExactCardinalityQ n P CE => fun x => Exactly n fun y => I.ope P x y ∧ CE.ext I y
  | .dataSomeValuesFrom Ps DR => fun x => ∃ ys, I.dpRel x Ps ys ∧ DR.ext I ys
  | .dataAllValuesFrom Ps DR => fun x => ∀ ys, I.dpRel x Ps ys → DR.ext I ys
  | .dataHasValue P lt => fun x => I.dp P x (I.lit lt)
  | .dataMinCardinality n P => fun x => AtLeast n fun y => I.dp P x y
  | .dataMaxCardinality n P => fun x => AtMost n fun y => I.dp P x y
  | .dataExactCardinality n P => fun x => Exactly n fun y => I.dp P x y
  | .dataMinCardinalityQ n P DR => fun x => AtLeast n fun y => I.dp P x y ∧ DR.ext I [y]
  | .dataMaxCardinalityQ n P DR => fun x => AtMost n fun y => I.dp P x y ∧ DR.ext I [y]
  | .dataExactCardinalityQ n P DR => fun x => Exactly n fun y => I.dp P x y ∧ DR.ext I [y]
def ClassExpr.extAll {D : DatatypeMap} (I : Interp D) : List ClassExpr → I.Obj → Prop
  | [] => fun _ => True
  | CE :: CEs => fun x => CE.ext I x ∧ ClassExpr.extAll I CEs x
def ClassExpr.extAny {D : DatatypeMap} (I : Interp D) : List ClassExpr → I.Obj → Prop
  | [] => fun _ => False
  | CE :: CEs => fun x => CE.ext I x ∨ ClassExpr.extAny I CEs x
end

theorem DataRange.extAll_iff {D : DatatypeMap} (I : Interp D) :
    ∀ (DRs : List DataRange) ys, DataRange.extAll I DRs ys ↔ ∀ DR ∈ DRs, DR.ext I ys
  | [], _ => by simp [DataRange.extAll]
  | _ :: DRs, ys => by simp [DataRange.extAll, DataRange.extAll_iff I DRs ys]

theorem DataRange.extAny_iff {D : DatatypeMap} (I : Interp D) :
    ∀ (DRs : List DataRange) ys, DataRange.extAny I DRs ys ↔ ∃ DR ∈ DRs, DR.ext I ys
  | [], _ => by simp [DataRange.extAny]
  | _ :: DRs, ys => by simp [DataRange.extAny, DataRange.extAny_iff I DRs ys]

theorem ClassExpr.extAll_iff {D : DatatypeMap} (I : Interp D) :
    ∀ (CEs : List ClassExpr) x, ClassExpr.extAll I CEs x ↔ ∀ CE ∈ CEs, CE.ext I x
  | [], _ => by simp [ClassExpr.extAll]
  | _ :: CEs, x => by simp [ClassExpr.extAll, ClassExpr.extAll_iff I CEs x]

theorem ClassExpr.extAny_iff {D : DatatypeMap} (I : Interp D) :
    ∀ (CEs : List ClassExpr) x, ClassExpr.extAny I CEs x ↔ ∃ CE ∈ CEs, CE.ext I x
  | [], _ => by simp [ClassExpr.extAny]
  | _ :: CEs, x => by simp [ClassExpr.extAny, ClassExpr.extAny_iff I CEs x]

namespace Interp
variable {D : DatatypeMap} (I : Interp D)

/-- `( y_0 , y_n )` is connected by the chain `OPE_1 ... OPE_n`:
`( y_0 , y_1 ) ∈ (OPE_1)OP and ... and ( y_{n-1} , y_n ) ∈ (OPE_n)OP`. -/
def chain (I : Interp D) : List OPE → I.Obj → I.Obj → Prop
  | [] => fun x y => x = y
  | P :: Ps => fun x z => ∃ y, I.ope P x y ∧ chain I Ps y z

/-- "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n": `R` holds of every pair of
positions of `l`. -/
def AllPairs {α : Type} (l : List α) (R : α → α → Prop) : Prop :=
  ∀ (j k : Nat) a b, l[j]? = some a → l[k]? = some b → R a b

/-- "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k". -/
def DistinctPairs {α : Type} (l : List α) (R : α → α → Prop) : Prop :=
  ∀ (j k : Nat) a b, j ≠ k → l[j]? = some a → l[k]? = some b → R a b

/-- Satisfaction of an axiom in I, Tables 5-10 of §2.3. Declarations and the
four annotation axioms are satisfied by every interpretation (§1). -/
def sat : Axiom → Prop
  | .declaration _ => True
  -- Table 5
  | .subClassOf CE1 CE2 => ∀ x, CE1.ext I x → CE2.ext I x
  | .equivalentClasses CEs => AllPairs CEs fun CE CE' => ∀ x, CE.ext I x ↔ CE'.ext I x
  | .disjointClasses CEs => DistinctPairs CEs fun CE CE' => ∀ x, ¬ (CE.ext I x ∧ CE'.ext I x)
  | .disjointUnion C CEs =>
      (∀ x, I.cls C x ↔ ClassExpr.extAny I CEs x) ∧
      DistinctPairs CEs fun CE CE' => ∀ x, ¬ (CE.ext I x ∧ CE'.ext I x)
  -- Table 6
  | .subObjectPropertyOf P1 P2 => ∀ x y, I.ope P1 x y → I.ope P2 x y
  | .subObjectPropertyChainOf ch P => ∀ x y, I.chain ch x y → I.ope P x y
  | .equivalentObjectProperties Ps => AllPairs Ps fun P Q => ∀ x y, I.ope P x y ↔ I.ope Q x y
  | .disjointObjectProperties Ps =>
      DistinctPairs Ps fun P Q => ∀ x y, ¬ (I.ope P x y ∧ I.ope Q x y)
  | .objectPropertyDomain P CE => ∀ x y, I.ope P x y → CE.ext I x
  | .objectPropertyRange P CE => ∀ x y, I.ope P x y → CE.ext I y
  | .inverseObjectProperties P1 P2 => ∀ x y, I.ope P1 x y ↔ I.ope P2 y x
  | .functionalObjectProperty P => ∀ x y₁ y₂, I.ope P x y₁ → I.ope P x y₂ → y₁ = y₂
  | .inverseFunctionalObjectProperty P => ∀ x₁ x₂ y, I.ope P x₁ y → I.ope P x₂ y → x₁ = x₂
  | .reflexiveObjectProperty P => ∀ x, I.ope P x x
  | .irreflexiveObjectProperty P => ∀ x, ¬ I.ope P x x
  | .symmetricObjectProperty P => ∀ x y, I.ope P x y → I.ope P y x
  | .asymmetricObjectProperty P => ∀ x y, I.ope P x y → ¬ I.ope P y x
  | .transitiveObjectProperty P => ∀ x y z, I.ope P x y → I.ope P y z → I.ope P x z
  -- Table 7
  | .subDataPropertyOf P1 P2 => ∀ x y, I.dp P1 x y → I.dp P2 x y
  | .equivalentDataProperties Ps => AllPairs Ps fun P Q => ∀ x y, I.dp P x y ↔ I.dp Q x y
  | .disjointDataProperties Ps => DistinctPairs Ps fun P Q => ∀ x y, ¬ (I.dp P x y ∧ I.dp Q x y)
  | .dataPropertyDomain P CE => ∀ x y, I.dp P x y → CE.ext I x
  | .dataPropertyRange P DR => ∀ x y, I.dp P x y → DR.ext I [y]
  | .functionalDataProperty P => ∀ x y₁ y₂, I.dp P x y₁ → I.dp P x y₂ → y₁ = y₂
  -- Table 8
  | .datatypeDefinition DT DR => ∀ ys, (DataRange.datatype DT).ext I ys ↔ DR.ext I ys
  -- Table 9
  | .hasKey CE ops dps =>
      ∀ x y, CE.ext I x → I.named x → CE.ext I y → I.named y →
        (∀ P ∈ ops, ∃ z, I.ope P x z ∧ I.ope P y z ∧ I.named z) →
        (∀ P ∈ dps, ∃ w, I.dp P x w ∧ I.dp P y w) →
        x = y
  -- Table 10
  | .sameIndividual as => AllPairs as fun a b => I.ind a = I.ind b
  | .differentIndividuals as => DistinctPairs as fun a b => I.ind a ≠ I.ind b
  | .classAssertion CE a => CE.ext I (I.ind a)
  | .objectPropertyAssertion P a1 a2 => I.ope P (I.ind a1) (I.ind a2)
  | .negativeObjectPropertyAssertion P a1 a2 => ¬ I.ope P (I.ind a1) (I.ind a2)
  | .dataPropertyAssertion P a lt => I.dp P (I.ind a) (I.lit lt)
  | .negativeDataPropertyAssertion P a lt => ¬ I.dp P (I.ind a) (I.lit lt)
  -- annotations have no semantic meaning
  | .annotationAssertion .. | .subAnnotationPropertyOf .. | .annotationPropertyDomain ..
  | .annotationPropertyRange .. => True

/-- §2.4: "J ... such that ⋅ J coincides with ⋅ I on all named individuals":
the same interpretation with anonymous individuals sent by `f`. Every such J
is `I.reinterp f` for `f x := (_:x)J`. -/
def reinterp (f : NodeID → I.Obj) : Interp D :=
  { I with
    ind := fun
      | .named a => I.ind (.named a)
      | .anon x => f x
    named_ok := I.named_ok }

/-- §2.3.7: "An OWL 2 ontology O is satisfied in an interpretation I if all
axioms in the axiom closure of O ... are satisfied in I." Without imports the
axiom closure is `O.axs`; annotations on axioms are dropped (`AnnAxiom.ax`). -/
def Satisfies (O : Ontology) : Prop := ∀ ax ∈ O.axs, I.sat ax

end Interp

/-- §2.4: "I ... is a model of an OWL 2 ontology O w.r.t. D if an
interpretation J ... exists such that ⋅ J coincides with ⋅ I on all named
individuals and J satisfies O." -/
def IsModel {D : DatatypeMap} (I : Interp D) (O : Ontology) : Prop :=
  ∃ f : NodeID → I.Obj, (I.reinterp f).Satisfies O

/-- §2.5: "O entails O1 w.r.t. D if every model of O w.r.t. D and V is also a
model of O1 w.r.t. D and V." Anonymous individuals of the two ontologies are
re-interpreted independently, which is the standardising apart of §2.3.7. -/
def DEntails (D : DatatypeMap) (O1 O2 : Ontology) : Prop :=
  ∀ I : Interp D, IsModel I O1 → IsModel I O2

/-- §2.5: "O is consistent (or satisfiable) w.r.t. D if a model of O w.r.t. D
and V exists." -/
def Consistent (D : DatatypeMap) (O : Ontology) : Prop :=
  ∃ I : Interp D, IsModel I O

/-- An inconsistent ontology entails every ontology. -/
theorem DEntails.of_inconsistent {D : DatatypeMap} {O1 : Ontology} (h : ¬ Consistent D O1)
    (O2 : Ontology) : DEntails D O1 O2 :=
  fun I hI => absurd ⟨I, hI⟩ h

end Full
end OwlRlPr1
