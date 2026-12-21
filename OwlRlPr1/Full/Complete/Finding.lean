import OwlRlPr1.Full.Complete.Statement
import OwlRlPr1.Full.SafeModelRules

/-!
# Finding 8: a datatype map can interpret a datatype that O1 defines

Direct Semantics §2.2: "⋅ DT is the datatype interpretation function that
assigns to each datatype DT ∈ VDT a subset (DT)DT ⊆ ΔD such that ⋅ DT is the
same as in D for each datatype DT ∈ NDT, and (rdfs:Literal)DT = ΔD"; Table
8: "DatatypeDefinition( DT DR ) | (DT)DT = (DR)DT". Nothing excludes a
datatype that the ontology defines from NDT. When D interprets it, the
definition constrains D rather than the interpretation:

    O1 = { Declaration( Datatype( :foo ) )
           DatatypeDefinition( :foo rdfs:Literal ) }

with `:foo` in NDT and an empty value space (`D8`) makes (rdfs:Literal)DT =
ΔD empty, which it never is, so O1 is inconsistent with respect to `D8` and
entails O2 = { ClassAssertion( owl:Nothing :a ) }. RDF(O1) is
`:foo rdf:type rdfs:Datatype . :foo owl:equivalentClass rdfs:Literal .` and
the header; dt-type2 and dt-not-type range over "each datatype dt supported
in OWL 2 RL", which `:foo` is not, so no rule derives `false`, and the model
of `Full/SafeModel.lean` satisfies R ∪ FO(RDF(O1)) without the triple of O2.

* `finding8`: the witness meets `PR1RepairedHyp` to the letter, the Direct
  Semantics entailment holds and the first-order one fails, so
  `PR1Repaired D8 rd` is false (`pr1Repaired_false_D8`). Repair (e),
  `Ontology.FreshDatatypes`, excludes it; `PR1Repaired2` carries it.
* `finding8_data`: the same for the second variant of repair (b), whose
  rules cls-maxdqc1 and cls-maxdqc2 need an `owl:maxQualifiedCardinality`
  triple, so `PR1RepairedDataRules D8 rd` is false too
  (`pr1RepairedDataRules_false_D8`); `PR1RepairedData2` adds repair (e).
* `finding8_nonempty`, `pr1Repaired_false_nonempty`,
  `finding8_data_nonempty`, `pr1RepairedDataRules_false_nonempty`: the same
  failure with every value space nonempty (`D9`), and `finding8_guarded`,
  `pr1RepairedGuarded_false_D8`, `pr1RepairedGuarded_false_nonempty` for the
  guarded variant of repair (a).
* `ds1_false`: the same pair refutes Theorem DS1 of the Direct Semantics
  ("Let O1 and O2 be OWL 2 DL ontologies over a vocabulary V and D = ( NDT ,
  NLS , NFS , ⋅ DT , ⋅ LS , ⋅ FS ) a datatype map such that each datatype
  mentioned in O1 and O2 is rdfs:Literal, a datatype defined in the
  respective ontology, or it occurs in NDT. Furthermore, let D' = ... be a
  datatype map such that NDT ⊆ NDT', NLS(DT) = NLS'(DT), and NFS(DT) =
  NFS'(DT) for each DT ∈ NDT, and ⋅ DT ', ⋅ LS ', and ⋅ FS ' are extensions of
  ⋅ DT, ⋅ LS, and ⋅ FS, respectively. Then, O1 entails O2 w.r.t. D if and only
  if O1 entails O2 w.r.t. D'"). Take D = `D0`, the empty datatype map: `:foo`
  is defined in O1, rdfs:Literal is rdfs:Literal, NDT is empty, so every
  condition on D' holds for every D', in particular for D' = `D8`. O1 does
  not entail O2 with respect to `D0` and does with respect to `D8`.
  `ds1_false_nonempty` does the same with D = `Dbar` and D' = `D9`.

Prior art for the DS1 part. Hoehndorf's `lean-semantic-web` refuted DS1
first, as finding OWLSTRUCT-2 (public since commit 061a7181d1, 10 December
2026; report `audit/semweb/owl-structural.md`, now `defects/logic/owl-structural.md`; Lean `TheoremDS1_false` in
`LeanSemanticWeb/Specs/OwlDirectSemantics/Findings.lean`), with the witness D
= {xsd:integer}, D' = D plus `ex:dt` with string values, O1 = {
Declaration( Datatype( ex:dt ) ), DatatypeDefinition( ex:dt xsd:integer ) },
O2 = { SubClassOf( owl:Thing owl:Nothing ) }, and the repair that datatypes
defined in O1, O2 are not in NDT'. `ds1_false` and `ds1_false_nonempty`
reproduce OWLSTRUCT-2 on the semantics of this development with a different
witness. What Finding 8 adds is the consequence for PR1: the same mechanism
makes the rules incomplete, so PR1Repaired is false and repair (e) is needed.
`lean-semantic-web` does not connect OWLSTRUCT-2 to PR1, and its
`defects/logic/repairs/owl-profiles.md` lists "Completeness of the repaired
rule set (PR1 in general)" as not done.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

open SafeModel

def foo : IRI := .user "foo"
def a8 : IRI := .user "a"

/-- The datatype map with no data values and `:foo` as its only datatype. -/
def D8 : DatatypeMap where
  Val := Empty
  ndt := fun DT => DT == foo
  vs := fun _ _ => False
  ls := fun _ _ => none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := fun _ _ _ h => nomatch h
  ls_vs := fun _ _ _ h => nomatch h
  nfs_ndt := fun _ _ _ h => nomatch h
  fs_vs := fun _ _ _ _ h => nomatch h
  val_vs := fun v => nomatch v

/-- The empty datatype map. -/
def D0 : DatatypeMap where
  Val := Empty
  ndt := fun _ => false
  vs := fun _ _ => False
  ls := fun _ _ => none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := rfl
  ls_ndt := fun _ _ _ h => nomatch h
  ls_vs := fun _ _ _ h => nomatch h
  nfs_ndt := fun _ _ _ h => nomatch h
  fs_vs := fun _ _ _ _ h => nomatch h
  val_vs := fun v => nomatch v

theorem D0_ndt : D0.ndt = fun _ => false := rfl

/-- O1 = { Declaration( Datatype( :foo ) ) DatatypeDefinition( :foo
rdfs:Literal ) }. -/
def O1e : Ontology := .ofAxioms
  [ .declaration (.datatype foo), .datatypeDefinition foo (.datatype V.rdfsLiteral) ]

/-- O2 = { ClassAssertion( owl:Nothing :a ) }. -/
def O2e : Ontology := .ofAxioms [.classAssertion (.cls V.owlNothing) (.named a8)]

theorem hyp8 : PR1RepairedHyp D8 O1e O2e :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

theorem not_fresh8 : ¬ O1e.FreshDatatypes D8 := by decide

/-- O1e is inconsistent with respect to D8: (:foo)DT is the empty value
space of D8, and (rdfs:Literal)DT = ΔD is not empty. -/
theorem O1e_inconsistent : ¬ Consistent D8 O1e := by
  rintro ⟨I, f, hf⟩
  have hd := hf (.datatypeDefinition foo (.datatype V.rdfsLiteral)) (by
    simp [O1e, Ontology.axs_ofAxioms])
  obtain ⟨d⟩ := I.dat_ne
  obtain ⟨y, -, hy⟩ := (hd [d]).2 ⟨d, rfl, by simp [Interp.dt]⟩
  have h1 : foo ≠ V.rdfsLiteral := by decide
  have h2 : D8.ndt foo = true := by decide
  simp only [Interp.dt, h1, if_false, h2, if_true] at hy
  obtain ⟨v, -, -⟩ := hy
  exact nomatch v

theorem safe_O1e : Safe (RDF O1e) = true := by decide

/-- Finding 8. -/
theorem finding8 (rd : Reading) :
    PR1RepairedHyp D8 O1e O2e ∧ DEntails D8 O1e O2e ∧
    ¬ FOEntails ((RLTheory D8).add (rd.FO (RDF O1e))) (FOex (RDF O2e)) := by
  refine ⟨hyp8, DEntails.of_inconsistent O1e_inconsistent _, not_entails safe_O1e rd ?_⟩
  intro ρ hs
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h := hβ ⟨.iri a8, R.rdfType, .iri V.owlNothing⟩ (by decide)
  change T D8 (RDF O1e) (.node (.iri a8)) (.node (.iri (.rdf "type")))
    (.node (.iri V.owlNothing)) at h
  rw [T_type] at h
  exact typeOK_none (by decide) _ h

/-- PR1Repaired fails for D8. -/
theorem pr1Repaired_false_D8 (rd : Reading) : ¬ PR1Repaired D8 rd := by
  intro h
  obtain ⟨hyp, hde, hfo⟩ := finding8 rd
  exact hfo ((h O1e O2e hyp).1 hde)

/-- A model of O1e with respect to D0 in which `owl:Nothing` is empty, as
always: one object, every datatype outside NDT interpreted as all of ΔD. -/
def I0 : Interp D0 where
  Obj := Unit
  Extra := Unit
  obj_ne := ⟨()⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun C _ => C = V.owlThing
  op := fun P _ _ => P = V.owlTopObjectProperty
  dp := fun P _ _ => P = V.owlTopDataProperty
  ind := fun _ => ()
  dtx := fun _ _ => True
  named := fun _ => True
  named_ok := fun _ => trivial
  cls_thing := fun _ => rfl
  cls_nothing := fun _ h => absurd h (by decide)
  op_top := fun _ _ => rfl
  op_bot := fun _ _ h => absurd h (by decide)
  dp_top := fun _ _ => rfl
  dp_bot := fun _ _ h => absurd h (by decide)
  litDefault := fun _ => .inr ()

theorem not_dentails_D0 : ¬ DEntails D0 O1e O2e := by
  intro h
  have hm : IsModel I0 O1e := by
    refine ⟨fun _ => (), fun ax hax => ?_⟩
    simp only [O1e, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
    rcases hax with rfl | rfl
    · trivial
    · intro ys
      have h1 : foo ≠ V.rdfsLiteral := by decide
      have h2 : D0.ndt foo = false := rfl
      show (∃ y, ys = [y] ∧ Interp.dt _ foo y) ↔ (∃ y, ys = [y] ∧ Interp.dt _ V.rdfsLiteral y)
      simp only [Interp.dt, h1, h2, if_false, if_true]
      exact ⟨fun ⟨y, hy, _⟩ => ⟨y, hy, trivial⟩, fun ⟨y, hy, _⟩ => ⟨y, hy, trivial⟩⟩
  obtain ⟨f, hf⟩ := h I0 hm
  have := hf (.classAssertion (.cls V.owlNothing) (.named a8)) (by simp [O2e, Ontology.axs_ofAxioms])
  exact (show V.owlNothing ≠ V.owlThing by decide) this

/-- Theorem DS1 of the Direct Semantics fails for O1e and O2e with D = D0
and D' = D8: NDT of D0 is empty, so every condition DS1 puts on D' holds.
This reproduces OWLSTRUCT-2 of `lean-semantic-web` (`TheoremDS1_false`,
public since commit 061a7181d1, 10 December 2026), which refuted DS1 first,
with a different witness. -/
theorem ds1_false : ¬ DEntails D0 O1e O2e ∧ DEntails D8 O1e O2e :=
  ⟨not_dentails_D0, DEntails.of_inconsistent O1e_inconsistent _⟩

/-! ## The same witness and the second variant of repair (b) -/

theorem pk_maxqc : predKind (.owl "maxQualifiedCardinality") = .syn := by decide

/-- cls-maxdqc1 and cls-maxdqc2 hold in the safe model of a graph without
`owl:maxQualifiedCardinality` triples: their first atom never holds. -/
theorem dqc_holds {D : DatatypeMap} {G : Graph}
    (hG : ∀ t ∈ G, t.p ≠ .iri (.owl "maxQualifiedCardinality")) :
    Rules.clsMaxdqc1.Holds (model D G) ∧ Rules.clsMaxdqc2.Holds (model D G) := by
  constructor
  · intro σ hb
    have h1 := hb _ (List.mem_cons_self ..)
    change T D G (σ (.v "x")) (.node (.iri (.owl "maxQualifiedCardinality"))) _ at h1
    obtain ⟨t, ht, hp, -⟩ := T_syn pk_maxqc h1
    exact absurd hp (hG t ht)
  · intro σ hb
    have h1 := hb _ (List.mem_cons_self ..)
    change T D G (σ (.v "x")) (.node (.iri (.owl "maxQualifiedCardinality"))) _ at h1
    obtain ⟨t, ht, hp, -⟩ := T_syn pk_maxqc h1
    exact absurd hp (hG t ht)

theorem hypData8 : PR1RepairedDataHyp D8 O1e O2e :=
  ⟨hyp8.rl1, hyp8.rl2, hyp8.map1, hyp8.map2, hyp8.pun1, hyp8.pun2, hyp8.noAnn1, hyp8.imports1,
    hyp8.imports2, hyp8.anon1, hyp8.o2⟩

/-- Finding 8 for the second variant of repair (b): cls-maxdqc1 and
cls-maxdqc2 do not help. -/
theorem finding8_data (rd : Reading) :
    PR1RepairedDataHyp D8 O1e O2e ∧ DEntails D8 O1e O2e ∧
    ¬ FOEntails ((RLTheoryData D8).add (rd.FO (RDF O1e))) (FOex (RDF O2e)) := by
  refine ⟨hypData8, DEntails.of_inconsistent O1e_inconsistent _, ?_⟩
  intro h
  let ρ : Var → SD D8.Val := fun _ => .node (.bnode .header)
  have hdq := dqc_holds (D := D8) (G := RDF O1e) (by decide)
  have hs := h (model D8 (RDF O1e)) ρ (by
    intro ψ hψ
    rcases hψ with rfl | hψ | rfl | rfl
    · exact FO_holds safe_O1e rd ρ
    · exact models_RLTheory safe_O1e ρ ψ hψ
    · exact (Rule.sat_toFormula Rules.clsMaxdqc1 (model D8 (RDF O1e)) ρ).2 hdq.1
    · exact (Rule.sat_toFormula Rules.clsMaxdqc2 (model D8 (RDF O1e)) ρ).2 hdq.2)
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h' := hβ ⟨.iri a8, R.rdfType, .iri V.owlNothing⟩ (by decide)
  change T D8 (RDF O1e) (.node (.iri a8)) (.node (.iri (.rdf "type")))
    (.node (.iri V.owlNothing)) at h'
  rw [T_type] at h'
  exact typeOK_none (by decide) _ h'

/-- PR1RepairedDataRules fails for D8. -/
theorem pr1RepairedDataRules_false_D8 (rd : Reading) : ¬ PR1RepairedDataRules D8 rd := by
  intro h
  obtain ⟨hyp, hde, hfo⟩ := finding8_data rd
  exact hfo ((h O1e O2e hyp).1 hde)

/-! ## The same failure with nonempty value spaces

Neither text requires a value space to be nonempty. Structural Spec §4: "The
value space is the set of values of the datatype. Elements of the value
space are called data values." Direct Semantics §2.1: "For each datatype DT
∈ NDT, the interpretation function ⋅ DT assigns to DT a set (DT)DT called the
value space of DT." `D8` is therefore a datatype map, but the failure does
not depend on its empty value space. In `D9`, `:foo` has the value space
{true} and an empty lexical space, as Structural Spec §9.4 says of a
datatype defined by a datatype definition ("have empty lexical spaces and
therefore they MUST NOT occur in literals"), and a second datatype `:bar`
has the value space {false} and the lexical form "f". O1e still makes (:foo)DT =
(rdfs:Literal)DT = ΔD, and ΔD contains false, so O1e is inconsistent with
respect to `D9` and the rules still miss it. `Dbar` has `:bar` only, with a
single data value; `D9` extends it by sending that value to false and adding
`:foo`, so the pair is also a DS1 witness in the shape of OWLSTRUCT-2: D =
`Dbar`, D' = `D9`. -/

def bar : IRI := .user "bar"

/-- Two datatypes with disjoint nonempty value spaces: `:foo` with {true}
and no lexical form (Structural Spec §9.4), `:bar` with {false} and the
lexical form "f". -/
def D9 : DatatypeMap where
  Val := Bool
  ndt := fun DT => DT == foo || DT == bar
  vs := fun DT v => (DT = foo ∧ v = true) ∨ (DT = bar ∧ v = false)
  ls := fun DT LV => if DT = bar ∧ LV = "f" then some false else none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := by
    intro DT LV v h
    split at h
    · rename_i h'; rw [h'.1]; decide
    · exact nomatch h
  ls_vs := by
    intro DT LV v h
    split at h
    · rename_i h'; cases h; exact Or.inr ⟨h'.1, rfl⟩
    · exact nomatch h
  nfs_ndt := fun _ _ _ h => nomatch h
  fs_vs := fun _ _ _ _ h => nomatch h
  val_vs := fun v => by
    cases v
    · exact ⟨bar, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨foo, by decide, Or.inl ⟨rfl, rfl⟩⟩

/-- The datatype map with `:bar` only, its value space a single value with
the lexical form "f". -/
def Dbar : DatatypeMap where
  Val := Unit
  ndt := fun DT => DT == bar
  vs := fun DT _ => DT = bar
  ls := fun DT LV => if DT = bar ∧ LV = "f" then some () else none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := by
    intro DT LV v h
    split at h
    · rename_i h'; rw [h'.1]; decide
    · exact nomatch h
  ls_vs := by
    intro DT LV v h
    split at h
    · rename_i h'; exact h'.1
    · exact nomatch h
  nfs_ndt := fun _ _ _ h => nomatch h
  fs_vs := fun _ _ _ _ h => nomatch h
  val_vs := fun _ => ⟨bar, by decide, rfl⟩

/-- Every datatype of `D9` has a nonempty value space, the two value spaces
are disjoint, `:foo` has an empty lexical space (Structural Spec §9.4) and
`:bar` a nonempty one. -/
theorem D9_nonempty :
    (∀ DT, D9.ndt DT = true → ∃ v, D9.vs DT v) ∧
    ∀ v, ¬ (D9.vs foo v ∧ D9.vs bar v) := by
  refine ⟨fun DT h => ?_, fun v ⟨h1, h2⟩ => ?_⟩
  · have h' : DT = foo ∨ DT = bar := by
      simpa [D9, Bool.or_eq_true, beq_iff_eq] using h
    rcases h' with rfl | rfl
    · exact ⟨true, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨false, Or.inr ⟨rfl, rfl⟩⟩
  · rcases h1 with ⟨-, rfl⟩ | ⟨h, -⟩
    · rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (by decide)
      · exact Bool.noConfusion h
    · exact absurd h (by decide)

/-- `:foo` has no lexical form in `D9` and `:bar` has one. -/
theorem D9_lexical : (∀ LV, D9.ls foo LV = none) ∧ D9.ls bar "f" = some false := by
  have h : foo ≠ bar := by decide
  exact ⟨fun LV => by simp [D9, h], by simp [D9]⟩

/-- The same for `Dbar`. -/
theorem Dbar_nonempty :
    ∀ DT, Dbar.ndt DT = true → (∃ v, Dbar.vs DT v) ∧ ∃ LV v, Dbar.ls DT LV = some v := by
  intro DT h
  have h' : DT = bar := by simpa [Dbar, beq_iff_eq] using h
  subst h'
  exact ⟨⟨(), rfl⟩, "f", (), by simp [Dbar]⟩

/-- `D9` extends `Dbar` as DS1 requires of D', with the data value of `Dbar`
sent to false: NDT ⊆ NDT', and for every datatype in NDT the value space,
the lexical forms and the facets are the same. -/
theorem D9_extends_Dbar :
    ∃ e : Dbar.Val → D9.Val, Function.Injective e ∧
      (∀ DT, Dbar.ndt DT = true → D9.ndt DT = true) ∧
      ∀ DT, Dbar.ndt DT = true →
        (∀ v, Dbar.vs DT v ↔ D9.vs DT (e v)) ∧ (∀ w, D9.vs DT w → ∃ v, w = e v) ∧
        (∀ LV, (Dbar.ls DT LV).map e = D9.ls DT LV) ∧ ∀ F v, Dbar.nfs DT F v = D9.nfs DT F (e v) := by
  have hb : ∀ DT, Dbar.ndt DT = true → DT = bar := fun DT h => by
    simpa [Dbar, beq_iff_eq] using h
  have hne : bar ≠ foo := by decide
  refine ⟨fun _ => false, fun _ _ _ => rfl, fun DT h => ?_, fun DT h => ?_⟩
  · rw [hb DT h]; decide
  · obtain rfl := hb DT h
    refine ⟨fun v => ?_, fun w hw => ?_, fun LV => ?_, fun _ _ => rfl⟩
    · show bar = bar ↔ (bar = foo ∧ false = true) ∨ (bar = bar ∧ false = false)
      simp
    · rcases hw with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h hne
      · exact ⟨(), rfl⟩
    · show Option.map (fun _ => false) (if bar = bar ∧ LV = "f" then some () else none) =
        (if bar = bar ∧ LV = "f" then some false else none)
      by_cases h1 : LV = "f"
      · simp [h1]
      · simp [h1]

theorem hyp9 : PR1RepairedHyp D9 O1e O2e :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

theorem not_fresh9 : ¬ O1e.FreshDatatypes D9 := by decide

/-- O1e is inconsistent with respect to D9: (:foo)DT = {true}, while
(rdfs:Literal)DT = ΔD contains false. -/
theorem O1e_inconsistent9 : ¬ Consistent D9 O1e := by
  rintro ⟨I, f, hf⟩
  have hd := hf (.datatypeDefinition foo (.datatype V.rdfsLiteral)) (by
    simp [O1e, Ontology.axs_ofAxioms])
  obtain ⟨y, hy1, hy⟩ := (hd [.inl false]).2 ⟨.inl false, rfl, by simp [Interp.dt]⟩
  cases hy1
  have h1 : foo ≠ V.rdfsLiteral := by decide
  have h2 : D9.ndt foo = true := by decide
  simp only [Interp.dt, h1, if_false, h2, if_true] at hy
  obtain ⟨v, hv, hvs⟩ := hy
  cases hv
  rcases hvs with ⟨-, h⟩ | ⟨h, -⟩
  · exact Bool.noConfusion h
  · exact absurd h (by decide)

/-- Finding 8 with nonempty value spaces. -/
theorem finding8_nonempty (rd : Reading) :
    PR1RepairedHyp D9 O1e O2e ∧ DEntails D9 O1e O2e ∧
    ¬ FOEntails ((RLTheory D9).add (rd.FO (RDF O1e))) (FOex (RDF O2e)) := by
  refine ⟨hyp9, DEntails.of_inconsistent O1e_inconsistent9 _, not_entails safe_O1e rd ?_⟩
  intro ρ hs
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h := hβ ⟨.iri a8, R.rdfType, .iri V.owlNothing⟩ (by decide)
  change T D9 (RDF O1e) (.node (.iri a8)) (.node (.iri (.rdf "type")))
    (.node (.iri V.owlNothing)) at h
  rw [T_type] at h
  exact typeOK_none (by decide) _ h

/-- PR1Repaired fails for D9. -/
theorem pr1Repaired_false_nonempty (rd : Reading) : ¬ PR1Repaired D9 rd := by
  intro h
  obtain ⟨hyp, hde, hfo⟩ := finding8_nonempty rd
  exact hfo ((h O1e O2e hyp).1 hde)

theorem hypData9 : PR1RepairedDataHyp D9 O1e O2e :=
  ⟨hyp9.rl1, hyp9.rl2, hyp9.map1, hyp9.map2, hyp9.pun1, hyp9.pun2, hyp9.noAnn1, hyp9.imports1,
    hyp9.imports2, hyp9.anon1, hyp9.o2⟩

/-- Finding 8 with nonempty value spaces, for the second variant of repair
(b). -/
theorem finding8_data_nonempty (rd : Reading) :
    PR1RepairedDataHyp D9 O1e O2e ∧ DEntails D9 O1e O2e ∧
    ¬ FOEntails ((RLTheoryData D9).add (rd.FO (RDF O1e))) (FOex (RDF O2e)) := by
  refine ⟨hypData9, DEntails.of_inconsistent O1e_inconsistent9 _, ?_⟩
  intro h
  let ρ : Var → SD D9.Val := fun _ => .node (.bnode .header)
  have hdq := dqc_holds (D := D9) (G := RDF O1e) (by decide)
  have hs := h (model D9 (RDF O1e)) ρ (by
    intro ψ hψ
    rcases hψ with rfl | hψ | rfl | rfl
    · exact FO_holds safe_O1e rd ρ
    · exact models_RLTheory safe_O1e ρ ψ hψ
    · exact (Rule.sat_toFormula Rules.clsMaxdqc1 (model D9 (RDF O1e)) ρ).2 hdq.1
    · exact (Rule.sat_toFormula Rules.clsMaxdqc2 (model D9 (RDF O1e)) ρ).2 hdq.2)
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h' := hβ ⟨.iri a8, R.rdfType, .iri V.owlNothing⟩ (by decide)
  change T D9 (RDF O1e) (.node (.iri a8)) (.node (.iri (.rdf "type")))
    (.node (.iri V.owlNothing)) at h'
  rw [T_type] at h'
  exact typeOK_none (by decide) _ h'

/-- PR1RepairedDataRules fails for D9. -/
theorem pr1RepairedDataRules_false_nonempty (rd : Reading) : ¬ PR1RepairedDataRules D9 rd := by
  intro h
  obtain ⟨hyp, hde, hfo⟩ := finding8_data_nonempty rd
  exact hfo ((h O1e O2e hyp).1 hde)

/-- A model of O1e with respect to `Dbar`: `:foo` is outside NDT, so its
extension is chosen freely, here as all of ΔD, like rdfs:Literal. -/
def Ibar : Interp Dbar where
  Obj := Unit
  Extra := Unit
  obj_ne := ⟨()⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun C _ => C = V.owlThing
  op := fun P _ _ => P = V.owlTopObjectProperty
  dp := fun P _ _ => P = V.owlTopDataProperty
  ind := fun _ => ()
  dtx := fun _ _ => True
  named := fun _ => True
  named_ok := fun _ => trivial
  cls_thing := fun _ => rfl
  cls_nothing := fun _ h => absurd h (by decide)
  op_top := fun _ _ => rfl
  op_bot := fun _ _ h => absurd h (by decide)
  dp_top := fun _ _ => rfl
  dp_bot := fun _ _ h => absurd h (by decide)
  litDefault := fun _ => .inr ()

theorem not_dentails_Dbar : ¬ DEntails Dbar O1e O2e := by
  intro h
  have hm : IsModel Ibar O1e := by
    refine ⟨fun _ => (), fun ax hax => ?_⟩
    simp only [O1e, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
    rcases hax with rfl | rfl
    · trivial
    · intro ys
      have h1 : foo ≠ V.rdfsLiteral := by decide
      have h2 : Dbar.ndt foo = false := by decide
      show (∃ y, ys = [y] ∧ Interp.dt _ foo y) ↔ (∃ y, ys = [y] ∧ Interp.dt _ V.rdfsLiteral y)
      simp only [Interp.dt, h1, h2, if_false, if_true]
      exact ⟨fun ⟨y, hy, _⟩ => ⟨y, hy, trivial⟩, fun ⟨y, hy, _⟩ => ⟨y, hy, trivial⟩⟩
  obtain ⟨f, hf⟩ := h Ibar hm
  have := hf (.classAssertion (.cls V.owlNothing) (.named a8)) (by simp [O2e, Ontology.axs_ofAxioms])
  exact (show V.owlNothing ≠ V.owlThing by decide) this

/-- Theorem DS1 fails with every value space nonempty: D = `Dbar`, D' =
`D9`, which extends it as DS1 requires (`D9_extends_Dbar`), and O1e, O2e. This reproduces
OWLSTRUCT-2 of `lean-semantic-web` (witness D = {xsd:integer}, D' = D plus
`ex:dt`, O1 = { Declaration( Datatype( ex:dt ) ), DatatypeDefinition( ex:dt
xsd:integer ) }) on the semantics of this development. -/
theorem ds1_false_nonempty : ¬ DEntails Dbar O1e O2e ∧ DEntails D9 O1e O2e :=
  ⟨not_dentails_Dbar, DEntails.of_inconsistent O1e_inconsistent9 _⟩

/-- DS1's extension hypotheses for D = `D0` and D' = `D8`: NDT of `D0` is
empty, so they hold vacuously, in the shape of `D9_extends_Dbar`. -/
theorem D8_extends_D0 :
    ∃ e : D0.Val → D8.Val, Function.Injective e ∧
      (∀ DT, D0.ndt DT = true → D8.ndt DT = true) ∧
      ∀ DT, D0.ndt DT = true →
        (∀ v, D0.vs DT v ↔ D8.vs DT (e v)) ∧ (∀ w, D8.vs DT w → ∃ v, w = e v) ∧
        (∀ LV, (D0.ls DT LV).map e = D8.ls DT LV) ∧ ∀ F v, D0.nfs DT F v = D8.nfs DT F (e v) :=
  ⟨fun v => (show Empty from v).elim, fun v => (show Empty from v).elim,
   fun DT h => absurd h (by simp [D0]), fun DT h => absurd h (by simp [D0])⟩

/-- DS1's hypothesis on the datatypes the two ontologies mention: each is
rdfs:Literal, defined in the respective ontology, or in NDT; here for every
datatype map, since O1e mentions only `:foo`, which it defines, and
rdfs:Literal, and O2e mentions none. -/
theorem ds1_mentioned :
    (∀ DT ∈ O1e.datatypes, DT = V.rdfsLiteral ∨ DT ∈ O1e.definedDatatypes) ∧
    O2e.datatypes = [] := by
  decide

/-! ## The same witness and the guarded variant of repair (a)

O1e has no individuals, so it meets `PR1RepairedGuardedHyp` too, and
guarding prp-key does not touch the datatype rules: `PR1RepairedGuarded`
fails for `D8` and for `D9`, and its completeness half needs repair (e) as
well. -/

/-- A rule stays true when its body grows. -/
theorem Rule.holds_of_body_sub {M : Structure} {b b' : List Atom} {h : Head}
    (hs : ∀ a ∈ b, a ∈ b') (hr : (Rule.mk b h).Holds M) : (Rule.mk b' h).Holds M :=
  fun σ hb => hr σ (fun a ha => hb a (hs a ha))

/-- The safe model of a safe graph satisfies the guarded rule set. -/
theorem models_RLTheoryGuarded {D : DatatypeMap} {G : Graph} (hS : Safe G = true)
    (ρ : Var → SD D.Val) : ∀ φ, RLTheoryGuarded D φ → φ.sat (model D G) ρ := by
  rintro φ (⟨nm, r, -, hr, rfl⟩ | ⟨mask, -, rfl⟩)
  · exact (Rule.sat_toFormula r (model D G) ρ).2 (rules_hold hS nm r hr)
  · refine (Rule.sat_toFormula _ (model D G) ρ).2 ?_
    have hk := prpKey_holds (D := D) (G := G) mask.length
    exact Rule.holds_of_body_sub (b := (Rules.prpKey mask.length).body)
      (fun a ha => by simp only [List.mem_append]; exact Or.inl (Or.inl ha)) hk

/-- O1e meets the hypotheses of the guarded repair, for every datatype
map. -/
theorem guardedHyp_e (D : DatatypeMap) (h : PR1RepairedHyp D O1e O2e) :
    PR1RepairedGuardedHyp D O1e O2e :=
  ⟨h.rl1, h.rl2, h.map1, h.map2, h.pun1, h.pun2, h.noAnn1, h.imports1, h.imports2,
    by decide, h.noQDMax1, h.o2⟩

theorem not_entails_guarded {D : DatatypeMap} (rd : Reading) :
    ¬ FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1e))) (FOex (RDF O2e)) := by
  intro h
  let ρ : Var → SD D.Val := fun _ => .node (.bnode .header)
  have hs := h (model D (RDF O1e)) ρ (by
    intro ψ hψ
    rcases hψ with rfl | hψ
    · exact FO_holds safe_O1e rd ρ
    · exact models_RLTheoryGuarded safe_O1e ρ ψ hψ)
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h' := hβ ⟨.iri a8, R.rdfType, .iri V.owlNothing⟩ (by decide)
  change T D (RDF O1e) (.node (.iri a8)) (.node (.iri (.rdf "type")))
    (.node (.iri V.owlNothing)) at h'
  rw [T_type] at h'
  exact typeOK_none (by decide) _ h'

/-- Finding 8 for the guarded variant of repair (a), with nonempty value
spaces. -/
theorem finding8_guarded (rd : Reading) :
    PR1RepairedGuardedHyp D9 O1e O2e ∧ DEntails D9 O1e O2e ∧
    ¬ FOEntails ((RLTheoryGuarded D9).add (rd.FO (RDF O1e))) (FOex (RDF O2e)) :=
  ⟨guardedHyp_e D9 hyp9, DEntails.of_inconsistent O1e_inconsistent9 _, not_entails_guarded rd⟩

/-- PR1RepairedGuarded fails for D8. -/
theorem pr1RepairedGuarded_false_D8 (rd : Reading) : ¬ PR1RepairedGuarded D8 rd := by
  intro h
  exact not_entails_guarded rd
    ((h O1e O2e (guardedHyp_e D8 hyp8)).1 (DEntails.of_inconsistent O1e_inconsistent _))

/-- PR1RepairedGuarded fails for D9. -/
theorem pr1RepairedGuarded_false_nonempty (rd : Reading) : ¬ PR1RepairedGuarded D9 rd := by
  intro h
  obtain ⟨hyp, hde, hfo⟩ := finding8_guarded rd
  exact hfo ((h O1e O2e hyp).1 hde)

end Complete
end Full
end OwlRlPr1
