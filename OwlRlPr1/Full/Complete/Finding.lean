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
and D' = D8: NDT of D0 is empty, so every condition DS1 puts on D' holds. -/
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

end Complete
end Full
end OwlRlPr1
