import OwlRlPr1.Full.Findings

/-!
# Non-vacuity

A nontrivial OWL 2 RL ontology `Onv` that uses each of the three RL
class-expression sorts:

    Declaration( Class( :A ) ) Declaration( Class( :B ) ) Declaration( Class( :E ) )
    Declaration( Class( :F ) ) Declaration( ObjectProperty( :p ) )
    SubClassOf( ObjectSomeValuesFrom( :p :A ) :B )          -- subClassExpression
    SubClassOf( :B ObjectAllValuesFrom( :p :E ) )           -- superClassExpression
    EquivalentClasses( :F ObjectIntersectionOf( :B :E ) )   -- equivClassExpression
    ClassAssertion( :A :b ) ObjectPropertyAssertion( :p :a :b )

* `onv_rl`: it is an OWL 2 RL ontology, with the three sorts checked;
* `onv_consistent`: it has a Direct model, for every datatype map;
* `onv_rules_satisfiable`: the full rule theory R plus FO(RDF(Onv)) has a
  model, under both readings;
* `onv_repaired_hyp` and `onv_agree`: with O2 = { Declaration( Class( :B ) )
  ClassAssertion( :B :a ) }, the hypotheses of `PR1Repaired` hold and both
  sides of its conclusion are true, so neither the hypotheses nor the
  entailments are vacuous.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace NonVacuity

open Port SafeModel Findings

def Bc : IRI := .user "B"
def E : IRI := .user "E"
def F : IRI := .user "F"

def svf : ClassExpr := .objectSomeValuesFrom (.op p) (.cls A)
def avf : ClassExpr := .objectAllValuesFrom (.op p) (.cls E)
def inter : ClassExpr := .objectIntersectionOf [.cls Bc, .cls E]

def Onv : Ontology := .ofAxioms
  [ .declaration (.cls A), .declaration (.cls Bc), .declaration (.cls E), .declaration (.cls F),
    .declaration (.objectProperty p),
    .subClassOf svf (.cls Bc),
    .subClassOf (.cls Bc) avf,
    .equivalentClasses [.cls F, inter],
    .classAssertion (.cls A) (.named b),
    .objectPropertyAssertion (.op p) (.named a) (.named b) ]

/-- Onv is in OWL 2 RL, puns nothing, and uses a subClassExpression that is
not a superClassExpression, a superClassExpression that is not a
subClassExpression, and an equivClassExpression that is not a class. -/
theorem onv_rl :
    Onv.InRL ∧ Onv.NoPunning ∧
    (svf.isSub = true ∧ svf.isSuper = false) ∧
    (avf.isSuper = true ∧ avf.isSub = false) ∧
    (inter.isEquiv = true) := by decide

theorem Onv_lits : Onv.lits = [] := by decide
theorem Onv_datatypes : Onv.datatypes = [] := by decide

/-- A model: every class but owl:Nothing and every property but the bottom
properties hold of everything, over one object. -/
def Inv (D : DatatypeMap) : Interp D where
  Obj := Unit
  Extra := Unit
  obj_ne := ⟨()⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun K _ => K ≠ V.owlNothing
  op := fun P _ _ => P ≠ V.owlBottomObjectProperty
  dp := fun P _ _ => P ≠ V.owlBottomDataProperty
  ind := fun _ => ()
  dtx := fun _ _ => True
  named := fun _ => True
  named_ok := fun _ => trivial
  cls_thing := fun _ => by decide
  cls_nothing := fun _ h => h rfl
  op_top := fun _ _ => by decide
  op_bot := fun _ _ h => h rfl
  dp_top := fun _ _ => by decide
  dp_bot := fun _ _ h => h rfl
  litDefault := fun _ => .inr ()

theorem onv_consistent (D : DatatypeMap) : Consistent D Onv := by
  refine ⟨Inv D, fun _ => (), fun ax hax => ?_⟩
  simp only [Onv, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · intro _ _; simp [ClassExpr.ext, Interp.reinterp, Inv, Bc, V.owlNothing]
  · intro _ _ _ _; simp [ClassExpr.ext, Interp.reinterp, Inv, E, V.owlNothing]
  · intro j k CEj CEk hj hk z
    have h : ∀ CE ∈ [ClassExpr.cls F, inter], ClassExpr.ext ((Inv D).reinterp fun _ => ()) CE z := by
      intro CE hCE
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hCE
      rcases hCE with rfl | rfl
      · simp [ClassExpr.ext, Interp.reinterp, Inv, F, V.owlNothing]
      · simp [inter, ClassExpr.ext, ClassExpr.extAll, Interp.reinterp, Inv, Bc, E, V.owlNothing]
    exact ⟨fun _ => h _ (List.mem_of_getElem? hk), fun _ => h _ (List.mem_of_getElem? hj)⟩
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Inv, A, V.owlNothing]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Inv, p, V.owlBottomObjectProperty]

theorem safe_Onv : Safe (RDF Onv) = true := by decide

/-- R ∪ FO(RDF(Onv)) has a model, for every datatype map and both readings. -/
theorem onv_rules_satisfiable (D : DatatypeMap) (rd : Reading) :
    ∃ (M : Structure) (ρ : Var → M.D), ∀ ψ, ((RLTheory D).add (rd.FO (RDF Onv))) ψ → ψ.sat M ρ :=
  satisfiable safe_Onv rd

/-- The consequence `ClassAssertion( :B :a )`, with the declaration it needs. -/
def O2nv : Ontology := .ofAxioms [.declaration (.cls Bc), .classAssertion (.cls Bc) (.named a)]

theorem onv_repaired_hyp (D : DatatypeMap) : PR1RepairedHyp D Onv O2nv :=
  ⟨by decide, by decide, overMap_of_nil D Onv_lits Onv_datatypes,
    overMap_of_nil D (by decide) (by decide), by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

theorem onv_dentails (D : DatatypeMap) : DEntails D Onv O2nv := by
  intro I ⟨f, hf⟩
  refine ⟨f, fun ax hax => ?_⟩
  simp only [O2nv, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl
  · trivial
  · have hs := hf (.subClassOf svf (.cls Bc)) (by simp [Onv, Ontology.axs_ofAxioms])
    have hA := hf (.classAssertion (.cls A) (.named b)) (by simp [Onv, Ontology.axs_ofAxioms])
    have hp := hf (.objectPropertyAssertion (.op p) (.named a) (.named b))
      (by simp [Onv, Ontology.axs_ofAxioms])
    exact hs _ ⟨_, hp, hA⟩

section Apply
variable {M : Structure}

theorem clsSvf1_apply (h : Rules.clsSvf1.Holds M) (x y p u v : M.D)
    (h1 : M.T x (r M (.owl "someValuesFrom")) y) (h2 : M.T x (r M (.owl "onProperty")) p)
    (h3 : M.T u p v) (h4 : M.T v (r M (.rdf "type")) y) : M.T u (r M (.rdf "type")) x := by
  let σ : Var → M.D := fun
    | .v "x" => x | .v "y" => y | .v "p" => p | .v "u" => u | .v "v" => v | _ => x
  have := h σ (by
    intro a ha
    simp only [Rules.clsSvf1, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

theorem caxSco_apply (h : Rules.caxSco.Holds M) (c₁ c₂ x : M.D)
    (h1 : M.T c₁ (r M (.rdfs "subClassOf")) c₂) (h2 : M.T x (r M (.rdf "type")) c₁) :
    M.T x (r M (.rdf "type")) c₂ := by
  let σ : Var → M.D := fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "x" => x | _ => x
  have := h σ (by
    intro a ha
    simp only [Rules.caxSco, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

end Apply

/-- The rules derive the consequence: cls-svf1 on `T(:a, :p, :b)` and
`T(:b, rdf:type, :A)`, then cax-sco. -/
theorem onv_fo (D : DatatypeMap) (rd : Reading) :
    FOEntails ((RLTheory D).add (rd.FO (RDF Onv))) (FOex (RDF O2nv)) := by
  apply reading_of_ex _ rd
  intro M ρ hΓ
  obtain ⟨β, hG⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hS := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr (RLTheory.mem (nm := .clsSvf1) rfl)))
  have hC := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr (RLTheory.mem (nm := .caxSco) rfl)))
  have h1 := hG ⟨.bnode (.gen [0, 5]), R.owl "someValuesFrom", .iri A⟩ (by decide)
  have h2 := hG ⟨.bnode (.gen [0, 5]), R.owl "onProperty", .iri p⟩ (by decide)
  have h3 := hG ⟨.iri a, .iri p, .iri b⟩ (by decide)
  have h4 := hG ⟨.iri b, R.rdfType, .iri A⟩ (by decide)
  have h5 := hG ⟨.bnode (.gen [0, 5]), R.rdfsSubClassOf, .iri Bc⟩ (by decide)
  have hB := hG ⟨.iri Bc, R.rdfType, R.owl "Class"⟩ (by decide)
  have hx := clsSvf1_apply hS _ _ _ _ _ h1 h2 h3 h4
  have hab := caxSco_apply hC _ _ _ h5 hx
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  have key : ∀ t ∈ RDF O2nv, t = ⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩ ∨
      t = ⟨.iri Bc, R.rdfType, R.owl "Class"⟩ ∨ t = ⟨.iri a, R.rdfType, .iri Bc⟩ := by decide
  rcases key t ht with rfl | rfl | rfl
  · exact hG _ (by decide)
  · exact hB
  · exact hab

/-- PR1Repaired's hypotheses hold for (Onv, O2nv) and both sides of its
conclusion are true. -/
theorem onv_agree (D : DatatypeMap) (rd : Reading) :
    PR1RepairedHyp D Onv O2nv ∧ DEntails D Onv O2nv ∧
    FOEntails ((RLTheory D).add (rd.FO (RDF Onv))) (FOex (RDF O2nv)) :=
  ⟨onv_repaired_hyp D, onv_dentails D, onv_fo D rd⟩

end NonVacuity
end Full
end OwlRlPr1
