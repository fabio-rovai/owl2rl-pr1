import OwlRlPr1.Full.Port
import OwlRlPr1.Full.SafeModelRules

/-!
# Findings forced by the formalisation

Numbered as in the README.

* Finding 1 (`finding1`): guarding prp-key on `?x` and `?y` only, as
  Schneider's 2009 remark and the 2026 engines that "merge named individuals
  only" do, does not repair PR1. Direct Semantics Table 9 also requires the
  key values to be named ("zi ∈ NAMED for each 1 ≤ i ≤ m"), and an anonymous
  individual can be the shared value of two named key subjects without
  breaking any restriction of Structural Spec §11.2. The same witness refutes
  `PR1Original` for every datatype map (`pr1_original_false_any`), with both
  key subjects named and no literal.
* Finding 2 (`finding2_iri`, `finding2_annotation`): the header of O2.
  Table 1 maps "Ontology( ontologyIRI ... )" to "ontologyIRI rdf:type
  owl:Ontology ." and ontology annotations to "TANN(annotation1,
  ontologyIRI)"; no rule derives either, while the Direct Semantics ignores
  both. O2 with an IRI, or with an ontology annotation and no axioms, meets
  every hypothesis of PR1 and is entailed by every ontology, but its
  translation is not entailed. Repair (d).
* Finding 3 (`finding3`): an annotated assertion in O2. §2.3.1 of the mapping
  adds "_:x rdf:type owl:Axiom . _:x owl:annotatedSource s . ...", which no
  rule derives; the Direct Semantics ignores annotations. So PR1's "each axiom
  in O2 is an assertion of the form ..." must be read without axiom
  annotations. Repair (d).
* Finding 4 (`prof1_letter`): PROF-1 to the letter. `DataMaxCardinality( 1
  :dp xsd:integer )` with two distinct integer values is inconsistent under
  the Direct Semantics, the rules derive nothing from it (`owl:onDataRange`
  occurs in no rule), and the witness O2 = `ClassAssertion( owl:Nothing :a )`
  meets the typing constraints of O2 with no declaration, because
  "Declaration( Class( owl:Nothing ) )" is one of the "Declarations of
  Built-In Entities" (Structural Spec §5.8, Table 5). Repair (b).

The non-entailments use the model of `Full/SafeModel.lean`.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Findings

open Port SafeModel

/-- Entailment by a model where the second ontology has no axioms. -/
theorem dentails_of_no_axioms (D : DatatypeMap) (O1 O2 : Ontology) (h : O2.axs = []) :
    DEntails D O1 O2 :=
  fun I _ => ⟨fun _ => Classical.choice I.obj_ne, fun ax hax => by rw [h] at hax; cases hax⟩

/-- An ontology without literals is over every datatype map. -/
theorem overMap_of_nil (D : DatatypeMap) {O : Ontology} (hl : O.lits = []) (hd : O.datatypes = []) :
    O.OverMap D :=
  ⟨fun _ h => (by rw [hl] at h; cases h), fun _ h => (by rw [hd] at h; cases h)⟩

/-! ## Finding 1: the key values must be named too -/

def p : IRI := .user "p"
def q : IRI := .user "q"

/-- O1g = { Declaration( Class( :C ) ) Declaration( ObjectProperty( :p ) )
Declaration( ObjectProperty( :q ) ) Declaration( NamedIndividual( :a ) )
Declaration( NamedIndividual( :b ) ) HasKey( :C ( :p ) () )
ClassAssertion( :C :a ) ClassAssertion( :C :b )
ObjectPropertyAssertion( :p :a _:x ) ObjectPropertyAssertion( :p :b _:y )
FunctionalObjectProperty( :q ) ObjectPropertyAssertion( :q _:w _:x )
ObjectPropertyAssertion( :q _:w _:y ) }.

The anonymous individual graph is the tree _:x — _:w — _:y; `_:w` has no
assertion with a named individual, so §11.2 holds. Functionality of `:q`
makes `_:x` and `_:y` denote the same object, the shared `:p`-value of the
named `:a` and `:b`, which need not be in NAMED. -/
def O1g : Ontology := .ofAxioms
  [ .declaration (.cls C), .declaration (.objectProperty p), .declaration (.objectProperty q),
    .declaration (.namedIndividual a), .declaration (.namedIndividual b),
    .hasKey (.cls C) [.op p] [],
    .classAssertion (.cls C) (.named a), .classAssertion (.cls C) (.named b),
    .objectPropertyAssertion (.op p) (.named a) (.anon "x"),
    .objectPropertyAssertion (.op p) (.named b) (.anon "y"),
    .functionalObjectProperty (.op q),
    .objectPropertyAssertion (.op q) (.anon "w") (.anon "x"),
    .objectPropertyAssertion (.op q) (.anon "w") (.anon "y") ]

/-- O2g = { SameIndividual( :a :b ) } -/
def O2g : Ontology := .ofAxioms [.sameIndividual [.named a, .named b]]

theorem O1g_lits : O1g.lits = [] := by decide
theorem O1g_datatypes : O1g.datatypes = [] := by decide
theorem O2g_lits : O2g.lits = [] := by decide
theorem O2g_datatypes : O2g.datatypes = [] := by decide

theorem hyp_g (D : DatatypeMap) : PR1Hyp D O1g O2g :=
  ⟨by decide, by decide, overMap_of_nil D O1g_lits O1g_datatypes,
    overMap_of_nil D O2g_lits O2g_datatypes, by decide, by decide, by decide, by decide, rfl, rfl⟩

/-- O1g also meets the hypotheses of the guarded repair: it declares its
named individuals and has no qualified data maximum cardinality. -/
theorem guardedHyp_g (D : DatatypeMap) : PR1RepairedGuardedHyp D O1g O2g :=
  ⟨by decide, by decide, overMap_of_nil D O1g_lits O1g_datatypes,
    overMap_of_nil D O2g_lits O2g_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

/-- prp-fp gives `T(_:y, owl:sameAs, _:x)`, eq-rep-o gives `T(:b, :p, _:x)`,
and a key rule gives `T(:a, owl:sameAs, :b)`. -/
theorem derive_g (M : Structure) (β : BNode → M.D) (hG : M.GraphHolds β (RDF O1g))
    (hF : Rules.prpFp.Holds M) (hO : Rules.eqRepO.Holds M)
    (hK : (Rules.prpKey 1).Holds M ∨ (Rules.prpKeyXY 1).Holds M) :
    M.T (r M a) (r M (.owl "sameAs")) (r M b) := by
  have h1 := hG ⟨.iri C, R.owl "hasKey", .bnode (.cell [0, 5] 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell [0, 5] 0), R.rdfFirst, .iri p⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell [0, 5] 0), R.rdfRest, R.rdfNil⟩ (by decide)
  have ha := hG ⟨.iri a, R.rdfType, .iri C⟩ (by decide)
  have hb := hG ⟨.iri b, R.rdfType, .iri C⟩ (by decide)
  have hna := hG ⟨.iri a, R.rdfType, R.owl "NamedIndividual"⟩ (by decide)
  have hnb := hG ⟨.iri b, R.rdfType, R.owl "NamedIndividual"⟩ (by decide)
  have hax := hG ⟨.iri a, .iri p, .bnode (.anon "x")⟩ (by decide)
  have hby := hG ⟨.iri b, .iri p, .bnode (.anon "y")⟩ (by decide)
  have hfp := hG ⟨.iri q, R.rdfType, R.owl "FunctionalProperty"⟩ (by decide)
  have hwx := hG ⟨.bnode (.anon "w"), .iri q, .bnode (.anon "x")⟩ (by decide)
  have hwy := hG ⟨.bnode (.anon "w"), .iri q, .bnode (.anon "y")⟩ (by decide)
  have hyx := prpFp_apply hF _ _ _ _ hfp hwy hwx
  have hbx := eqRepO_apply hO _ _ _ _ hyx hby
  rcases hK with hK | hK
  · exact prpKey1_apply hK _ _ _ _ _ _ h1 h2 h3 ha hax hb hbx
  · exact prpKeyXY1_apply hK _ _ _ _ _ _ h1 h2 h3 ha hax hb hbx hna hnb

theorem fo_entailed_g (Rs : Theory) (hF : Rs Rules.prpFp.toFormula) (hO : Rs Rules.eqRepO.toFormula)
    (hK : Rs (Rules.prpKey 1).toFormula ∨ Rs (Rules.prpKeyXY 1).toFormula) :
    FOEntails (Rs.add (FOex (RDF O1g))) (FOex (RDF O2g)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hab := derive_g M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hF)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hO)))
    (hK.imp (fun h => (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr h)))
      (fun h => (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr h))))
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  have key : ∀ t ∈ RDF O2g,
      t = ⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩ ∨ t = ⟨.iri a, R.owl "sameAs", .iri b⟩ := by
    decide
  rcases key t ht with rfl | rfl
  · exact hβ _ (by decide)
  · exact hab

inductive Wg where
  | a | b | w | e
  deriving DecidableEq

/-- The countermodel: :C = {a, b}, :p = {(a, e), (b, e)}, :q = {(w, e)},
`_:x`, `_:y` ↦ e, `_:w` ↦ w, NAMED = {a, b}. The key premise needs a shared
:p-value in NAMED, and the only shared value, e, is not in NAMED. -/
def Ig (D : DatatypeMap) : Interp D where
  Obj := Wg
  Extra := Unit
  obj_ne := ⟨.a⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun K o => K = V.owlThing ∨ (K = C ∧ (o = .a ∨ o = .b))
  op := fun P o o' => P = V.owlTopObjectProperty ∨
    (P = p ∧ (o = .a ∨ o = .b) ∧ o' = .e) ∨ (P = q ∧ o = .w ∧ o' = .e)
  dp := fun P _ _ => P = V.owlTopDataProperty
  ind := fun
    | .named i => if i = b then .b else .a
    | .anon _ => .e
  dtx := fun _ _ => True
  named := fun o => o = .a ∨ o = .b
  named_ok := by intro i; simp only; split <;> simp
  cls_thing := fun _ => Or.inl rfl
  cls_nothing := by intro o h; simp [V.owlNothing, V.owlThing, C] at h
  op_top := fun _ _ => Or.inl rfl
  op_bot := by intro _ _ h; simp [V.owlBottomObjectProperty, V.owlTopObjectProperty, p, q] at h
  dp_top := fun _ _ => rfl
  dp_bot := by intro _ _ h; simp [V.owlBottomDataProperty, V.owlTopDataProperty] at h
  litDefault := fun _ => .inr ()

def fg : NodeID → Wg := fun n => if n = "w" then .w else .e

theorem Ig_model (D : DatatypeMap) : IsModel (Ig D) O1g := by
  refine ⟨fg, ?_⟩
  intro ax hax
  simp only [O1g, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · intro u v _ _ _ _ hk _
    obtain ⟨z, h1, -, hz⟩ := hk (.op p) (by simp)
    simp only [Interp.ope, Interp.reinterp, Ig, p, q, V.owlTopObjectProperty] at h1 hz
    cases u <;> cases z <;> simp_all
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Ig, a, b, C]
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Ig, a, b, C]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Ig, fg, a, b, p, q]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Ig, fg, a, b, p, q]
  · intro u y₁ y₂ h1 h2
    simp only [Interp.ope, Interp.reinterp, Ig, p, q, V.owlTopObjectProperty] at h1 h2
    cases u <;> cases y₁ <;> cases y₂ <;> simp_all <;> rfl
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Ig, fg, q]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Ig, fg, q]

theorem not_direct_entailed_g (D : DatatypeMap) : ¬ DEntails D O1g O2g := by
  intro h
  obtain ⟨g, hg⟩ := h (Ig D) (Ig_model D)
  have := hg (.sameIndividual [.named a, .named b]) (by simp [O2g, Ontology.axs_ofAxioms])
  have h01 := this 0 1 (.named a) (.named b) rfl rfl
  simp [Interp.reinterp, Ig, a, b] at h01

theorem prpKeyXY1_memXY (D : DatatypeMap) : RLTheoryGuardedXY D (Rules.prpKeyXY 1).toFormula :=
  Or.inr ⟨1, Nat.le_refl 1, rfl⟩
theorem prpFp_memXY (D : DatatypeMap) : RLTheoryGuardedXY D Rules.prpFp.toFormula :=
  Or.inl ⟨.prpFp, _, by decide, rfl, rfl⟩
theorem eqRepO_memXY (D : DatatypeMap) : RLTheoryGuardedXY D Rules.eqRepO.toFormula :=
  Or.inl ⟨.eqRepO, _, by decide, rfl, rfl⟩

/-- Finding 1. With prp-key guarded on `?x` and `?y`, O1g meets every
hypothesis of the guarded repair, the rules still entail SameIndividual( :a
:b ) under both readings, and the Direct Semantics does not entail it. -/
theorem finding1 (D : DatatypeMap) (rd : Reading) :
    PR1RepairedGuardedHyp D O1g O2g ∧
    FOEntails ((RLTheoryGuardedXY D).add (rd.FO (RDF O1g))) (FOex (RDF O2g)) ∧
    ¬ DEntails D O1g O2g :=
  ⟨guardedHyp_g D,
   reading_of_ex (fo_entailed_g _ (prpFp_memXY D) (eqRepO_memXY D) (Or.inr (prpKeyXY1_memXY D))) rd,
   not_direct_entailed_g D⟩

theorem guardedXY_false (D : DatatypeMap) (rd : Reading) : ¬ PR1RepairedGuardedXY D rd := by
  intro h
  obtain ⟨hyp, hfo, hnot⟩ := finding1 D rd
  exact hnot ((h _ _ hyp).2 hfo)

/-- The same witness refutes PR1 as stated, for every datatype map: no
literal is needed, and both key subjects are named. -/
theorem pr1_original_false_any (D : DatatypeMap) (rd : Reading) : ¬ PR1Original D rd := by
  intro h
  have hfo := fo_entailed_g (RLTheory D) (prpFp_mem D) (eqRepO_mem D) (Or.inl (prpKey1_mem D))
  exact not_direct_entailed_g D ((h _ _ (hyp_g D)).2 (reading_of_ex hfo rd))

/-! ## Finding 2: the header of O2 -/

/-- O1h = { Declaration( Class( :C ) ) ClassAssertion( :C :a ) } -/
def O1h : Ontology := .ofAxioms [.declaration (.cls C), .classAssertion (.cls C) (.named a)]

/-- `Ontology( <o2> )`. -/
def O2iri : Ontology := { header := some (.user "o2", none), axioms := [] }

/-- `Ontology( Annotation( rdfs:seeAlso <doc> ) )`. -/
def O2ann : Ontology :=
  { annotations := [.mk [] (.rdfs "seeAlso") (.iri (.user "doc"))], axioms := [] }

theorem safe_O1h : Safe (RDF O1h) = true := by decide

theorem O1h_lits : O1h.lits = [] := by decide
theorem O1h_datatypes : O1h.datatypes = [] := by decide

theorem hyp_iri (D : DatatypeMap) : PR1Hyp D O1h O2iri :=
  ⟨by decide, by decide, overMap_of_nil D O1h_lits O1h_datatypes,
    overMap_of_nil D (by decide) (by decide), by decide, by decide, by decide, by decide, rfl, rfl⟩

theorem hyp_ann (D : DatatypeMap) : PR1Hyp D O1h O2ann :=
  ⟨by decide, by decide, overMap_of_nil D O1h_lits O1h_datatypes,
    overMap_of_nil D (by decide) (by decide), by decide, by decide, by decide, by decide, rfl, rfl⟩

/-- No triple of RDF(O1h) has the subject `<o2>` or the predicate
`rdfs:seeAlso`. -/
theorem O1h_triples : ∀ t ∈ RDF O1h, t.s ≠ .iri (.user "o2") ∧ t.p ≠ .iri (.rdfs "seeAlso") := by
  decide

/-- Finding 2, ontology IRI: every ontology entails `Ontology( <o2> )`, the
rules do not entail `T(<o2>, rdf:type, owl:Ontology)`. -/
theorem finding2_iri (D : DatatypeMap) (rd : Reading) :
    PR1Hyp D O1h O2iri ∧ DEntails D O1h O2iri ∧
    ¬ FOEntails ((RLTheory D).add (rd.FO (RDF O1h))) (FOex (RDF O2iri)) := by
  refine ⟨hyp_iri D, dentails_of_no_axioms D _ _ rfl, not_entails safe_O1h rd ?_⟩
  intro ρ hs
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h := hβ ⟨.iri (.user "o2"), R.rdfType, R.owl "Ontology"⟩ (by decide)
  change T D (RDF O1h) (.node (.iri (.user "o2"))) (.node (.iri (.rdf "type")))
    (.node (.iri (.owl "Ontology"))) at h
  rw [T_type] at h
  have hk : typeKind (.owl "Ontology") = .syn := by decide
  simp only [typeOK, hk, inG] at h
  obtain ⟨t, ht, hs, -, -⟩ := h
  exact (O1h_triples t ht).1 (cst_eq_iri hs)

/-- Finding 2, ontology annotation: every ontology entails `Ontology(
Annotation( rdfs:seeAlso <doc> ) )`, the rules do not entail the annotation
triple. -/
theorem finding2_annotation (D : DatatypeMap) (rd : Reading) :
    PR1Hyp D O1h O2ann ∧ DEntails D O1h O2ann ∧
    ¬ FOEntails ((RLTheory D).add (rd.FO (RDF O1h))) (FOex (RDF O2ann)) := by
  refine ⟨hyp_ann D, dentails_of_no_axioms D _ _ rfl, not_entails safe_O1h rd ?_⟩
  intro ρ hs
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h := hβ ⟨.bnode .header, .iri (.rdfs "seeAlso"), .iri (.user "doc")⟩ (by decide)
  have hk : predKind (.rdfs "seeAlso") = .syn := by decide
  obtain ⟨t, ht, hp, -, -⟩ := T_syn (D := D) (G := RDF O1h) hk h
  exact (O1h_triples t ht).2 hp

/-- So PR1 as stated also fails in the "only if" direction, for every
datatype map and both readings. -/
theorem pr1_original_false_only_if (D : DatatypeMap) (rd : Reading) : ¬ PR1Original D rd := by
  intro h
  obtain ⟨hyp, hd, hfo⟩ := finding2_iri D rd
  exact hfo ((h _ _ hyp).1 hd)

/-! ## Finding 3: annotated assertions in O2 -/

/-- O2 = { Declaration( Class( :C ) ) ClassAssertion( Annotation( rdfs:seeAlso
<doc> ) :C :a ) } -/
def O2a : Ontology :=
  { axioms := [{ ax := .declaration (.cls C) },
               { anns := [.mk [] (.rdfs "seeAlso") (.iri (.user "doc"))],
                 ax := .classAssertion (.cls C) (.named a) }] }

/-- Finding 3: O2a is an OWL 2 RL ontology that O1h entails (annotations
"have no semantic meaning"), and it meets every other hypothesis of the
repaired theorem, but the reification triples of its annotated assertion are
not entailed by FO(RDF(O1h)) ∪ R. -/
theorem finding3 (D : DatatypeMap) (rd : Reading) :
    O2a.InRL ∧ O2a.NoPunning ∧ O2a.header = none ∧ O2a.annotations = [] ∧
    DEntails D O1h O2a ∧
    ¬ FOEntails ((RLTheory D).add (rd.FO (RDF O1h))) (FOex (RDF O2a)) := by
  refine ⟨by decide, by decide, rfl, rfl, ?_, not_entails safe_O1h rd ?_⟩
  · intro I ⟨f, hf⟩
    refine ⟨f, fun ax hax => ?_⟩
    have hax' : ax = .declaration (.cls C) ∨ ax = .classAssertion (.cls C) (.named a) := by
      simpa [O2a, Ontology.axs] using hax
    rcases hax' with rfl | rfl
    · trivial
    · exact hf _ (by simp [O1h, Ontology.axs_ofAxioms])
  · intro ρ hs
    obtain ⟨β, hβ⟩ := sat_FOex.1 hs
    have h := hβ ⟨.bnode (.axiomNode 1 0), R.rdfType, R.owl "Axiom"⟩ (by decide)
    change T D (RDF O1h) (β (.axiomNode 1 0)) (.node (.iri (.rdf "type")))
      (.node (.iri (.owl "Axiom"))) at h
    rw [T_type] at h
    have hk : typeKind (.owl "Axiom") = .syn := by decide
    simp only [typeOK, hk, inG] at h
    obtain ⟨t, ht, -, -, ho⟩ := h
    have key : ∀ t ∈ RDF O1h, t.o ≠ .iri (.owl "Axiom") := by decide
    exact key t ht (cst_eq_iri ho)

/-! ## Finding 4: PROF-1, to the letter -/

def A : IRI := .user "A"
def five : Literal := ⟨"5", V.xsdInteger⟩
def six : Literal := ⟨"6", V.xsdInteger⟩

/-- O1d = { Declaration( Class( :A ) ) Declaration( DataProperty( :dp ) )
SubClassOf( :A DataMaxCardinality( 1 :dp xsd:integer ) ) ClassAssertion( :A
:a ) DataPropertyAssertion( :dp :a "5"^^xsd:integer ) DataPropertyAssertion(
:dp :a "6"^^xsd:integer ) } -/
def O1d : Ontology := .ofAxioms
  [ .declaration (.cls A), .declaration (.dataProperty dp),
    .subClassOf (.cls A) (.dataMaxCardinalityQ 1 dp (.datatype V.xsdInteger)),
    .classAssertion (.cls A) (.named a),
    .dataPropertyAssertion dp (.named a) five, .dataPropertyAssertion dp (.named a) six ]

/-- O2d = { ClassAssertion( owl:Nothing :a ) }: an OWL 2 RL ontology with no
declaration, since owl:Nothing is declared by Table 5. -/
def O2d : Ontology := .ofAxioms [.classAssertion (.cls V.owlNothing) (.named a)]

theorem hyp_d (D : DatatypeMap) (h5 : (D.value five).isSome) (h6 : (D.value six).isSome) :
    PR1Hyp D O1d O2d := by
  have hdt : D.ndt V.xsdInteger = true := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h5
    exact D.ls_ndt _ _ _ hw
  refine ⟨by decide, by decide, ⟨?_, ?_⟩, overMap_of_nil D (by decide) (by decide),
    by decide, by decide, by decide, by decide, rfl, rfl⟩
  · intro lt hlt
    have : lt = five ∨ lt = six := by
      simpa [O1d, Ontology.ofAxioms, Ontology.lits, AnnAxiom.lits, Axiom.lits, ClassExpr.lits,
        DataRange.lits, Annotation.litsL] using hlt
    rcases this with rfl | rfl
    · exact h5
    · exact h6
  · intro DT hDT
    have : DT = V.xsdInteger := by
      simpa [O1d, Ontology.ofAxioms, Ontology.datatypes, Ontology.axs, Axiom.datatypes,
        ClassExpr.datatypes, DataRange.datatypes, five, six] using hDT
    subst this; exact Or.inr (Or.inl hdt)

/-- O1d is inconsistent when "5" and "6" denote different integers. -/
theorem O1d_inconsistent (D : DatatypeMap) {v₅ v₆ : D.Val} (h5 : D.value five = some v₅)
    (h6 : D.value six = some v₆) (hne : v₅ ≠ v₆) : ¬ Consistent D O1d := by
  rintro ⟨I, f, hf⟩
  let J := I.reinterp f
  have hsub := hf (.subClassOf (.cls A) (.dataMaxCardinalityQ 1 dp (.datatype V.xsdInteger)))
    (by simp [O1d, Ontology.axs_ofAxioms])
  have hA := hf (.classAssertion (.cls A) (.named a)) (by simp [O1d, Ontology.axs_ofAxioms])
  have hd5 := hf (.dataPropertyAssertion dp (.named a) five) (by simp [O1d, Ontology.axs_ofAxioms])
  have hd6 := hf (.dataPropertyAssertion dp (.named a) six) (by simp [O1d, Ontology.axs_ofAxioms])
  have hmax := hsub _ hA
  simp only [Interp.sat, ClassExpr.ext] at hd5 hd6 hmax
  have hl5 : J.lit five = .inl v₅ := by simp [Interp.lit, h5]
  have hl6 : J.lit six = .inl v₆ := by simp [Interp.lit, h6]
  rw [hl5] at hd5
  rw [hl6] at hd6
  have hint : D.ndt V.xsdInteger = true := D.ls_ndt _ _ _ h5
  have hdt : ∀ v, D.vs V.xsdInteger v → (DataRange.datatype V.xsdInteger).ext J [.inl v] := by
    intro v hv
    refine ⟨_, rfl, ?_⟩
    simp only [Interp.dt, hint]
    rw [if_neg (by decide)]
    exact ⟨v, rfl, hv⟩
  have hlen := hmax [.inl v₅, .inl v₆] (by simp [hne]) (by
    intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨hd5, hdt _ (D.ls_vs _ _ _ h5)⟩
    · exact ⟨hd6, hdt _ (D.ls_vs _ _ _ h6)⟩)
  simp at hlen

theorem safe_O1d : Safe (RDF O1d) = true := by decide

/-- Finding 4: PROF-1 with an O2 that meets PR1's hypotheses to the letter.
O1d entails every ontology, in particular O2d, but FO(RDF(O1d)) ∪ R does not
entail `T(:a, rdf:type, owl:Nothing)`, under either reading, because the rules
never read `owl:onDataRange`. -/
theorem prof1_letter (D : DatatypeMap) {v₅ v₆ : D.Val} (h5 : D.value five = some v₅)
    (h6 : D.value six = some v₆) (hne : v₅ ≠ v₆) (rd : Reading) :
    PR1Hyp D O1d O2d ∧ DEntails D O1d O2d ∧
    ¬ FOEntails ((RLTheory D).add (rd.FO (RDF O1d))) (FOex (RDF O2d)) := by
  refine ⟨hyp_d D (by simp [h5]) (by simp [h6]),
    DEntails.of_inconsistent (O1d_inconsistent D h5 h6 hne) _, not_entails safe_O1d rd ?_⟩
  intro ρ hs
  obtain ⟨β, hβ⟩ := sat_FOex.1 hs
  have h := hβ ⟨.iri a, R.rdfType, .iri V.owlNothing⟩ (by decide)
  change T D (RDF O1d) (.node (.iri a)) (.node (.iri (.rdf "type"))) (.node (.iri V.owlNothing)) at h
  rw [T_type] at h
  exact typeOK_none (by decide) _ h

end Findings
end Full
end OwlRlPr1
