import OwlRlPr1.Full.Statement
import OwlRlPr1.Full.Pinned.Rules

/-!
# The counterexamples, on the full definitions

The fragment's `Counterexample.pr1_fails_letter` and `Counterexample.pr1_false`
(`OwlRlPr1/Fragment/Counterexample.lean`) are restated here for the full
syntax, the full Direct Semantics, the full mapping and the 78 rules:

* `pr1_fails_letter`: example 3 (O2 = `SameIndividual( :c :d )`, rules
  prp-key, eq-rep-s, prp-fp) meets every hypothesis of `PR1Hyp`, for every
  datatype map in which the literal "1" has a data value, and any rule set
  containing the three rules entails FO(RDF(O2)) under both readings while
  the Direct Semantics does not entail O2;
* `pr1_original_false`: hence `PR1Original D rd` is false, for the full rule
  set R = `RLTheory D` (by `FOEntails.mono`);
* `pr1_false`: example 2 (O2 = `SameIndividual( :a :b )`) refutes PR1 for
  every rule set containing prp-key and eq-rep-s, under both readings;
* `only_assertions_untyped`: an O2 made of PR1 assertions that uses a class or
  property outside Table 5 fails the typing constraints.

How `Repair.repaired_sound` (fragment) relates to `PR1Repaired`. It proves
the soundness half (FO entailment implies Direct entailment) for the
fragment's syntax (named classes, keys, functional properties, the four
assertion forms), O1 without punning or anonymous individuals, O2 of PR1
assertions, and every rule set whose members are among 8 of the 78 rules
(prp-key at every length, prp-fp, eq-ref, eq-sym, eq-trans, eq-rep-s,
eq-rep-p, eq-rep-o). It does not imply the soundness half of `PR1Repaired`:
more rules give more first-order entailments, so soundness for `RLTheory D`
is the stronger claim, and the fragment's types are not embedded in the full
ones. The implication runs the other way: the soundness half of
`PR1Repaired`, restricted to the fragment's image and to sub-theories of
`RLTheory D` (by `FOEntails.mono`), gives `repaired_sound` back.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Port

/-! ## Rule applications in an arbitrary structure -/

section Apply
variable {M : Structure}

/-- The element named by an IRI. -/
def r (M : Structure) (i : IRI) : M.D := M.const (.iri i)

theorem prpKey1_apply (h : (Rules.prpKey 1).Holds M) (c u p x z y : M.D)
    (h1 : M.T c (r M (.owl "hasKey")) u) (h2 : M.T u (r M (.rdf "first")) p)
    (h3 : M.T u (r M (.rdf "rest")) (r M (.rdf "nil")))
    (h4 : M.T x (r M (.rdf "type")) c) (h5 : M.T x p z)
    (h6 : M.T y (r M (.rdf "type")) c) (h7 : M.T y p z) :
    M.T x (r M (.owl "sameAs")) y := by
  let σ : Var → M.D := fun
    | .v "c" => c | .v "u" => u | .i "p" 1 => p | .v "x" => x | .i "z" 1 => z | .v "y" => y
    | _ => x
  have := h σ (by
    intro a ha
    simp only [Rules.prpKey, Rules.LIST, Rules.listGo, Rules.keyAtoms, Rules.idx, List.range,
      List.range.loop, List.map, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false, List.singleton_append] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

theorem prpKeyXY1_apply (h : (Rules.prpKeyXY 1).Holds M) (c u p x z y : M.D)
    (h1 : M.T c (r M (.owl "hasKey")) u) (h2 : M.T u (r M (.rdf "first")) p)
    (h3 : M.T u (r M (.rdf "rest")) (r M (.rdf "nil")))
    (h4 : M.T x (r M (.rdf "type")) c) (h5 : M.T x p z)
    (h6 : M.T y (r M (.rdf "type")) c) (h7 : M.T y p z)
    (h8 : M.T x (r M (.rdf "type")) (r M (.owl "NamedIndividual")))
    (h9 : M.T y (r M (.rdf "type")) (r M (.owl "NamedIndividual"))) :
    M.T x (r M (.owl "sameAs")) y := by
  let σ : Var → M.D := fun
    | .v "c" => c | .v "u" => u | .i "p" 1 => p | .v "x" => x | .i "z" 1 => z | .v "y" => y
    | _ => x
  have := h σ (by
    intro a ha
    simp only [Rules.prpKeyXY, Rules.prpKey, Rules.LIST, Rules.listGo, Rules.keyAtoms,
      Rules.idx, List.range, List.range.loop, List.map, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false, List.singleton_append, List.append_assoc,
      List.mem_append] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

theorem eqRepS_apply (h : Rules.eqRepS.Holds M) (s s' p o : M.D)
    (h1 : M.T s (r M (.owl "sameAs")) s') (h2 : M.T s p o) : M.T s' p o := by
  let σ : Var → M.D := fun | .v "s" => s | .v "s'" => s' | .v "p" => p | .v "o" => o | _ => s
  have := h σ (by
    intro a ha
    simp only [Rules.eqRepS, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

theorem eqRepO_apply (h : Rules.eqRepO.Holds M) (s p o o' : M.D)
    (h1 : M.T o (r M (.owl "sameAs")) o') (h2 : M.T s p o) : M.T s p o' := by
  let σ : Var → M.D := fun | .v "s" => s | .v "o'" => o' | .v "p" => p | .v "o" => o | _ => s
  have := h σ (by
    intro a ha
    simp only [Rules.eqRepO, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

theorem prpFp_apply (h : Rules.prpFp.Holds M) (p x y₁ y₂ : M.D)
    (h1 : M.T p (r M (.rdf "type")) (r M (.owl "FunctionalProperty")))
    (h2 : M.T x p y₁) (h3 : M.T x p y₂) : M.T y₁ (r M (.owl "sameAs")) y₂ := by
  let σ : Var → M.D := fun | .v "p" => p | .v "x" => x | .i "y" 1 => y₁ | .i "y" 2 => y₂ | _ => x
  have := h σ (by
    intro a ha
    simp only [Rules.prpFp, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

end Apply

/-- The three rules are in R. -/
theorem prpKey1_mem (D : DatatypeMap) : RLTheory D (Rules.prpKey 1).toFormula :=
  RLTheory.mem (nm := .prpKey) ⟨1, Nat.le_refl 1, rfl⟩
theorem eqRepS_mem (D : DatatypeMap) : RLTheory D Rules.eqRepS.toFormula :=
  RLTheory.mem (nm := .eqRepS) rfl
theorem eqRepO_mem (D : DatatypeMap) : RLTheory D Rules.eqRepO.toFormula :=
  RLTheory.mem (nm := .eqRepO) rfl
theorem prpFp_mem (D : DatatypeMap) : RLTheory D Rules.prpFp.toFormula :=
  RLTheory.mem (nm := .prpFp) rfl

/-- Entailment from the existential premise gives entailment from the Skolem
premise. -/
theorem sk_of_ex {R : Theory} {G : Graph} {φ : Formula} (h : FOEntails (R.add (FOex G)) φ) :
    FOEntails (R.add (FOsk G)) φ := h.strengthen FOsk_imp_FOex

theorem reading_of_ex {R : Theory} {G : Graph} {φ : Formula} (h : FOEntails (R.add (FOex G)) φ)
    (rd : Reading) : FOEntails (R.add (rd.FO G)) φ := by
  cases rd
  · exact h
  · exact sk_of_ex h

/-! ## Names -/

def C : IRI := .user "C"
def dp : IRI := .user "dp"
def f : IRI := .user "f"
def a : IRI := .user "a"
def b : IRI := .user "b"
def c : IRI := .user "c"
def d : IRI := .user "d"
def x : Individual := .anon "x"
/-- `"1"`, that is `"1"^^xsd:string`. -/
def one : Literal := ⟨"1", V.xsdString⟩
/-- `"2"^^xsd:string`. -/
def two : Literal := ⟨"2", V.xsdString⟩

/-! ## Example 3, to the letter -/

/-- O1f = { Declaration( Class( :C ) ) Declaration( DataProperty( :dp ) )
Declaration( ObjectProperty( :f ) ) HasKey( :C () ( :dp ) )
ClassAssertion( :C :a ) ClassAssertion( :C _:x )
DataPropertyAssertion( :dp :a "1" ) DataPropertyAssertion( :dp _:x "1" )
FunctionalObjectProperty( :f ) ObjectPropertyAssertion( :f _:x :c )
ObjectPropertyAssertion( :f :a :d ) } -/
def O1f : Ontology := .ofAxioms
  [ .declaration (.cls C), .declaration (.dataProperty dp), .declaration (.objectProperty f),
    .hasKey (.cls C) [] [dp],
    .classAssertion (.cls C) (.named a), .classAssertion (.cls C) x,
    .dataPropertyAssertion dp (.named a) one, .dataPropertyAssertion dp x one,
    .functionalObjectProperty (.op f),
    .objectPropertyAssertion (.op f) x (.named c),
    .objectPropertyAssertion (.op f) (.named a) (.named d) ]

/-- O2f = { SameIndividual( :c :d ) } -/
def O2f : Ontology := .ofAxioms [.sameIndividual [.named c, .named d]]

/-- Every hypothesis of PR1 holds, for every datatype map in which "1" has a
data value (the OWL 2 datatype map is one). -/
theorem hyp_f (D : DatatypeMap) (hv : (D.value one).isSome) : PR1Hyp D O1f O2f := by
  have hdt : D.ndt V.xsdString = true := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv
    exact D.ls_ndt _ _ _ hw
  refine ⟨by decide, by decide, ⟨?_, ?_⟩,
    ⟨fun _ h => absurd h (by simp [Ontology.lits, Ontology.ofAxioms, AnnAxiom.lits, Axiom.lits,
        Annotation.litsL, O2f]),
     fun _ h => absurd h (by simp [Ontology.datatypes, Ontology.axs, Ontology.ofAxioms,
        Axiom.datatypes, O2f])⟩,
    by decide, by decide, by decide, by decide, rfl, rfl⟩
  · intro lt hlt
    simp only [O1f, Ontology.ofAxioms, Ontology.lits, List.map, List.flatMap_cons,
      AnnAxiom.lits, Axiom.lits, ClassExpr.lits, Annotation.litsL, List.append_nil,
      List.flatMap_nil, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.cons_append] at hlt
    rcases hlt with rfl | rfl <;> exact hv
  · intro DT hDT
    simp only [O1f, Ontology.ofAxioms, Ontology.datatypes, Ontology.axs, List.map,
      List.flatMap_cons, Axiom.datatypes, ClassExpr.datatypes, List.flatMap_nil,
      List.nil_append, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false,
      List.cons_append] at hDT
    rcases hDT with rfl | rfl <;> exact Or.inr (Or.inl hdt)

/-- The derivation: prp-key gives `T(_:x, owl:sameAs, :a)`, eq-rep-s gives
`T(:a, :f, :c)`, prp-fp with `T(:a, :f, :d)` gives `T(:c, owl:sameAs, :d)`. -/
theorem derive_f (M : Structure) (β : BNode → M.D) (hG : M.GraphHolds β (RDF O1f))
    (hK : (Rules.prpKey 1).Holds M) (hE : Rules.eqRepS.Holds M) (hF : Rules.prpFp.Holds M) :
    M.T (r M c) (r M (.owl "sameAs")) (r M d) := by
  have h1 := hG ⟨.iri C, R.owl "hasKey", .bnode (.cell [0, 3] 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell [0, 3] 0), R.rdfFirst, .iri dp⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell [0, 3] 0), R.rdfRest, R.rdfNil⟩ (by decide)
  have ha := hG ⟨.iri a, R.rdfType, .iri C⟩ (by decide)
  have hx := hG ⟨.bnode (.anon "x"), R.rdfType, .iri C⟩ (by decide)
  have ha1 := hG ⟨.iri a, .iri dp, .lit one⟩ (by decide)
  have hx1 := hG ⟨.bnode (.anon "x"), .iri dp, .lit one⟩ (by decide)
  have hfp := hG ⟨.iri f, R.rdfType, R.owl "FunctionalProperty"⟩ (by decide)
  have hxc := hG ⟨.bnode (.anon "x"), .iri f, .iri c⟩ (by decide)
  have had := hG ⟨.iri a, .iri f, .iri d⟩ (by decide)
  have hxa := prpKey1_apply hK _ _ _ _ _ _ h1 h2 h3 hx hx1 ha ha1
  have hac := eqRepS_apply hE _ _ _ _ hxa hxc
  exact prpFp_apply hF _ _ _ _ hfp hac had

/-- FO(RDF(O1f)) ∪ R ⊨ FO(RDF(O2f)) for every rule set R with prp-key,
eq-rep-s and prp-fp. -/
theorem fo_entailed_f (Rs : Theory) (hk : Rs (Rules.prpKey 1).toFormula)
    (he : Rs Rules.eqRepS.toFormula) (hf : Rs Rules.prpFp.toFormula) :
    FOEntails (Rs.add (FOex (RDF O1f))) (FOex (RDF O2f)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hcd := derive_f M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he))) ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hf)))
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  have key : ∀ t ∈ RDF O2f,
      t = ⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩ ∨ t = ⟨.iri c, R.owl "sameAs", .iri d⟩ := by
    decide
  rcases key t ht with rfl | rfl
  · exact hβ _ (by decide)
  · exact hcd

/-- The four objects of the countermodel; `e` is what `_:x` denotes. -/
inductive W4 where
  | a | c | d | e
  deriving DecidableEq

/-- The data value of "1" in ΔD = D.Val ⊕ Unit. -/
def oneVal (D : DatatypeMap) : D.Val ⊕ Unit :=
  match D.value one with
  | some v => .inl v
  | none => .inr ()

/-- The countermodel, for any datatype map: NAMED = {a, c, d}, `_:x` ↦ `e`;
`:f` = {(e, c), (a, d)} is functional; `e` shares :C and the :dp value "1"
with `a`, but is not in NAMED, so the key does not identify them; `c ≠ d`. -/
def Iwf (D : DatatypeMap) : Interp D where
  Obj := W4
  Extra := Unit
  obj_ne := ⟨.a⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun K o => K = V.owlThing ∨ (K = C ∧ (o = .a ∨ o = .e))
  op := fun P o o' => P = V.owlTopObjectProperty ∨
    (P = f ∧ ((o = .e ∧ o' = .c) ∨ (o = .a ∧ o' = .d)))
  dp := fun P o w => P = V.owlTopDataProperty ∨ (P = dp ∧ (o = .a ∨ o = .e) ∧ w = oneVal D)
  ind := fun
    | .named i => if i = c then .c else if i = d then .d else .a
    | .anon _ => .e
  dtx := fun _ _ => True
  named := fun o => o ≠ .e
  named_ok := by
    intro i
    simp only
    split <;> (try split) <;> simp
  cls_thing := fun _ => Or.inl rfl
  cls_nothing := by intro o h; simp [V.owlNothing, V.owlThing, C] at h
  op_top := fun _ _ => Or.inl rfl
  op_bot := by intro _ _ h; simp [V.owlBottomObjectProperty, V.owlTopObjectProperty, f] at h
  dp_top := fun _ _ => Or.inl rfl
  dp_bot := by intro _ _ h; simp [V.owlBottomDataProperty, V.owlTopDataProperty, dp] at h
  litDefault := fun _ => .inr ()

theorem Iwf_lit_one (D : DatatypeMap) : (Iwf D).lit one = oneVal D := by
  unfold Interp.lit oneVal
  cases D.value one <;> rfl

theorem Iwf_model (D : DatatypeMap) : IsModel (Iwf D) O1f := by
  refine ⟨fun _ => W4.e, ?_⟩
  intro ax hax
  simp only [O1f, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · -- the key: both elements are in :C ∩ NAMED = {a}
    intro u w hu hnu hw hnw _ _
    simp only [ClassExpr.ext, Interp.reinterp, Iwf, C, V.owlThing] at hu hw hnu hnw
    cases u <;> cases w <;> simp_all <;> rfl
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Iwf, a, c, d, C]
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Iwf, x, C]
  · show (Iwf D).dp dp _ ((Iwf D).lit one)
    rw [Iwf_lit_one]; simp [Interp.reinterp, Iwf, a, c, d]
  · show (Iwf D).dp dp _ ((Iwf D).lit one)
    rw [Iwf_lit_one]; simp [Interp.reinterp, Iwf, x]
  · intro u y₁ y₂ h1 h2
    simp only [Interp.ope, Interp.reinterp, Iwf, f, V.owlTopObjectProperty] at h1 h2
    cases u <;> cases y₁ <;> cases y₂ <;> simp_all <;> rfl
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Iwf, x, c, f]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Iwf, a, c, d, f]

theorem not_direct_entailed_f (D : DatatypeMap) : ¬ DEntails D O1f O2f := by
  intro h
  obtain ⟨g, hg⟩ := h (Iwf D) (Iwf_model D)
  have := hg (.sameIndividual [.named c, .named d]) (by simp [O2f, Ontology.axs_ofAxioms])
  have h01 := this 0 1 (.named c) (.named d) rfl rfl
  simp [Interp.reinterp, Iwf, c, d] at h01

/-- Example 3 on the full definitions: every hypothesis of PR1, the rules
entail FO(RDF(O2f)) under both readings, and the Direct Semantics does not
entail O2f. -/
theorem pr1_fails_letter (D : DatatypeMap) (hv : (D.value one).isSome) (Rs : Theory)
    (hk : Rs (Rules.prpKey 1).toFormula) (he : Rs Rules.eqRepS.toFormula)
    (hf : Rs Rules.prpFp.toFormula) :
    PR1Hyp D O1f O2f ∧
    FOEntails (Rs.add (FOex (RDF O1f))) (FOex (RDF O2f)) ∧
    FOEntails (Rs.add (FOsk (RDF O1f))) (FOex (RDF O2f)) ∧
    ¬ DEntails D O1f O2f :=
  ⟨hyp_f D hv, fo_entailed_f Rs hk he hf, sk_of_ex (fo_entailed_f Rs hk he hf),
    not_direct_entailed_f D⟩

/-- PR1 as stated is false, for the OWL 2 RL/RDF rules `RLTheory D` and both
readings of FO(RDF(O1)), for every datatype map in which "1" has a data
value. -/
theorem pr1_original_false (D : DatatypeMap) (hv : (D.value one).isSome) (rd : Reading) :
    ¬ PR1Original D rd := by
  intro h
  obtain ⟨hyp, hex, -, hnot⟩ :=
    pr1_fails_letter D hv (RLTheory D) (prpKey1_mem D) (eqRepS_mem D) (prpFp_mem D)
  exact hnot ((h O1f O2f hyp).2 (reading_of_ex hex rd))

/-! ## Example 2: PR1 is false for every rule set with prp-key and eq-rep-s -/

/-- O1s = { Declaration( Class( :C ) ) Declaration( DataProperty( :dp ) )
HasKey( :C () ( :dp ) ) ClassAssertion( :C :a ) ClassAssertion( :C :b )
ClassAssertion( :C _:x ) DataPropertyAssertion( :dp :a "1" )
DataPropertyAssertion( :dp _:x "1" ) DataPropertyAssertion( :dp _:x "2" )
DataPropertyAssertion( :dp :b "2" ) } -/
def O1s : Ontology := .ofAxioms
  [ .declaration (.cls C), .declaration (.dataProperty dp),
    .hasKey (.cls C) [] [dp],
    .classAssertion (.cls C) (.named a), .classAssertion (.cls C) (.named b),
    .classAssertion (.cls C) x,
    .dataPropertyAssertion dp (.named a) one, .dataPropertyAssertion dp x one,
    .dataPropertyAssertion dp x two, .dataPropertyAssertion dp (.named b) two ]

/-- O2s = { SameIndividual( :a :b ) } -/
def O2s : Ontology := .ofAxioms [.sameIndividual [.named a, .named b]]

theorem hyp_s (D : DatatypeMap) (h1 : (D.value one).isSome) (h2 : (D.value two).isSome) :
    PR1Hyp D O1s O2s := by
  have hdt : D.ndt V.xsdString = true := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h1
    exact D.ls_ndt _ _ _ hw
  refine ⟨by decide, by decide, ⟨?_, ?_⟩,
    ⟨fun _ h => absurd h (by simp [Ontology.lits, Ontology.ofAxioms, AnnAxiom.lits, Axiom.lits,
        Annotation.litsL, O2s]),
     fun _ h => absurd h (by simp [Ontology.datatypes, Ontology.axs, Ontology.ofAxioms,
        Axiom.datatypes, O2s])⟩,
    by decide, by decide, by decide, by decide, rfl, rfl⟩
  · intro lt hlt
    simp only [O1s, Ontology.ofAxioms, Ontology.lits, List.map, List.flatMap_cons,
      AnnAxiom.lits, Axiom.lits, ClassExpr.lits, Annotation.litsL, List.append_nil,
      List.flatMap_nil, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.cons_append] at hlt
    rcases hlt with rfl | rfl | rfl | rfl
    · exact h1
    · exact h1
    · exact h2
    · exact h2
  · intro DT hDT
    simp only [O1s, Ontology.ofAxioms, Ontology.datatypes, Ontology.axs, List.map,
      List.flatMap_cons, Axiom.datatypes, ClassExpr.datatypes, List.flatMap_nil,
      List.nil_append, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false,
      List.cons_append] at hDT
    rcases hDT with rfl | rfl | rfl | rfl <;> exact Or.inr (Or.inl hdt)

theorem derive_s (M : Structure) (β : BNode → M.D) (hG : M.GraphHolds β (RDF O1s))
    (hK : (Rules.prpKey 1).Holds M) (hE : Rules.eqRepS.Holds M) :
    M.T (r M a) (r M (.owl "sameAs")) (r M b) := by
  have h1 := hG ⟨.iri C, R.owl "hasKey", .bnode (.cell [0, 2] 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell [0, 2] 0), R.rdfFirst, .iri dp⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell [0, 2] 0), R.rdfRest, R.rdfNil⟩ (by decide)
  have ha := hG ⟨.iri a, R.rdfType, .iri C⟩ (by decide)
  have hb := hG ⟨.iri b, R.rdfType, .iri C⟩ (by decide)
  have hx := hG ⟨.bnode (.anon "x"), R.rdfType, .iri C⟩ (by decide)
  have ha1 := hG ⟨.iri a, .iri dp, .lit one⟩ (by decide)
  have hx1 := hG ⟨.bnode (.anon "x"), .iri dp, .lit one⟩ (by decide)
  have hx2 := hG ⟨.bnode (.anon "x"), .iri dp, .lit two⟩ (by decide)
  have hb2 := hG ⟨.iri b, .iri dp, .lit two⟩ (by decide)
  have hxa := prpKey1_apply hK _ _ _ _ _ _ h1 h2 h3 hx hx1 ha ha1
  have hxb := prpKey1_apply hK _ _ _ _ _ _ h1 h2 h3 hx hx2 hb hb2
  exact eqRepS_apply hE _ _ _ _ hxa hxb

theorem fo_entailed_s (Rs : Theory) (hk : Rs (Rules.prpKey 1).toFormula)
    (he : Rs Rules.eqRepS.toFormula) : FOEntails (Rs.add (FOex (RDF O1s))) (FOex (RDF O2s)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hab := derive_s M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he)))
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  have key : ∀ t ∈ RDF O2s,
      t = ⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩ ∨ t = ⟨.iri a, R.owl "sameAs", .iri b⟩ := by
    decide
  rcases key t ht with rfl | rfl
  · exact hβ _ (by decide)
  · exact hab

/-- Three objects: `a` and `b` named, `e` for `_:x`. -/
inductive W3 where
  | a | b | e
  deriving DecidableEq

def litVal (D : DatatypeMap) (lt : Literal) : D.Val ⊕ Unit :=
  match D.value lt with
  | some v => .inl v
  | none => .inr ()

/-- The countermodel: `a` has :dp value "1", `b` has "2", `e` has both; NAMED
= {a, b}. When "1" and "2" have different data values, no two distinct named
members of :C share a value. -/
def Iws (D : DatatypeMap) : Interp D where
  Obj := W3
  Extra := Unit
  obj_ne := ⟨.a⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun K _ => K = V.owlThing ∨ K = C
  op := fun P _ _ => P = V.owlTopObjectProperty
  dp := fun P o w => P = V.owlTopDataProperty ∨ (P = dp ∧
    ((o = .a ∧ w = litVal D one) ∨ (o = .b ∧ w = litVal D two) ∨
     (o = .e ∧ (w = litVal D one ∨ w = litVal D two))))
  ind := fun
    | .named i => if i = b then .b else .a
    | .anon _ => .e
  dtx := fun _ _ => True
  named := fun o => o ≠ .e
  named_ok := by intro i; simp only; split <;> simp
  cls_thing := fun _ => Or.inl rfl
  cls_nothing := by intro o h; simp [V.owlNothing, V.owlThing, C] at h
  op_top := fun _ _ => rfl
  op_bot := by intro _ _ h; simp [V.owlBottomObjectProperty, V.owlTopObjectProperty] at h
  dp_top := fun _ _ => Or.inl rfl
  dp_bot := by intro _ _ h; simp [V.owlBottomDataProperty, V.owlTopDataProperty, dp] at h
  litDefault := fun _ => .inr ()

theorem Iws_lit (D : DatatypeMap) (lt : Literal) : (Iws D).lit lt = litVal D lt := by
  unfold Interp.lit litVal
  cases D.value lt <;> rfl

theorem Iws_model (D : DatatypeMap) (hne : litVal D one ≠ litVal D two) : IsModel (Iws D) O1s := by
  refine ⟨fun _ => W3.e, ?_⟩
  intro ax hax
  simp only [O1s, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · intro u w _ hnu _ hnw _ hd
    have hd' := hd dp (by simp)
    obtain ⟨z, hu, hw⟩ := hd'
    simp only [Interp.reinterp, Iws, dp, V.owlTopDataProperty] at hu hw hnu hnw
    cases u <;> cases w <;> simp_all <;> rfl
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Iws, C]
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Iws, C]
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Iws, C]
  · show (Iws D).dp dp _ ((Iws D).lit one)
    rw [Iws_lit]; simp [Interp.reinterp, Iws, a, b]
  · show (Iws D).dp dp _ ((Iws D).lit one)
    rw [Iws_lit]; simp [Interp.reinterp, Iws, x]
  · show (Iws D).dp dp _ ((Iws D).lit two)
    rw [Iws_lit]; simp [Interp.reinterp, Iws, x]
  · show (Iws D).dp dp _ ((Iws D).lit two)
    rw [Iws_lit]; simp [Interp.reinterp, Iws, b]

theorem not_direct_entailed_s (D : DatatypeMap) (hne : litVal D one ≠ litVal D two) :
    ¬ DEntails D O1s O2s := by
  intro h
  obtain ⟨g, hg⟩ := h (Iws D) (Iws_model D hne)
  have := hg (.sameIndividual [.named a, .named b]) (by simp [O2s, Ontology.axs_ofAxioms])
  have h01 := this 0 1 (.named a) (.named b) rfl rfl
  simp [Interp.reinterp, Iws, a, b] at h01

/-- PR1 for a rule set `R`. -/
def PR1For (D : DatatypeMap) (R : Theory) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1Hyp D O1 O2 → PR1Conclusion D R rd O1 O2

/-- PR1 is false for every rule set containing prp-key and eq-rep-s, under
either reading, for every datatype map in which "1" and "2" have different
data values. -/
theorem pr1_false (D : DatatypeMap) (h1 : (D.value one).isSome) (h2 : (D.value two).isSome)
    (hne : litVal D one ≠ litVal D two) (Rs : Theory) (hk : Rs (Rules.prpKey 1).toFormula)
    (he : Rs Rules.eqRepS.toFormula) : ¬ PR1For D Rs .existential ∧ ¬ PR1For D Rs .skolem := by
  have hyp := hyp_s D h1 h2
  have hex := fo_entailed_s Rs hk he
  have hnot := not_direct_entailed_s D hne
  exact ⟨fun hp => hnot ((hp _ _ hyp).2 hex), fun hp => hnot ((hp _ _ hyp).2 (sk_of_ex hex))⟩

/-- `PR1Original` is `PR1For` at the OWL 2 RL/RDF rules. -/
theorem PR1Original_eq (D : DatatypeMap) (rd : Reading) :
    PR1Original D rd = PR1For D (RLTheory D) rd := rfl

/-! ## O2 of assertions only cannot be typed -/

theorem decls_nil_of_assertions {O : Ontology} (h : O.OnlyPR1Assertions) : O.decls = [] := by
  unfold Ontology.decls Ontology.axs
  apply List.eq_nil_iff_forall_not_mem.2
  intro u hu
  obtain ⟨ax, hax, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hax
  have := (h a ha).2
  cases hc : a.ax <;> simp_all [Axiom.isPR1Assertion]

/-- PR1's third hypothesis and the OWL 2 DL typing constraints exclude each
other as soon as O2 contains a class or property assertion whose class or
property is not built in: such an O2 uses the entity, the typing constraints
require it to be declared in O2 or in Table 5, and an O2 of assertions
declares nothing. -/
theorem only_assertions_untyped {O : Ontology} (h : O.OnlyPR1Assertions) {u : Use}
    (hu : u ∈ O.axiomUses) (hk : u.2 ≠ .individual) (hb : u ∉ builtinDecls) : ¬ O.Typing := by
  intro ht
  have := List.all_eq_true.1 ht.1 u hu
  simp only [Bool.or_eq_true, beq_iff_eq, Ontology.declared, decls_nil_of_assertions h,
    List.contains_nil, Bool.false_or] at this
  rcases this with h1 | h1
  · exact hk h1
  · exact hb (List.contains_iff_mem.1 h1)

end Port
end Full
end OwlRlPr1
