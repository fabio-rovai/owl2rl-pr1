import OwlRlPr1.Fragment.Direct
import OwlRlPr1.Fragment.FO

/-!
# Theorem PR1 fails: two counterexamples

Theorem PR1 (Profiles §4.3) says that, under its hypotheses, O1 entails O2
under the Direct Semantics "if and only if FO(RDF(O1)) ∪ R entails
FO(RDF(O2)) under the standard first-order semantics". Both counterexamples
below break the "if" direction: the rules derive an assertion about named
individuals that the Direct Semantics does not entail.

The mechanism is the same in both. Table 9 makes a key apply only to elements
of NAMED, and an anonymous individual need not denote one. The rule prp-key
has no such guard: in RDF(O1) the anonymous individual `_:x` is a blank node,
the rule matches it like any other term, and derives
`T(_:x, owl:sameAs, :a)`; eq-rep-s then moves `_:x`'s other triples onto `:a`.

* Example 1 (`O1`, `O2`): O2 = `ObjectPropertyAssertion( :op :a :b )`.
  PR1's third hypothesis allows only assertions in O2, and the OWL 2 DL
  typing constraints (Structural Spec §5.8.1) require `:op` to be declared in
  O2's axiom closure, so this O2 cannot meet both (`only_assertions_untyped`).
  Read either way it still refutes PR1: as stated (`pr1_fails`, O2 untyped),
  or with the declaration added to O2 (`pr1_fails_declared`, O2 typed but no
  longer assertions only).
* Example 2 (`O1s`, `O2s`): O2 = `SameIndividual( :a :b )`, rules prp-key and
  eq-rep-s. Meets every hypothesis to the letter (`pr1_fails_strict`).
* Example 3 (`O1f`, `O2f`): O2 = `SameIndividual( :c :d )`, rules prp-key,
  eq-rep-s and prp-fp. Also meets every hypothesis to the letter
  (`pr1_fails_letter`).

In examples 2 and 3, O2 is a `SameIndividual` assertion on named
individuals, and "An IRI I can be used as an individual in O even if I is not
declared as an individual in O" (§5.8.1), so O2 is an OWL 2 DL and OWL 2 RL
ontology whose only axiom is a PR1 assertion. O1 declares every class and
property it uses. No reading of the typing constraints rescues PR1.

Prior art. This is an independent reproduction, not a discovery. The same
defect is published as PROF-2 in Robert Hoehndorf's
bio-ontology-research-group/lean-semantic-web (commit 061a7181d1,
10 December 2026), with a witness whose O2 is a `ClassAssertion` (so it has
the typing issue of example 1). The OWL Working Group discussed in April 2009
that the RL rule for `owl:hasKey` fires on blank nodes, in the context of the
RDF-Based Semantics (public-owl-wg 2009Apr/0096 and 0099), and in September
2011 Boris Motik confirmed on public-owl-comments that under the Direct
Semantics "keys don't take into account blank nodes" (2011Sep/0001-0003).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Counterexample

/-! ## Example 1 -/

/-- O1 = { Declaration( Class( :C ) ) Declaration( DataProperty( :dp ) )
Declaration( ObjectProperty( :op ) ) Declaration( NamedIndividual( :a ) )
Declaration( NamedIndividual( :b ) ) HasKey( :C () ( :dp ) )
ClassAssertion( :C :a ) ClassAssertion( :C _:x )
DataPropertyAssertion( :dp :a "1" ) DataPropertyAssertion( :dp _:x "1" )
ObjectPropertyAssertion( :op _:x :b ) } -/
def O1 : Ontology :=
  [ .declClass .C, .declDataProperty .dp, .declObjectProperty .op,
    .declNamedIndividual .a, .declNamedIndividual .b,
    .hasKey .C [] [.dp],
    .classAssertion .C (.named .a),
    .classAssertion .C (.anon .x),
    .dataPropertyAssertion .dp (.named .a) .one,
    .dataPropertyAssertion .dp (.anon .x) .one,
    .objectPropertyAssertion .op (.anon .x) (.named .b) ]

/-- O2 = { ObjectPropertyAssertion( :op :a :b ) } -/
def O2 : Ontology := [.objectPropertyAssertion .op (.named .a) (.named .b)]

/-- The hypotheses of PR1, checked by evaluation. -/
theorem hyp : PR1Hyp O1 O2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- O1 meets the OWL 2 DL typing constraints; O2 cannot, since its only axiom
is an assertion and `:op` is undeclared in it. -/
theorem typing : TypingConstraints O1 ∧ ¬ TypingConstraints O2 := by decide

/-- Three objects: `a` and `b` are named, `e` is what `_:x` denotes. -/
inductive W where
  | a | b | e
  deriving DecidableEq, Repr

/-- The countermodel. NAMED = {a, b}; `_:x` will be sent to `e`, which is in
`:C`, has `:dp` value "1" like `:a`, and is the only `:op`-predecessor of `b`.
Every other named individual denotes `a`. -/
def Iw : Interp where
  Obj := W
  Dat := Lit
  cls := fun c o => c = .C ∧ (o = .a ∨ o = .e)
  op := fun p o o' => p = .op ∧ o = .e ∧ o' = .b
  dp := fun p o v => p = .dp ∧ (o = .a ∨ o = .e) ∧ v = .one
  ind := fun
    | .named .b => .b
    | .named _ => .a
    | .anon _ => .e
  lit := id
  named := fun o => o = .a ∨ o = .b
  named_ok := by
    intro i
    cases i <;> simp

/-- NAMED is exactly the set of elements that interpret named individuals, so
the countermodel also works if NAMED is read as that set rather than as any
superset of it. -/
theorem Iw_named_exact (o : W) : Iw.named o ↔ ∃ i, Iw.ind (.named i) = o := by
  cases o
  · exact ⟨fun _ => ⟨.a, rfl⟩, fun _ => Or.inl rfl⟩
  · exact ⟨fun _ => ⟨.b, rfl⟩, fun _ => Or.inr rfl⟩
  · constructor
    · intro h; simp [Iw] at h
    · rintro ⟨i, hi⟩
      cases i <;> simp [Iw] at hi

theorem Iw_model : IsModel Iw O1 := by
  refine ⟨fun _ => W.e, ?_⟩
  intro ax hax
  simp only [O1, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Interp.sat, Interp.reinterp, Iw]
  -- the key: both elements are in :C ∩ NAMED = {a}
  intro x y hx hnx hy hny _
  cases x <;> cases y <;> simp_all

/-- O1 is consistent, so the non-entailment below is not vacuous. -/
theorem O1_consistent : Consistent O1 := ⟨Iw, Iw_model⟩

/-- O1 does not entail O2 under the Direct Semantics. -/
theorem not_direct_entailed : ¬ DEntails O1 O2 := by
  intro h
  obtain ⟨f, hf⟩ := h Iw Iw_model
  have := hf _ (List.mem_singleton_self _)
  simp [Interp.sat, Interp.reinterp, Iw] at this

/-- The derivation, in any structure that satisfies the triples of RDF(O1)
under some assignment `β` to its blank nodes and satisfies the two rules:
prp-key with ?x := _:x, ?y := :a, ?p1 := :dp, ?z1 := "1" gives
`T(_:x, owl:sameAs, :a)`, and eq-rep-s on `T(_:x, :op, :b)` gives
`T(:a, :op, :b)`. -/
theorem derive (M : Structure) (β : BNode → M.D) (hG : M.GraphHolds β (RDF O1))
    (hK : (prpKey 1).Holds M) (hE : eqRepS.Holds M) :
    M.T (M.const (.iri .a)) (M.const (.iri .op)) (M.const (.iri .b)) := by
  have h1 := hG ⟨.iri .C, .rsv .owlHasKey, .bnode (.cell 5 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell 5 0), .rsv .rdfFirst, .iri .dp⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell 5 0), .rsv .rdfRest, .rsv .rdfNil⟩ (by decide)
  have h4 := hG ⟨.iri .a, .rsv .rdfType, .iri .C⟩ (by decide)
  have h5 := hG ⟨.bnode (.anon .x), .rsv .rdfType, .iri .C⟩ (by decide)
  have h6 := hG ⟨.iri .a, .iri .dp, .lit .one⟩ (by decide)
  have h7 := hG ⟨.bnode (.anon .x), .iri .dp, .lit .one⟩ (by decide)
  have h8 := hG ⟨.bnode (.anon .x), .iri .op, .iri .b⟩ (by decide)
  have hsame := prpKey_one_apply M hK (M.const (.iri .C)) (β (.cell 5 0))
    (M.const (.iri .dp)) (β (.anon .x)) (M.const (.lit .one)) (M.const (.iri .a))
    h1 h2 h3 h5 h7 h4 h6
  exact eqRepS_apply M hE _ _ _ _ hsame h8

/-- The rule set the derivation needs: R' = { prp-key (one property), eq-rep-s }. -/
def R' : Theory := Theory.ofList [(prpKey 1).toFormula, eqRepS.toFormula]

/-- FO(RDF(O1)) ∪ R ⊨ FO(RDF(O2)), existential reading of blank nodes, for
every rule set R that contains prp-key and eq-rep-s. -/
theorem fo_entailed_of (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hK := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk))
  have hE := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he))
  have hab := derive M β hβ hK hE
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  simp only [RDF, O2, axiomsRDF, Axiom.toRDF, Individual.node, List.cons_append,
    List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact hβ _ (by decide)
  · exact hab

/-- The same with R = R'. -/
theorem fo_entailed : FOEntails (R'.add (FOex (RDF O1))) (FOex (RDF O2)) :=
  fo_entailed_of R' (by simp [R', Theory.ofList]) (by simp [R', Theory.ofList])

/-- Monotonicity in the rules: the entailment survives every superset of R',
in particular the full set of OWL 2 RL/RDF rules. -/
theorem fo_entailed_superset (R : Theory) (hsub : ∀ φ, R' φ → R φ) :
    FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2)) :=
  fo_entailed.mono fun φ hφ => by
    rcases hφ with rfl | hφ
    · exact Or.inl rfl
    · exact Or.inr (hsub φ hφ)

/-- Skolem reading: blank nodes of the premise graph are constants. -/
theorem fo_entailed_sk_of (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOsk (RDF O1))) (FOex (RDF O2)) :=
  (fo_entailed_of R hk he).strengthen FOsk_imp_FOex

/-- Free-variable reading: blank nodes of the premise graph are free variables. -/
theorem fo_entailed_free_of (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOfree (RDF O1))) (FOex (RDF O2)) :=
  (fo_entailed_of R hk he).strengthen FOfree_imp_FOex

/-- The ground atom `T(:a, :op, :b)` itself is entailed (without the header
conjunct of FO(RDF(O2))). -/
theorem fo_entailed_atom (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOex (RDF O1)))
      (.atom (.const (.iri .a)) (.const (.iri .op)) (.const (.iri .b))) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  exact derive M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he)))

/-! ## Example 2: O2 = SameIndividual( :a :b ) -/

/-- O1s = { Declaration( Class( :C ) ) Declaration( DataProperty( :dp ) )
Declaration( NamedIndividual( :a ) ) Declaration( NamedIndividual( :b ) )
HasKey( :C () ( :dp ) ) ClassAssertion( :C :a ) ClassAssertion( :C :b )
ClassAssertion( :C _:x ) DataPropertyAssertion( :dp :a "1" )
DataPropertyAssertion( :dp _:x "1" ) DataPropertyAssertion( :dp _:x "2" )
DataPropertyAssertion( :dp :b "2" ) } -/
def O1s : Ontology :=
  [ .declClass .C, .declDataProperty .dp,
    .declNamedIndividual .a, .declNamedIndividual .b,
    .hasKey .C [] [.dp],
    .classAssertion .C (.named .a),
    .classAssertion .C (.named .b),
    .classAssertion .C (.anon .x),
    .dataPropertyAssertion .dp (.named .a) .one,
    .dataPropertyAssertion .dp (.anon .x) .one,
    .dataPropertyAssertion .dp (.anon .x) .two,
    .dataPropertyAssertion .dp (.named .b) .two ]

/-- O2s = { SameIndividual( :a :b ) } -/
def O2s : Ontology := [.sameIndividual [.named .a, .named .b]]

/-- Every hypothesis of PR1, with O2s an OWL 2 RL ontology in the full sense
(typing constraints included: it uses no class or property). -/
theorem hyp_s : PR1HypStrict O1s O2s :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

/-- The countermodel: NAMED = {a, b}, `_:x` ↦ `e`; `a` has :dp value "1", `b`
has "2", `e` has both. No two distinct named members of :C share a value. -/
def Iws : Interp where
  Obj := W
  Dat := Lit
  cls := fun c _ => c = .C
  op := fun _ _ _ => False
  dp := fun p o v => p = .dp ∧
    ((o = .a ∧ v = .one) ∨ (o = .b ∧ v = .two) ∨ (o = .e ∧ (v = .one ∨ v = .two)))
  ind := fun
    | .named .b => .b
    | .named _ => .a
    | .anon _ => .e
  lit := id
  named := fun o => o = .a ∨ o = .b
  named_ok := by
    intro i
    cases i <;> simp

/-- As for example 1, NAMED is exactly the image of the named individuals. -/
theorem Iws_named_exact (o : W) : Iws.named o ↔ ∃ i, Iws.ind (.named i) = o := by
  cases o
  · exact ⟨fun _ => ⟨.a, rfl⟩, fun _ => Or.inl rfl⟩
  · exact ⟨fun _ => ⟨.b, rfl⟩, fun _ => Or.inr rfl⟩
  · constructor
    · intro h; simp [Iws] at h
    · rintro ⟨i, hi⟩
      cases i <;> simp [Iws] at hi

theorem Iws_model : IsModel Iws O1s := by
  refine ⟨fun _ => W.e, ?_⟩
  intro ax hax
  simp only [O1s, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Interp.sat, Interp.reinterp, Iws]
  intro x y hnx hny w hxw hyw
  cases x <;> cases y <;> simp_all

theorem O1s_consistent : Consistent O1s := ⟨Iws, Iws_model⟩

theorem not_direct_entailed_s : ¬ DEntails O1s O2s := by
  intro h
  obtain ⟨f, hf⟩ := h Iws Iws_model
  have := hf _ (List.mem_singleton_self _)
  simp [Interp.sat, Interp.reinterp, Iws] at this

/-- prp-key twice (`_:x` against `:a` on "1", `_:x` against `:b` on "2"),
then eq-rep-s with ?p := owl:sameAs. -/
theorem derive_s (M : Structure) (β : BNode → M.D) (hG : M.GraphHolds β (RDF O1s))
    (hK : (prpKey 1).Holds M) (hE : eqRepS.Holds M) :
    M.T (M.const (.iri .a)) (M.r .owlSameAs) (M.const (.iri .b)) := by
  have h1 := hG ⟨.iri .C, .rsv .owlHasKey, .bnode (.cell 4 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell 4 0), .rsv .rdfFirst, .iri .dp⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell 4 0), .rsv .rdfRest, .rsv .rdfNil⟩ (by decide)
  have ha := hG ⟨.iri .a, .rsv .rdfType, .iri .C⟩ (by decide)
  have hb := hG ⟨.iri .b, .rsv .rdfType, .iri .C⟩ (by decide)
  have hx := hG ⟨.bnode (.anon .x), .rsv .rdfType, .iri .C⟩ (by decide)
  have ha1 := hG ⟨.iri .a, .iri .dp, .lit .one⟩ (by decide)
  have hx1 := hG ⟨.bnode (.anon .x), .iri .dp, .lit .one⟩ (by decide)
  have hx2 := hG ⟨.bnode (.anon .x), .iri .dp, .lit .two⟩ (by decide)
  have hb2 := hG ⟨.iri .b, .iri .dp, .lit .two⟩ (by decide)
  have hxa := prpKey_one_apply M hK (M.const (.iri .C)) (β (.cell 4 0))
    (M.const (.iri .dp)) (β (.anon .x)) (M.const (.lit .one)) (M.const (.iri .a))
    h1 h2 h3 hx hx1 ha ha1
  have hxb := prpKey_one_apply M hK (M.const (.iri .C)) (β (.cell 4 0))
    (M.const (.iri .dp)) (β (.anon .x)) (M.const (.lit .two)) (M.const (.iri .b))
    h1 h2 h3 hx hx2 hb hb2
  exact eqRepS_apply M hE _ _ _ _ hxa hxb

theorem fo_entailed_s_of (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOex (RDF O1s))) (FOex (RDF O2s)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hab := derive_s M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he)))
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  simp only [RDF, O2s, axiomsRDF, Axiom.toRDF, sameChain, Individual.node, List.cons_append,
    List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact hβ _ (by decide)
  · exact hab

/-! ## Example 3: O2 = SameIndividual( :c :d ), with prp-fp -/

/-- O1f = { Declaration( Class( :C ) ) Declaration( DataProperty( :dp ) )
Declaration( ObjectProperty( :f ) ) HasKey( :C () ( :dp ) )
ClassAssertion( :C :a ) ClassAssertion( :C _:x )
DataPropertyAssertion( :dp :a "1" ) DataPropertyAssertion( :dp _:x "1" )
FunctionalObjectProperty( :f ) ObjectPropertyAssertion( :f _:x :c )
ObjectPropertyAssertion( :f :a :d ) } -/
def O1f : Ontology :=
  [ .declClass .C, .declDataProperty .dp, .declObjectProperty .f,
    .hasKey .C [] [.dp],
    .classAssertion .C (.named .a),
    .classAssertion .C (.anon .x),
    .dataPropertyAssertion .dp (.named .a) .one,
    .dataPropertyAssertion .dp (.anon .x) .one,
    .functionalObjectProperty .f,
    .objectPropertyAssertion .f (.anon .x) (.named .c),
    .objectPropertyAssertion .f (.named .a) (.named .d) ]

/-- O2f = { SameIndividual( :c :d ) } -/
def O2f : Ontology := [.sameIndividual [.named .c, .named .d]]

/-- Every hypothesis of PR1 to the letter: O1f is an OWL 2 RL ontology that
declares each class and property it uses and has no annotation axiom; O2f's
only axiom is `SameIndividual` on named individuals, needs no declaration, and
so is an OWL 2 RL ontology too; neither puns. -/
theorem hyp_f : PR1HypStrict O1f O2f :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

/-- Four objects: `a`, `c`, `d` named, `e` for `_:x`. -/
inductive W4 where
  | a | c | d | e
  deriving DecidableEq, Repr

/-- The countermodel: NAMED = {a, c, d}, `_:x` ↦ `e`; `:f` = {(e, c), (a, d)}
is functional; `e` shares :C and the :dp value "1" with `a`, but is not in
NAMED, so the key does not identify them, and `c ≠ d`. -/
def Iwf : Interp where
  Obj := W4
  Dat := Lit
  cls := fun c o => c = .C ∧ (o = .a ∨ o = .e)
  op := fun p o o' => p = .f ∧ ((o = .e ∧ o' = .c) ∨ (o = .a ∧ o' = .d))
  dp := fun p o v => p = .dp ∧ (o = .a ∨ o = .e) ∧ v = .one
  ind := fun
    | .named .c => .c
    | .named .d => .d
    | .named _ => .a
    | .anon _ => .e
  lit := id
  named := fun o => o = .a ∨ o = .c ∨ o = .d
  named_ok := by
    intro i
    cases i <;> simp

theorem Iwf_named_exact (o : W4) : Iwf.named o ↔ ∃ i, Iwf.ind (.named i) = o := by
  cases o
  · exact ⟨fun _ => ⟨.a, rfl⟩, fun _ => Or.inl rfl⟩
  · exact ⟨fun _ => ⟨.c, rfl⟩, fun _ => Or.inr (Or.inl rfl)⟩
  · exact ⟨fun _ => ⟨.d, rfl⟩, fun _ => Or.inr (Or.inr rfl)⟩
  · constructor
    · intro h; simp [Iwf] at h
    · rintro ⟨i, hi⟩
      cases i <;> simp [Iwf] at hi

theorem Iwf_model : IsModel Iwf O1f := by
  refine ⟨fun _ => W4.e, ?_⟩
  intro ax hax
  simp only [O1f, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Interp.sat, Interp.reinterp, Iwf]
  · intro x y hx hnx hy hny _
    cases x <;> cases y <;> simp_all
  · intro x y₁ y₂ h1 h2
    cases x <;> cases y₁ <;> cases y₂ <;> simp_all

theorem O1f_consistent : Consistent O1f := ⟨Iwf, Iwf_model⟩

theorem not_direct_entailed_f : ¬ DEntails O1f O2f := by
  intro h
  obtain ⟨f, hf⟩ := h Iwf Iwf_model
  have := hf _ (List.mem_singleton_self _)
  simp [Interp.sat, Interp.reinterp, Iwf] at this

/-- prp-key gives `T(_:x, owl:sameAs, :a)`, eq-rep-s gives `T(:a, :f, :c)`,
prp-fp with `T(:a, :f, :d)` gives `T(:c, owl:sameAs, :d)`. -/
theorem derive_f (M : Structure) (β : BNode → M.D) (hG : M.GraphHolds β (RDF O1f))
    (hK : (prpKey 1).Holds M) (hE : eqRepS.Holds M) (hF : prpFp.Holds M) :
    M.T (M.const (.iri .c)) (M.r .owlSameAs) (M.const (.iri .d)) := by
  have h1 := hG ⟨.iri .C, .rsv .owlHasKey, .bnode (.cell 3 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell 3 0), .rsv .rdfFirst, .iri .dp⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell 3 0), .rsv .rdfRest, .rsv .rdfNil⟩ (by decide)
  have ha := hG ⟨.iri .a, .rsv .rdfType, .iri .C⟩ (by decide)
  have hx := hG ⟨.bnode (.anon .x), .rsv .rdfType, .iri .C⟩ (by decide)
  have ha1 := hG ⟨.iri .a, .iri .dp, .lit .one⟩ (by decide)
  have hx1 := hG ⟨.bnode (.anon .x), .iri .dp, .lit .one⟩ (by decide)
  have hfp := hG ⟨.iri .f, .rsv .rdfType, .rsv .owlFunctionalProperty⟩ (by decide)
  have hxc := hG ⟨.bnode (.anon .x), .iri .f, .iri .c⟩ (by decide)
  have had := hG ⟨.iri .a, .iri .f, .iri .d⟩ (by decide)
  have hxa := prpKey_one_apply M hK (M.const (.iri .C)) (β (.cell 3 0))
    (M.const (.iri .dp)) (β (.anon .x)) (M.const (.lit .one)) (M.const (.iri .a))
    h1 h2 h3 hx hx1 ha ha1
  have hac := eqRepS_apply M hE _ _ _ _ hxa hxc
  exact prpFp_apply M hF _ _ _ _ hfp hac had

theorem fo_entailed_f_of (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula)
    (hf : R prpFp.toFormula) :
    FOEntails (R.add (FOex (RDF O1f))) (FOex (RDF O2f)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hcd := derive_f M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hf)))
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  simp only [RDF, O2f, axiomsRDF, Axiom.toRDF, sameChain, Individual.node, List.cons_append,
    List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact hβ _ (by decide)
  · exact hcd

/-! ## The typing constraints and O2 -/

theorem decls_nil_of_assertions {O : Ontology} (h : OnlyPR1Assertions O) : O.decls = [] := by
  unfold Ontology.decls
  apply List.eq_nil_iff_forall_not_mem.2
  intro u hu
  obtain ⟨ax, hax, hu⟩ := List.mem_flatMap.1 hu
  have := h ax hax
  cases ax <;> simp [Axiom.isPR1Assertion, Axiom.decls] at this hu

/-- PR1's third hypothesis and the OWL 2 DL typing constraints exclude each
other as soon as O2 contains a class or property assertion: such an O2 uses a
class or property, the typing constraints require it to be declared in O2, and
an O2 of assertions declares nothing. Only `SameIndividual` assertions (on
individuals, which need no declaration) satisfy both. -/
theorem only_assertions_untyped {O : Ontology} (h : OnlyPR1Assertions O)
    {u : IRI × Kind} (hu : u ∈ O.uses) (hk : u.2 ≠ .individual) : ¬ TypingConstraints O := by
  intro ht
  have := ht u hu hk
  rw [decls_nil_of_assertions h] at this
  simp at this

/-- Example 1's O2 with the declaration of `:op` added: it now meets the
typing constraints, and is no longer made of assertions only. -/
def O2d : Ontology :=
  [.declObjectProperty .op, .objectPropertyAssertion .op (.named .a) (.named .b)]

theorem O2d_typed : TypingConstraints O2d ∧ ¬ OnlyPR1Assertions O2d := by decide

theorem not_direct_entailed_d : ¬ DEntails O1 O2d := by
  intro h
  obtain ⟨f, hf⟩ := h Iw Iw_model
  have := hf (.objectPropertyAssertion .op (.named .a) (.named .b)) (by simp [O2d])
  simp [Interp.sat, Interp.reinterp, Iw] at this

theorem fo_entailed_d_of (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2d)) := by
  intro M ρ hΓ
  obtain ⟨β, hβ⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hab := derive M β hβ ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk)))
    ((Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he)))
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  simp only [RDF, O2d, axiomsRDF, Axiom.toRDF, Individual.node, List.cons_append,
    List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hβ _ (by decide)
  · exact hβ _ (by decide)
  · exact hab

/-! ## PR1, refuted -/

/-- Example 1: PR1's hypotheses hold (O2 read as `InRLUntyped`), the rules
entail FO(RDF(O2)) under the existential and the Skolem reading, and the
Direct Semantics does not entail O2. `R` is any rule set containing prp-key
and eq-rep-s, so in particular the OWL 2 RL/RDF rules. -/
theorem pr1_fails (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    PR1Hyp O1 O2 ∧
    FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2)) ∧
    FOEntails (R.add (FOsk (RDF O1))) (FOex (RDF O2)) ∧
    ¬ DEntails O1 O2 :=
  ⟨hyp, fo_entailed_of R hk he, fo_entailed_sk_of R hk he, not_direct_entailed⟩

/-- Example 2, with every hypothesis of PR1 including the typing constraints
for O2; it needs only prp-key and eq-rep-s. -/
theorem pr1_fails_strict (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    PR1HypStrict O1s O2s ∧
    FOEntails (R.add (FOex (RDF O1s))) (FOex (RDF O2s)) ∧
    FOEntails (R.add (FOsk (RDF O1s))) (FOex (RDF O2s)) ∧
    ¬ DEntails O1s O2s :=
  ⟨hyp_s, fo_entailed_s_of R hk he, (fo_entailed_s_of R hk he).strengthen FOsk_imp_FOex,
    not_direct_entailed_s⟩

/-- Example 3, the witness that meets PR1's hypotheses to the letter: O2f
is `SameIndividual( :c :d )` on named individuals, so it needs no declaration
and is an OWL 2 RL ontology whose only axiom is a PR1 assertion, and O1f
declares every class and property it uses. Any rule set containing prp-key,
eq-rep-s and prp-fp, in particular the OWL 2 RL/RDF rules, entails
FO(RDF(O2f)) under the existential and the Skolem reading; the Direct
Semantics does not. -/
theorem pr1_fails_letter (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula)
    (hf : R prpFp.toFormula) :
    PR1HypStrict O1f O2f ∧
    FOEntails (R.add (FOex (RDF O1f))) (FOex (RDF O2f)) ∧
    FOEntails (R.add (FOsk (RDF O1f))) (FOex (RDF O2f)) ∧
    ¬ DEntails O1f O2f :=
  ⟨hyp_f, fo_entailed_f_of R hk he hf, (fo_entailed_f_of R hk he hf).strengthen FOsk_imp_FOex,
    not_direct_entailed_f⟩

/-- Example 1 with O2 typed: `O2d` declares `:op`, so it meets the typing
constraints, and the rules still entail what the Direct Semantics does not. -/
theorem pr1_fails_declared (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    TypingConstraints O2d ∧
    FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2d)) ∧
    ¬ DEntails O1 O2d :=
  ⟨O2d_typed.1, fo_entailed_d_of R hk he, not_direct_entailed_d⟩

/-- The statement of PR1, for a rule set `R`, under the existential reading. -/
def PR1Statement (R : Theory) : Prop :=
  ∀ O1 O2 : Ontology, PR1HypStrict O1 O2 →
    (DEntails O1 O2 ↔ FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2)))

/-- The same under the Skolem reading. -/
def PR1StatementSk (R : Theory) : Prop :=
  ∀ O1 O2 : Ontology, PR1HypStrict O1 O2 →
    (DEntails O1 O2 ↔ FOEntails (R.add (FOsk (RDF O1))) (FOex (RDF O2)))

/-- PR1 is false for every rule set containing prp-key and eq-rep-s, under
either reading, even with the strict hypotheses. -/
theorem pr1_false (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    ¬ PR1Statement R ∧ ¬ PR1StatementSk R := by
  obtain ⟨h, hex, hsk, hnot⟩ := pr1_fails_strict R hk he
  exact ⟨fun hp => hnot ((hp _ _ h).2 hex), fun hp => hnot ((hp _ _ h).2 hsk)⟩

end Counterexample
end OwlRlPr1
