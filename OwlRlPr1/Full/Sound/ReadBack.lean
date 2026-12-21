import OwlRlPr1.Full.Sound.Axioms

/-!
# Reading O2 back from the structure

If the triples of RDF(O2) hold in the structure, then J satisfies O2. O2 is
made of unannotated PR1 assertions on named individuals and of the
declarations they need (repairs (c) and (d)). The declarations carry the
argument for properties and reserved classes: O2 is an OWL 2 RL ontology,
so every class and property its assertions use is declared, and the
declaration triple can hold in the structure only for a property of O1 of
the declared kind, or for a class that is not one of the reserved classes
the structure reads syntactically.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Sound

variable {c : Ctx}

open Dom

theorem axiomsRDF_sub : ∀ (j : Nat) (l : List AnnAxiom) (k : Nat) (a : AnnAxiom), l[k]? = some a →
    ∀ t ∈ a.toRDF (j + k), t ∈ axiomsRDF j l
  | _, [], _, _, h, _, _ => by simp at h
  | j, a' :: l, 0, a, h, t, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [axiomsRDF, List.mem_append]
    exact Or.inl (by simpa using ht)
  | j, a' :: l, k + 1, a, h, t, ht => by
    simp only [List.getElem?_cons_succ] at h
    simp only [axiomsRDF, List.mem_append]
    exact Or.inr (axiomsRDF_sub (j + 1) l k a h t (by rwa [show j + 1 + k = j + (k + 1) by omega]))

/-- The main triples of an unannotated axiom of O are in RDF(O). -/
theorem mains_mem {O : Ontology} {a : AnnAxiom} (ha : a ∈ O.axioms) (hn : a.anns = []) :
    ∃ k, ∀ t ∈ (a.ax.toRDF k).mains, t ∈ RDF O := by
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 ha
  refine ⟨k, fun t ht => List.mem_append_right _ (axiomsRDF_sub 0 O.axioms k a ?_ t ?_)⟩
  · rw [List.getElem?_eq_getElem hk, hka]
  · rw [Nat.zero_add]
    obtain ⟨anns, ax⟩ := a
    simp only at hn; subst hn
    exact List.mem_append_left _ ht

theorem chainPairs_mem {p : Node} : ∀ (ns : List Node) (i : Nat) (a b : Node),
    ns[i]? = some a → ns[i + 1]? = some b → ⟨a, p, b⟩ ∈ chainPairs p ns
  | [], _, _, _, h, _ => by simp at h
  | [_], _, _, _, _, h' => by simp at h'
  | x :: y :: rest, 0, a, b, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst ha hb; simp [chainPairs]
  | x :: y :: rest, i + 1, a, b, ha, hb => by
    simp only [chainPairs, List.mem_cons]
    exact Or.inr (chainPairs_mem (y :: rest) i a b (by simpa using ha) (by simpa using hb))

theorem chain_eq {α β : Type} {f : α → β} {l : List α}
    (h : ∀ (i : Nat) a b, l[i]? = some a → l[i + 1]? = some b → f a = f b) :
    ∀ (j k : Nat) a b, l[j]? = some a → l[k]? = some b → f a = f b := by
  have h0 : ∀ (j : Nat) a x, l[0]? = some x → l[j]? = some a → f a = f x := by
    intro j
    induction j with
    | zero => intro a x hx ha; rw [hx] at ha; cases ha; rfl
    | succ j ih =>
      intro a x hx ha
      obtain ⟨b, hb⟩ : ∃ b, l[j]? = some b := by
        have : j < l.length := by
          have := (List.getElem?_eq_some_iff.1 ha).1; omega
        exact ⟨_, List.getElem?_eq_getElem this⟩
      rw [← ih b x hx hb, h j b a hb ha]
  intro j k a b ha hb
  obtain ⟨x, hx⟩ : ∃ x, l[0]? = some x := by
    have : 0 < l.length := by have := (List.getElem?_eq_some_iff.1 ha).1; omega
    exact ⟨_, List.getElem?_eq_getElem this⟩
  rw [h0 j a x hx ha, h0 k b x hx hb]

theorem valIRI_obj {i : IRI} {x : Ob c} (h : valIRI c i = .obj x) : x.1 = c.J.ind (.named i) := by
  rcases valIRI_cases (c := c) i with hv | ⟨-, hv⟩ <;> rw [hv] at h
  · cases h
  · simp only [Dom.obj.injEq] at h; rw [← h]

theorem decl_of_use {O : Ontology} (ht : O.Typing) {i : IRI} {k : Kind} (hu : (i, k) ∈ O.axiomUses)
    (hk : k ≠ .individual) : (i, k) ∈ builtinDecls ∨ ∃ e : Entity, e.use = (i, k) ∧ Axiom.declaration e ∈ O.axs := by
  have := List.all_eq_true.1 ht.1 _ hu
  simp only [Bool.or_eq_true, beq_iff_eq, Ontology.declared, List.contains_iff_mem] at this
  rcases this with h | h | h
  · exact absurd h hk
  · right
    simp only [Ontology.decls, List.mem_flatMap] at h
    obtain ⟨ax, hax, hm⟩ := h
    cases ax with
    | declaration e => simp at hm; exact ⟨e, hm.symm, hax⟩
    | _ => simp at hm
  · exact Or.inl h

/-- The hypotheses on O2. -/
structure RHyp (c : Ctx) (O2 : Ontology) : Prop where
  rl : O2.InRL
  rep : O2.RepairedO2
  map : O2.OverMap c.D

/-- A triple of RDF(O2) without blank nodes holds in the structure. -/
def Holds2 (c : Ctx) (O2 : Ontology) : Prop :=
  ∀ t ∈ RDF O2, ∀ s p o, t = ⟨.iri s, .iri p, o⟩ → (∀ b, o ≠ .bnode b) →
    Tm c (valIRI c s) (valIRI c p) (cst c (fun _ => .junk) o)

theorem cst_nob {β₁ β₂ : BNode → E c} {n : Node} (h : ∀ b, n ≠ .bnode b) : cst c β₁ n = cst c β₂ n := by
  cases n with
  | bnode b => exact absurd rfl (h b)
  | _ => rfl

theorem holds2_of {β' β₂ : BNode → E c} {O2 : Ontology} (hG : (model c β').GraphHolds β₂ (RDF O2)) :
    Holds2 c O2 := by
  intro t ht s p o he ho
  have := hG t ht
  subst he
  have hv : (model c β').nodeVal β₂ o = cst c (fun _ => .junk) o := by
    cases o with
    | bnode b => exact absurd rfl (ho b)
    | _ => rfl
  rw [hv] at this; exact this

/-- A declared class triple of O2 rules out the reserved classes of `mk`. -/
theorem class_ok {O2 : Ontology} (hr : RHyp c O2) (h2 : Holds2 c O2) {C : IRI}
    (hu : (C, Kind.cls) ∈ O2.axiomUses) : mk C = .none := by
  rcases decl_of_use hr.rl.2.2.1 hu (by decide) with hb | ⟨e, he, hax⟩
  · rcases builtin_cls hb with rfl | rfl <;> rfl
  · have hC : e = .cls C := by cases e <;> simp_all [Entity.use]
    subst hC
    obtain ⟨a, ha, hax'⟩ := List.mem_map.1 hax
    obtain ⟨k, hk⟩ := mains_mem ha (hr.rep.1 a ha).1
    have := h2 _ (hk _ (by rw [hax']; simp [Axiom.toRDF, Entity.toRDF, R.rdfType, R.owl])) C (.rdf "type") (R.owl "Class")
      rfl (fun b h => by cases h)
    simp only [valIRI_rdf, Tm_ent, pk_type, R.owl, cst, valIRI_owl] at this
    rw [typ_meta mk_cls (by decide)] at this
    rcases valIRI_cases (c := c) C with hv | ⟨hi, -⟩
    · rw [hv] at this; exact this.1 C rfl
    · have hres : C.isReserved = false := by simp [indName] at hi; exact hi.1
      cases C <;> simp_all [IRI.isReserved]

/-- A property used in O2 with kind `k` is declared there. -/
theorem prop_decl {O2 : Ontology} (hr : RHyp c O2) {P : IRI} {k : Kind} (hu : (P, k) ∈ O2.axiomUses)
    (hk : k = .objectProperty ∨ k = .dataProperty) :
    ∃ e : Entity, e.use = (P, k) ∧ Axiom.declaration e ∈ O2.axs := by
  rcases decl_of_use hr.rl.2.2.1 hu (by rcases hk with rfl | rfl <;> decide) with hb | h
  · exfalso
    have hx := hr.rl.2.1.2.1 (P, k) (List.mem_append_left _ hu) hk
    rcases hk with rfl | rfl
    · exact hx (builtin_op hb)
    · exact hx (builtin_dp hb)
  · exact h

theorem objProp_ok {O2 : Ontology} (hr : RHyp c O2) (h2 : Holds2 c O2) {P : IRI}
    (hu : (P, Kind.objectProperty) ∈ O2.axiomUses) : isObjProp c (valIRI c P) := by
  obtain ⟨e, he, hax⟩ := prop_decl hr hu (Or.inl rfl)
  have hE : e = .objectProperty P := by cases e <;> simp_all [Entity.use]
  subst hE
  obtain ⟨a, ha, hax'⟩ := List.mem_map.1 hax
  obtain ⟨k, hk⟩ := mains_mem ha (hr.rep.1 a ha).1
  have := h2 _ (hk _ (by rw [hax']; simp [Axiom.toRDF, Entity.toRDF, R.rdfType, R.owl])) P (.rdf "type")
    (R.owl "ObjectProperty") rfl (fun b h => by cases h)
  simp only [valIRI_rdf, Tm_ent, pk_type, R.owl, cst, valIRI_owl] at this
  rwa [typ_meta mk_objProp (by decide)] at this

theorem dataProp_ok {O2 : Ontology} (hr : RHyp c O2) (h2 : Holds2 c O2) {P : IRI}
    (hu : (P, Kind.dataProperty) ∈ O2.axiomUses) : isDataProp c (valIRI c P) := by
  obtain ⟨e, he, hax⟩ := prop_decl hr hu (Or.inr rfl)
  have hE : e = .dataProperty P := by cases e <;> simp_all [Entity.use]
  subst hE
  obtain ⟨a, ha, hax'⟩ := List.mem_map.1 hax
  obtain ⟨k, hk⟩ := mains_mem ha (hr.rep.1 a ha).1
  have := h2 _ (hk _ (by rw [hax']; simp [Axiom.toRDF, Entity.toRDF, R.rdfType, R.owl])) P (.rdf "type")
    (R.owl "DatatypeProperty") rfl (fun b h => by cases h)
  simp only [valIRI_rdf, Tm_ent, pk_type, R.owl, cst, valIRI_owl] at this
  rwa [typ_meta mk_dataProp (by decide)] at this

theorem use_mem {O2 : Ontology} {a : AnnAxiom} (ha : a ∈ O2.axioms) {u : Use} (hu : u ∈ a.ax.uses) :
    u ∈ O2.axiomUses :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hu⟩

/-- J satisfies O2. -/
theorem readback {O2 : Ontology} (hr : RHyp c O2) (h2 : Holds2 c O2) : c.J.Satisfies O2 := by
  intro ax hax
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hax
  obtain ⟨hn, hrep⟩ := hr.rep.1 a ha
  obtain ⟨k, hk⟩ := mains_mem ha hn
  have hpr : a.ax.isPR1Assertion = true ∨ ∃ e, a.ax = .declaration e := by
    simp only [Ontology.repairedO2Axiom, Bool.or_eq_true] at hrep
    rcases hrep with h | h
    · exact Or.inl h
    · right; revert h; cases a.ax <;> simp
  rcases hpr with hpr | ⟨e, he⟩
  · generalize hx : a.ax = ax at hpr hk
    have huse : ∀ u ∈ ax.uses, u ∈ O2.axiomUses := fun u hu => use_mem ha (hx ▸ hu)
    cases ax
    case classAssertion CE i =>
      match CE, i, hpr, hk, huse with
      | .cls C, .named i, _, hk, huse =>
        have hT := h2 _ (hk _ (by simp [Axiom.toRDF, ClassExpr.toRDF, Individual.node, R.rdfType])) i (.rdf "type")
          (.iri C) rfl (fun b h => by cases h)
        simp only [valIRI_rdf, Tm_ent, pk_type, cst] at hT
        simp only [Interp.sat, ClassExpr.ext]
        rcases valIRI_cases (c := c) C with hv | ⟨-, hv⟩ <;> rw [hv] at hT
        · rw [typ_none (class_ok hr h2 (huse _ (by simp [Axiom.uses, ClassExpr.uses])))] at hT
          rcases valIRI_cases (c := c) i with hi | ⟨-, hi⟩ <;> rw [hi] at hT
          · exact absurd hT (by simp [cext1Ent])
          · exact hT.2
        · exact absurd hT id
    case objectPropertyAssertion P i1 i2 =>
      match P, i1, i2, hpr, hk, huse with
      | .op P, .named i1, .named i2, _, hk, huse =>
        have hT := h2 _ (hk _ (by simp [Axiom.toRDF, Individual.node])) i1 P (.iri i2) rfl
          (fun b h => by cases h)
        have hP := objProp_ok hr h2 (huse (P, .objectProperty) (by simp [Axiom.uses, OPE.uses, OPE.name]))
        simp only [cst] at hT
        rw [Tm_prop (Or.inl hP)] at hT
        obtain ⟨x, y, hx1, hy1⟩ := pext_obj hP hT
        rw [hx1, hy1] at hT
        have := (ope_rel (P := .op P) hP x y).1 hT
        simp only [Interp.sat, Interp.ope] at this ⊢
        rwa [valIRI_obj hx1, valIRI_obj hy1] at this
    case dataPropertyAssertion P i lt =>
      match i, hpr, hk, huse with
      | .named i, _, hk, huse =>
        have hT := h2 _ (hk _ (by simp [Axiom.toRDF, Individual.node, Literal.node])) i P (.lit lt) rfl
          (fun b h => by cases h)
        have hP := dataProp_ok hr h2 (huse (P, .dataProperty) (by simp [Axiom.uses]))
        simp only [cst] at hT
        rw [Tm_prop (Or.inr hP)] at hT
        obtain ⟨x, d, hx1, hd⟩ := pext_data hP hT
        have hlt : lt ∈ O2.lits := List.mem_append_left _
          (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ (by rw [hx]; simp [Axiom.lits])⟩)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr.map.1 lt hlt)
        rw [hx1, litVal_of_value hv] at hT
        have := (dp_rel hP x _).1 hT
        simp only [Interp.sat]
        rwa [valIRI_obj hx1] at this
    case sameIndividual as =>
      have hnamed : ∀ b ∈ as, ∃ i, b = .named i := by
        simp only [Axiom.isPR1Assertion, List.all_eq_true] at hpr
        intro b hb
        have := hpr b hb
        cases b with
        | named i => exact ⟨i, rfl⟩
        | anon => simp at this
      simp only [Interp.sat]
      apply chain_eq (f := fun b => c.J.ind b)
      intro j b b' hb hb'
      obtain ⟨i, rfl⟩ := hnamed b (List.mem_of_getElem? hb)
      obtain ⟨i', rfl⟩ := hnamed b' (List.mem_of_getElem? hb')
      have hT := h2 _ (hk _ (by
        simp only [Axiom.toRDF]
        exact chainPairs_mem _ j _ _ (by simp [hb, Individual.node]) (by simp [hb', Individual.node])))
        i (.owl "sameAs") (.iri i') rfl (fun b h => by cases h)
      simp only [valIRI_owl, Tm_ent, pk_same, cst] at hT
      exact valIRI_inj_ind hT
    all_goals simp [Axiom.isPR1Assertion] at hpr
  · rw [he]; trivial

end Sound
end Full
end OwlRlPr1
