import OwlRlPr1.Full.Complete.Vocab

/-!
# Every literal of an axiom occurs in its triples

`Axiom.litIn_toRDF`: each literal of an axiom is the object of a triple of
its translation (Table 1). So the literals of the axioms of O are among the
literals of RDF(O) (`lit_mem_rdf`), which is what lets the datatype rules be
restricted to the literals of RDF(O1) and RDF(O2) (`RLTheoryOn`).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

/-- `lt` is the object of a triple of `G`. -/
def LitIn (G : Graph) (lt : Literal) : Prop := ∃ t ∈ G, t.o = .lit lt

theorem LitIn.mono {G G' : Graph} {lt : Literal} (h : ∀ t ∈ G, t ∈ G') : LitIn G lt → LitIn G' lt
  | ⟨t, ht, ho⟩ => ⟨t, h t ht, ho⟩

theorem LitIn.lits {G : Graph} {lt : Literal} : LitIn G lt → lt ∈ G.lits
  | ⟨t, ht, ho⟩ => List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨.lit lt, by simp [ho], rfl⟩⟩

theorem seq_sub (q : List Nat) :
    ∀ (j : Nat) (els : List (Node × Graph)), ∀ e ∈ els, ∀ t ∈ e.2, t ∈ (seqRDF q j els).2
  | _, [], _, h, _, _ => nomatch h
  | j, (n, g) :: rest, e, he, t, ht => by
    simp only [List.mem_cons] at he
    simp only [seqRDF, List.mem_append, List.mem_cons]
    rcases he with rfl | he
    · exact Or.inl ht
    · exact Or.inr (Or.inr (Or.inr (seq_sub q (j + 1) rest e he t ht)))

theorem seq_first (q : List Nat) :
    ∀ (j : Nat) (els : List (Node × Graph)), ∀ e ∈ els,
      ∃ c, ⟨c, R.rdfFirst, e.1⟩ ∈ (seqRDF q j els).2
  | _, [], _, h => nomatch h
  | j, (n, g) :: rest, e, he => by
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨.bnode (.cell q j), by simp [seqRDF]⟩
    · obtain ⟨c, hc⟩ := seq_first q (j + 1) rest e he
      exact ⟨c, by simp only [seqRDF, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr (Or.inr hc))⟩

theorem litIn_seq {q : List Nat} {j : Nat} {els : List (Node × Graph)} {lt : Literal}
    (h : ∃ e ∈ els, LitIn e.2 lt) : LitIn (seqRDF q j els).2 lt := by
  obtain ⟨e, he, hl⟩ := h
  exact hl.mono (seq_sub q j els e he)

mutual
theorem DataRange.litIn : ∀ (DR : DataRange) (p : List Nat), ∀ lt ∈ DR.lits,
    LitIn (DR.toRDF p).2 lt
  | .datatype _, _, _, h => nomatch h
  | .intersectionOf DRs, p, lt, h | .unionOf DRs, p, lt, h => by
    obtain ⟨e, he, hl⟩ := DataRange.litInL DRs (0 :: p) 0 lt h
    simp only [DataRange.toRDF]
    exact (litIn_seq (q := 0 :: p) (j := 0) ⟨e, he, hl⟩).mono
      (fun t ht => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  | .complementOf DR, p, lt, h => by
    simp only [DataRange.toRDF]
    exact (DataRange.litIn DR (0 :: p) lt h).mono (fun t ht => by simp [ht])
  | .oneOf lts, p, lt, h => by
    simp only [DataRange.toRDF]
    obtain ⟨c, hc⟩ := seq_first (0 :: p) 0 (lts.map fun lt => (lt.node, ([] : Graph))) (lt.node, [])
      (List.mem_map.2 ⟨lt, h, rfl⟩)
    exact ⟨_, by simp only [List.mem_cons]; exact Or.inr (Or.inr hc), rfl⟩
  | .datatypeRestriction DT fs, p, lt, h => by
    simp only [DataRange.lits, List.mem_map] at h
    obtain ⟨f, hf, rfl⟩ := h
    simp only [DataRange.toRDF]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have hi' : i < (mapIdx (fun q (f : IRI × Literal) =>
        ((Node.bnode (.gen q)), [⟨.bnode (.gen q), .iri f.1, f.2.node⟩])) (0 :: p) 0 fs).length := by
      rw [mapIdx_length]; exact hi
    have := seq_sub (0 :: p) 0 _ _ (List.getElem_mem hi')
    rw [mapIdx_getElem] at this
    refine ⟨⟨.bnode (.gen ((0 + i) :: 0 :: p)), .iri fs[i].1, fs[i].2.node⟩, ?_, rfl⟩
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (this _ (List.mem_singleton_self _))))
theorem DataRange.litInL : ∀ (DRs : List DataRange) (q : List Nat) (j : Nat),
    ∀ lt ∈ DataRange.litsL DRs, ∃ e ∈ DataRange.toRDFL q j DRs, LitIn e.2 lt
  | [], _, _, _, h => nomatch h
  | DR :: DRs, q, j, lt, h => by
    simp only [DataRange.litsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨_, by simp [DataRange.toRDFL], DataRange.litIn DR (j :: q) lt h⟩
    · obtain ⟨e, he, hl⟩ := DataRange.litInL DRs q (j + 1) lt h
      exact ⟨e, by simp [DataRange.toRDFL, he], hl⟩
end

/-- The triples of a restriction contain the extra triples. -/
theorem litIn_restriction {x : Node} {prop : Node × Graph} {rest : Graph} {lt : Literal}
    (h : LitIn rest lt) : LitIn (restriction x prop rest).2 lt :=
  h.mono (fun t ht => by simp [restriction, ht])

mutual
theorem ClassExpr.litIn : ∀ (CE : ClassExpr) (p : List Nat), ∀ lt ∈ CE.lits,
    LitIn (CE.toRDF p).2 lt
  | .cls _, _, _, h => nomatch h
  | .objectIntersectionOf CEs, p, lt, h | .objectUnionOf CEs, p, lt, h => by
    obtain ⟨e, he, hl⟩ := ClassExpr.litInL CEs (0 :: p) 0 lt h
    simp only [ClassExpr.toRDF]
    exact (litIn_seq (q := 0 :: p) (j := 0) ⟨e, he, hl⟩).mono
      (fun t ht => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  | .objectComplementOf CE, p, lt, h => by
    simp only [ClassExpr.toRDF]
    exact (ClassExpr.litIn CE (0 :: p) lt h).mono (fun t ht => by simp [ht])
  | .objectOneOf _, _, _, h => nomatch h
  | .objectSomeValuesFrom _ CE, p, lt, h | .objectAllValuesFrom _ CE, p, lt, h => by
    simp only [ClassExpr.toRDF]
    exact litIn_restriction ((ClassExpr.litIn CE (1 :: p) lt h).mono (fun t ht => by simp [ht]))
  | .objectMinCardinalityQ _ _ CE, p, lt, h | .objectMaxCardinalityQ _ _ CE, p, lt, h
  | .objectExactCardinalityQ _ _ CE, p, lt, h => by
    simp only [ClassExpr.toRDF]
    exact litIn_restriction ((ClassExpr.litIn CE (1 :: p) lt h).mono (fun t ht => by simp [ht]))
  | .objectHasValue _ _, _, _, h | .objectHasSelf _, _, _, h | .objectMinCardinality _ _, _, _, h
  | .objectMaxCardinality _ _, _, _, h | .objectExactCardinality _ _, _, _, h
  | .dataMinCardinality _ _, _, _, h | .dataMaxCardinality _ _, _, _, h
  | .dataExactCardinality _ _, _, _, h => nomatch h
  | .dataSomeValuesFrom Ps DR, p, lt, h | .dataAllValuesFrom Ps DR, p, lt, h => by
    have hd := DataRange.litIn DR (1 :: p) lt h
    simp only [ClassExpr.toRDF]
    split
    · exact litIn_restriction (hd.mono (fun t ht => by simp [ht]))
    · exact hd.mono (fun t ht => by simp [ht])
  | .dataHasValue _ lt', p, lt, h => by
    simp only [ClassExpr.lits, List.mem_singleton] at h
    subst h
    simp only [ClassExpr.toRDF]
    exact litIn_restriction ⟨_, List.mem_singleton_self _, rfl⟩
  | .dataMinCardinalityQ _ _ DR, p, lt, h | .dataMaxCardinalityQ _ _ DR, p, lt, h
  | .dataExactCardinalityQ _ _ DR, p, lt, h => by
    simp only [ClassExpr.toRDF]
    exact litIn_restriction ((DataRange.litIn DR (1 :: p) lt h).mono (fun t ht => by simp [ht]))
theorem ClassExpr.litInL : ∀ (CEs : List ClassExpr) (q : List Nat) (j : Nat),
    ∀ lt ∈ ClassExpr.litsL CEs, ∃ e ∈ ClassExpr.toRDFL q j CEs, LitIn e.2 lt
  | [], _, _, _, h => nomatch h
  | CE :: CEs, q, j, lt, h => by
    simp only [ClassExpr.litsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨_, by simp [ClassExpr.toRDFL], ClassExpr.litIn CE (j :: q) lt h⟩
    · obtain ⟨e, he, hl⟩ := ClassExpr.litInL CEs q (j + 1) lt h
      exact ⟨e, by simp [ClassExpr.toRDFL, he], hl⟩
end

theorem litIn_args {k : Nat} {CEs : List ClassExpr} {lt : Literal}
    (h : lt ∈ ClassExpr.litsL CEs) : ∃ e ∈ args ClassExpr.toRDF k CEs, LitIn e.2 lt := by
  rw [Ctx.args_ce]; exact ClassExpr.litInL CEs [0, k] 0 lt h

theorem Axiom.litIn_toRDF (ax : Axiom) (k : Nat) :
    ∀ lt ∈ ax.lits, LitIn ((ax.toRDF k).mains ++ (ax.toRDF k).side) lt := by
  intro lt h
  cases ax with
  | subClassOf CE₁ CE₂ =>
    simp only [Axiom.lits, List.mem_append] at h
    simp only [Axiom.toRDF]
    rcases h with h | h
    · exact (ClassExpr.litIn CE₁ [0, k] lt h).mono (fun t ht => by simp [ht])
    · exact (ClassExpr.litIn CE₂ [1, k] lt h).mono (fun t ht => by simp [ht])
  | equivalentClasses CEs =>
    obtain ⟨e, he, hl⟩ := litIn_args (k := k) h
    simp only [Axiom.toRDF]
    exact hl.mono (fun t ht => List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, ht⟩))
  | disjointClasses CEs =>
    obtain ⟨e, he, hl⟩ := litIn_args (k := k) h
    simp only [Axiom.toRDF]
    unfold disjointRDF
    split
    · rename_i e₁ e₂ heq
      rw [heq] at he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact hl.mono (fun t ht => by simp [ht])
      · exact hl.mono (fun t ht => by simp [ht])
    · exact (litIn_seq (q := [0, k]) (j := 0) ⟨e, he, hl⟩).mono
        (fun t ht => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
  | disjointUnion C CEs =>
    obtain ⟨e, he, hl⟩ := litIn_args (k := k) h
    simp only [Axiom.toRDF]
    exact (litIn_seq (q := [0, k]) (j := 0) ⟨e, he, hl⟩).mono
      (fun t ht => List.mem_append_right _ ht)
  | objectPropertyDomain _ CE | objectPropertyRange _ CE | dataPropertyDomain _ CE =>
    simp only [Axiom.lits] at h
    simp only [Axiom.toRDF]
    exact (ClassExpr.litIn CE [1, k] lt h).mono (fun t ht => by simp [ht])
  | dataPropertyRange _ DR | datatypeDefinition _ DR =>
    simp only [Axiom.lits] at h
    simp only [Axiom.toRDF]
    exact (DataRange.litIn DR [1, k] lt h).mono (fun t ht => by simp [ht])
  | hasKey CE ops dps =>
    simp only [Axiom.lits] at h
    simp only [Axiom.toRDF]
    exact (ClassExpr.litIn CE [1, k] lt h).mono (fun t ht => by simp [ht])
  | classAssertion CE a =>
    simp only [Axiom.lits] at h
    simp only [Axiom.toRDF]
    exact (ClassExpr.litIn CE [1, k] lt h).mono (fun t ht => by simp [ht])
  | dataPropertyAssertion P a lt' =>
    simp only [Axiom.lits, List.mem_singleton] at h
    subst h
    exact ⟨⟨a.node, .iri P, lt.node⟩, by simp [Axiom.toRDF], rfl⟩
  | negativeDataPropertyAssertion P a lt' =>
    simp only [Axiom.lits, List.mem_singleton] at h
    subst h
    exact ⟨⟨.bnode (.gen [k]), R.owl "targetValue", lt.node⟩, by simp [Axiom.toRDF], rfl⟩
  | annotationAssertion AP s v =>
    cases v with
    | lit lt' =>
      simp only [Axiom.lits, AnnotationValue.lits, List.mem_singleton] at h
      subst h
      exact ⟨⟨s.node, .iri AP, (AnnotationValue.lit lt).node⟩, by simp [Axiom.toRDF], rfl⟩
    | anon _ => simp [Axiom.lits, AnnotationValue.lits] at h
    | iri _ => simp [Axiom.lits, AnnotationValue.lits] at h
  | _ => simp [Axiom.lits] at h

/-- The literals of the axioms of O are literals of RDF(O). -/
theorem lit_mem_rdf {O : Ontology} {a : AnnAxiom} (ha : a ∈ O.axioms) {lt : Literal}
    (h : lt ∈ a.ax.lits) : lt ∈ (RDF O).lits := by
  obtain ⟨k, hk⟩ := rdf_mem_of_axiom ha
  exact ((Axiom.litIn_toRDF a.ax k lt h).mono hk).lits

end Complete
end Full
end OwlRlPr1
