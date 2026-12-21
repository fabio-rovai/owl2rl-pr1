import OwlRlPr1.Full.Complete.Axioms

/-!
# From the ontology to the hypotheses of the axiom lemmas

* the triples of each axiom are in RDF(O) (`axiomsRDF_mem`), and each triple
  of RDF(O) comes from an axiom (`axiomsRDF_cases`);
* every datatype an axiom uses is a datatype of the axiom (`Axiom.dt_of_uses`),
  so `OverMap` covers it;
* with these, `Ctx.good_of_typing` (`Complete/Theorem.lean`) shows that the
  vocabulary of an OWL 2 RL ontology is declared in every model of its
  triples and the rules: §5.8.1 typing puts the declaration triple of every
  class and property in RDF(O), the built-in classes are covered by the
  vocabulary check itself, and the RL grammar excludes the four top and
  bottom properties.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

/-! ## RDF(O) -/

theorem AnnAxiom.toRDF_sub (a : AnnAxiom) (k : Nat) :
    ∀ t ∈ (a.ax.toRDF k).mains ++ (a.ax.toRDF k).side, t ∈ a.toRDF k := by
  intro t ht
  dsimp only [AnnAxiom.toRDF]
  split <;> first | exact ht | exact List.mem_append_left _ ht

theorem AnnAxiom.toRDF_of_nil (a : AnnAxiom) (k : Nat) (h : a.anns = []) :
    a.toRDF k = (a.ax.toRDF k).mains ++ (a.ax.toRDF k).side := by
  rcases a with ⟨anns, ax⟩
  simp only at h
  subst h
  rfl

theorem axiomsRDF_mem : ∀ (l : List AnnAxiom) (j : Nat) (a : AnnAxiom), a ∈ l →
    ∃ k, ∀ t ∈ (a.ax.toRDF k).mains ++ (a.ax.toRDF k).side, t ∈ axiomsRDF j l
  | [], _, _, h => nomatch h
  | b :: l, j, a, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, fun t ht => by simp [axiomsRDF, AnnAxiom.toRDF_sub a j t ht]⟩
    · obtain ⟨k, hk⟩ := axiomsRDF_mem l (j + 1) a h
      exact ⟨k, fun t ht => by simp [axiomsRDF, hk t ht]⟩

theorem axiomsRDF_cases : ∀ (l : List AnnAxiom) (j : Nat) (t : Triple), t ∈ axiomsRDF j l →
    ∃ a ∈ l, ∃ k, t ∈ a.toRDF k
  | [], _, _, h => nomatch h
  | b :: l, j, t, h => by
    simp only [axiomsRDF, List.mem_append] at h
    rcases h with h | h
    · exact ⟨b, by simp, j, h⟩
    · obtain ⟨a, ha, k, hk⟩ := axiomsRDF_cases l (j + 1) t h
      exact ⟨a, by simp [ha], k, hk⟩

theorem rdf_mem_of_axiom {O : Ontology} {a : AnnAxiom} (ha : a ∈ O.axioms) :
    ∃ k, ∀ t ∈ (a.ax.toRDF k).mains ++ (a.ax.toRDF k).side, t ∈ RDF O := by
  obtain ⟨k, hk⟩ := axiomsRDF_mem O.axioms 0 a ha
  exact ⟨k, fun t ht => by simp [RDF, hk t ht]⟩

/-! ## Datatypes of uses -/

mutual
theorem DataRange.dt_of_uses : ∀ (DR : DataRange) (DT : IRI),
    (DT, Kind.datatype) ∈ DR.uses → DT ∈ DR.datatypes
  | .datatype _, _, h => by simp_all [DataRange.uses, DataRange.datatypes]
  | .intersectionOf DRs, DT, h => DataRange.dt_of_usesL DRs DT h
  | .unionOf DRs, DT, h => DataRange.dt_of_usesL DRs DT h
  | .complementOf DR, DT, h => DataRange.dt_of_uses DR DT h
  | .oneOf _, _, h => by
    simp only [DataRange.uses, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨lt, hlt, rfl, -⟩ := h
    exact List.mem_map.2 ⟨lt, hlt, rfl⟩
  | .datatypeRestriction _ _, _, h => by
    simp only [DataRange.uses, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    simp only [DataRange.datatypes, List.mem_cons, List.mem_map]
    rcases h with ⟨rfl, -⟩ | ⟨f, hf, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨f, hf, rfl⟩
theorem DataRange.dt_of_usesL : ∀ (DRs : List DataRange) (DT : IRI),
    (DT, Kind.datatype) ∈ DataRange.usesL DRs → DT ∈ DataRange.datatypesL DRs
  | [], _, h => nomatch h
  | DR :: DRs, DT, h => by
    simp only [DataRange.usesL, List.mem_append] at h
    simp only [DataRange.datatypesL, List.mem_append]
    rcases h with h | h
    · exact Or.inl (DataRange.dt_of_uses DR DT h)
    · exact Or.inr (DataRange.dt_of_usesL DRs DT h)
end

theorem no_dt_ope {P : OPE} {DT : IRI} : (DT, Kind.datatype) ∉ P.uses := by
  simp [OPE.uses]

theorem no_dt_ind {a : Individual} {DT : IRI} : (DT, Kind.datatype) ∉ a.uses := by
  cases a <;> simp [Individual.uses]

theorem no_dt_inds {as : List Individual} {DT : IRI} :
    (DT, Kind.datatype) ∉ as.flatMap Individual.uses := by
  simp only [List.mem_flatMap, not_exists, not_and]
  intro a _; exact no_dt_ind

theorem no_dt_opes {Ps : List OPE} {DT : IRI} : (DT, Kind.datatype) ∉ Ps.flatMap OPE.uses := by
  simp only [List.mem_flatMap, not_exists, not_and]
  intro a _; exact no_dt_ope

theorem no_dt_dps {Ps : List IRI} {DT : IRI} : (DT, Kind.datatype) ∉ dpUses Ps := by
  simp [dpUses]

mutual
theorem ClassExpr.dt_of_uses : ∀ (CE : ClassExpr) (DT : IRI),
    (DT, Kind.datatype) ∈ CE.uses → DT ∈ CE.datatypes
  | .cls _, _, h => by simp [ClassExpr.uses] at h
  | .objectIntersectionOf CEs, DT, h => ClassExpr.dt_of_usesL CEs DT h
  | .objectUnionOf CEs, DT, h => ClassExpr.dt_of_usesL CEs DT h
  | .objectComplementOf CE, DT, h => ClassExpr.dt_of_uses CE DT h
  | .objectOneOf _, _, h => absurd h no_dt_inds
  | .objectSomeValuesFrom _ CE, DT, h | .objectAllValuesFrom _ CE, DT, h
  | .objectMinCardinalityQ _ _ CE, DT, h | .objectMaxCardinalityQ _ _ CE, DT, h
  | .objectExactCardinalityQ _ _ CE, DT, h => by
    simp only [ClassExpr.uses, List.mem_append] at h
    rcases h with h | h
    · exact absurd h no_dt_ope
    · exact ClassExpr.dt_of_uses CE DT h
  | .objectHasValue _ _, _, h => by
    simp only [ClassExpr.uses, List.mem_append] at h
    rcases h with h | h
    · exact absurd h no_dt_ope
    · exact absurd h no_dt_ind
  | .objectHasSelf _, _, h | .objectMinCardinality _ _, _, h | .objectMaxCardinality _ _, _, h
  | .objectExactCardinality _ _, _, h => absurd h no_dt_ope
  | .dataSomeValuesFrom _ DR, DT, h | .dataAllValuesFrom _ DR, DT, h => by
    simp only [ClassExpr.uses, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, h⟩ | h
    · cases h
    · exact DataRange.dt_of_uses DR DT h
  | .dataHasValue _ _, _, h => by simp_all [ClassExpr.uses, ClassExpr.datatypes]
  | .dataMinCardinality _ _, _, h | .dataMaxCardinality _ _, _, h
  | .dataExactCardinality _ _, _, h => by simp [ClassExpr.uses] at h
  | .dataMinCardinalityQ _ _ DR, DT, h | .dataMaxCardinalityQ _ _ DR, DT, h
  | .dataExactCardinalityQ _ _ DR, DT, h => by
    simp only [ClassExpr.uses, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false,
      false_or] at h
    exact DataRange.dt_of_uses DR DT h
theorem ClassExpr.dt_of_usesL : ∀ (CEs : List ClassExpr) (DT : IRI),
    (DT, Kind.datatype) ∈ ClassExpr.usesL CEs → DT ∈ ClassExpr.datatypesL CEs
  | [], _, h => nomatch h
  | CE :: CEs, DT, h => by
    simp only [ClassExpr.usesL, List.mem_append] at h
    simp only [ClassExpr.datatypesL, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ClassExpr.dt_of_uses CE DT h)
    · exact Or.inr (ClassExpr.dt_of_usesL CEs DT h)
end

theorem Axiom.dt_of_uses (ax : Axiom) (DT : IRI) (h : (DT, Kind.datatype) ∈ ax.uses) :
    DT ∈ ax.datatypes := by
  cases ax with
  | declaration e => cases e <;> simp_all [Axiom.uses, Axiom.datatypes, Entity.use]
  | subClassOf CE₁ CE₂ =>
    simp only [Axiom.uses, List.mem_append] at h
    simp only [Axiom.datatypes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ClassExpr.dt_of_uses _ _ h)
    · exact Or.inr (ClassExpr.dt_of_uses _ _ h)
  | equivalentClasses CEs | disjointClasses CEs => exact ClassExpr.dt_of_usesL _ _ h
  | disjointUnion C CEs =>
    simp only [Axiom.uses, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
    exact ClassExpr.dt_of_usesL _ _ h
  | subObjectPropertyOf | inverseObjectProperties =>
    simp only [Axiom.uses, List.mem_append] at h
    rcases h with h | h <;> exact absurd h no_dt_ope
  | subObjectPropertyChainOf =>
    simp only [Axiom.uses, List.mem_append] at h
    rcases h with h | h
    · exact absurd h no_dt_opes
    · exact absurd h no_dt_ope
  | equivalentObjectProperties | disjointObjectProperties => exact absurd h no_dt_opes
  | objectPropertyDomain _ CE | objectPropertyRange _ CE =>
    simp only [Axiom.uses, List.mem_append] at h
    rcases h with h | h
    · exact absurd h no_dt_ope
    · exact ClassExpr.dt_of_uses _ _ h
  | functionalObjectProperty | inverseFunctionalObjectProperty | reflexiveObjectProperty
  | irreflexiveObjectProperty | symmetricObjectProperty | asymmetricObjectProperty
  | transitiveObjectProperty => exact absurd h no_dt_ope
  | subDataPropertyOf | equivalentDataProperties | disjointDataProperties =>
    exact absurd h no_dt_dps
  | dataPropertyDomain _ CE =>
    simp only [Axiom.uses, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
    exact ClassExpr.dt_of_uses _ _ h
  | dataPropertyRange _ DR =>
    simp only [Axiom.uses, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
    exact DataRange.dt_of_uses _ _ h
  | functionalDataProperty => simp [Axiom.uses] at h
  | datatypeDefinition DT' DR =>
    simp only [Axiom.uses, List.mem_cons, Prod.mk.injEq, and_true] at h
    simp only [Axiom.datatypes, List.mem_cons]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (DataRange.dt_of_uses _ _ h)
  | hasKey CE ops dps =>
    simp only [Axiom.uses, List.mem_append] at h
    rcases h with (h | h) | h
    · exact ClassExpr.dt_of_uses _ _ h
    · exact absurd h no_dt_opes
    · exact absurd h no_dt_dps
  | sameIndividual | differentIndividuals => exact absurd h no_dt_inds
  | classAssertion CE a =>
    simp only [Axiom.uses, List.mem_append] at h
    rcases h with h | h
    · exact ClassExpr.dt_of_uses _ _ h
    · exact absurd h no_dt_ind
  | objectPropertyAssertion | negativeObjectPropertyAssertion =>
    simp only [Axiom.uses, List.mem_append] at h
    rcases h with (h | h) | h
    · exact absurd h no_dt_ope
    · exact absurd h no_dt_ind
    · exact absurd h no_dt_ind
  | dataPropertyAssertion P a lt | negativeDataPropertyAssertion P a lt =>
    simp only [Axiom.uses, List.mem_cons, List.mem_append, Prod.mk.injEq, reduceCtorEq, and_false,
      false_or, and_true, List.not_mem_nil, or_false] at h
    simp only [Axiom.datatypes, List.mem_singleton]
    rcases h with h | h
    · exact absurd h no_dt_ind
    · exact h
  | annotationAssertion AP s v =>
    simp only [Axiom.uses, List.mem_cons, List.mem_map, Prod.mk.injEq, reduceCtorEq, and_false,
      false_or] at h
    obtain ⟨lt, hlt, rfl, -⟩ := h
    exact List.mem_map.2 ⟨lt, hlt, rfl⟩
  | subAnnotationPropertyOf | annotationPropertyDomain | annotationPropertyRange =>
    simp [Axiom.uses] at h

end Complete
end Full
end OwlRlPr1
