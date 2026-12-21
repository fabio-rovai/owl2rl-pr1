import OwlRlPr1.Full.Sound.Model

/-!
# Evaluation lemmas for the structure of `Sound/Model.lean`

How each reserved predicate and class reads, how constants evaluate, and the
list lemma: in the structure, `LIST[h, e1, ..., en]` holds exactly when `h`
denotes the list of the values of `e1, ..., en`.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Sound

variable {c : Ctx}

open Dom

/-! ## Constants -/

theorem valIRI_res {i : IRI} (h : i.isReserved = true) : valIRI c i = .ent i := by
  simp [valIRI, indName, h]

@[simp] theorem valIRI_rdf (s : String) : valIRI c (.rdf s) = .ent (.rdf s) := valIRI_res rfl
@[simp] theorem valIRI_rdfs (s : String) : valIRI c (.rdfs s) = .ent (.rdfs s) := valIRI_res rfl
@[simp] theorem valIRI_owl (s : String) : valIRI c (.owl s) = .ent (.owl s) := valIRI_res rfl
@[simp] theorem valIRI_xsd (s : String) : valIRI c (.xsd s) = .ent (.xsd s) := valIRI_res rfl

theorem valIRI_cases (i : IRI) :
    valIRI c i = .ent i ∨ (indName c i = true ∧ valIRI c i = .obj ⟨c.J.ind (.named i), c.keep_named i⟩) := by
  unfold valIRI
  split
  · exact Or.inr ⟨by assumption, rfl⟩
  · exact Or.inl rfl

theorem valIRI_ent {i j : IRI} (h : valIRI c i = .ent j) : i = j := by
  rcases valIRI_cases (c := c) i with h' | ⟨_, h'⟩ <;> rw [h'] at h
  · cases h; rfl
  · cases h

/-- Two IRIs with the same value denote the same individual. -/
theorem valIRI_inj_ind {i j : IRI} (h : valIRI c i = valIRI c j) :
    c.J.ind (.named i) = c.J.ind (.named j) := by
  rcases valIRI_cases (c := c) i with hi | ⟨_, hi⟩ <;>
    rcases valIRI_cases (c := c) j with hj | ⟨_, hj⟩ <;> rw [hi, hj] at h
  · cases h; rfl
  · cases h
  · cases h
  · simp only [Dom.obj.injEq, Subtype.mk.injEq] at h; exact h

theorem litVal_some {lt : Literal} {v : c.D.Val} (h : c.D.value lt = some v) :
    litVal c lt = .dat (.inl v) := by
  simp [litVal, h]

theorem litVal_of_value {lt : Literal} {v : c.D.Val} (h : c.D.value lt = some v) :
    litVal c lt = .dat (c.J.lit lt) := by
  rw [litVal_some h]; simp [Interp.lit, h]

/-- The two cardinality literals have different values. -/
theorem litVal_nn01 (h : c.D.SeparatesCards) : litVal c (nnLit 0) ≠ litVal c (nnLit 1) := by
  unfold litVal
  cases h0 : c.D.value (nnLit 0) <;> cases h1 : c.D.value (nnLit 1)
  · simp only [ne_eq, Dom.litE.injEq]; intro h; cases h
  · simp
  · simp
  · simp only [ne_eq, Dom.dat.injEq, Sum.inl.injEq]
    rintro rfl; exact h _ h0 h1

theorem nn_le_one {n m : Nat} (hn : n ≤ 1) (hm : m ≤ 1) (h : c.D.SeparatesCards)
    (he : litVal c (nnLit n) = litVal c (nnLit m)) : n = m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · rfl
  · exact absurd he (litVal_nn01 h)
  · exact absurd he.symm (litVal_nn01 h)
  · rfl

/-! ## Predicate kinds -/

@[simp] theorem pk_type : pk (.rdf "type") = .type := rfl
@[simp] theorem pk_same : pk (.owl "sameAs") = .same := rfl
@[simp] theorem pk_diff : pk (.owl "differentFrom") = .diff := rfl
@[simp] theorem pk_sco : pk (.rdfs "subClassOf") = .sco := rfl
@[simp] theorem pk_eqc : pk (.owl "equivalentClass") = .eqc := rfl
@[simp] theorem pk_spo : pk (.rdfs "subPropertyOf") = .spo := rfl
@[simp] theorem pk_eqp : pk (.owl "equivalentProperty") = .eqp := rfl
@[simp] theorem pk_dom : pk (.rdfs "domain") = .dom := rfl
@[simp] theorem pk_rng : pk (.rdfs "range") = .rng := rfl
@[simp] theorem pk_inv : pk (.owl "inverseOf") = .inv := rfl
@[simp] theorem pk_dw : pk (.owl "disjointWith") = .dw := rfl
@[simp] theorem pk_pdw : pk (.owl "propertyDisjointWith") = .pdw := rfl
@[simp] theorem pk_first : pk (.rdf "first") = .first := rfl
@[simp] theorem pk_rest : pk (.rdf "rest") = .rest := rfl
@[simp] theorem pk_members : pk (.owl "members") = .members := rfl
@[simp] theorem pk_distinctMembers : pk (.owl "distinctMembers") = .members := rfl
@[simp] theorem pk_pca : pk (.owl "propertyChainAxiom") = .pca := rfl
@[simp] theorem pk_key : pk (.owl "hasKey") = .key := rfl
@[simp] theorem pk_int : pk (.owl "intersectionOf") = .int := rfl
@[simp] theorem pk_uni : pk (.owl "unionOf") = .uni := rfl
@[simp] theorem pk_com : pk (.owl "complementOf") = .com := rfl
@[simp] theorem pk_oneOf : pk (.owl "oneOf") = .oneOf := rfl
@[simp] theorem pk_onProp : pk (.owl "onProperty") = .onProp := rfl
@[simp] theorem pk_svf : pk (.owl "someValuesFrom") = .svf := rfl
@[simp] theorem pk_avf : pk (.owl "allValuesFrom") = .avf := rfl
@[simp] theorem pk_hv : pk (.owl "hasValue") = .hv := rfl
@[simp] theorem pk_maxc : pk (.owl "maxCardinality") = .maxc := rfl
@[simp] theorem pk_maxqc : pk (.owl "maxQualifiedCardinality") = .maxqc := rfl
@[simp] theorem pk_onClass : pk (.owl "onClass") = .onClass := rfl
@[simp] theorem pk_onDR : pk (.owl "onDataRange") = .onDR := rfl
@[simp] theorem pk_src : pk (.owl "sourceIndividual") = .src := rfl
@[simp] theorem pk_aprop : pk (.owl "assertionProperty") = .aprop := rfl
@[simp] theorem pk_tgtI : pk (.owl "targetIndividual") = .tgt := rfl
@[simp] theorem pk_tgtV : pk (.owl "targetValue") = .tgt := rfl
@[simp] theorem pk_user (s : String) : pk (.user s) = .user := rfl

theorem Tm_ent (s o : E c) (i : IRI) : Tm c s (.ent i) o = (match pk i with
    | .type => typ c s o
    | .same => s = o
    | .diff => s ≠ o
    | .sco => ∀ x, typ c x s → typ c x o
    | .eqc => ∀ x, typ c x s ↔ typ c x o
    | .spo => isProp c s ∧ isProp c o ∧ ∀ a b, pext c s a b → pext c o a b
    | .eqp => isProp c s ∧ isProp c o ∧ ∀ a b, pext c s a b ↔ pext c o a b
    | .dom => isProp c s ∧ ∀ a b, pext c s a b → typ c a o
    | .rng => isProp c s ∧ ∀ a b, pext c s a b → typ c b o
    | .inv => isProp c s ∧ isProp c o ∧ ∀ a b, pext c s a b ↔ pext c o b a
    | .dw => ∀ x, ¬ (typ c x s ∧ typ c x o)
    | .pdw => isProp c s ∧ isProp c o ∧ ∀ a b, ¬ (pext c s a b ∧ pext c o a b)
    | .first => ∃ l, s = .lst (o :: l)
    | .rest => ∃ e l, s = .lst (e :: l) ∧ o = listVal c l
    | .members => ∃ l, s = .grp l ∧ o = listVal c l
    | .pca => isProp c s ∧ ∃ l, o = listVal c l ∧ (∀ e ∈ l, isProp c e) ∧
        ∀ a b, chainRel c l a b → pext c s a b
    | .key => ∃ l, o = listVal c l ∧ (∀ e ∈ l, isProp c e) ∧
        ∀ x y, namedE c x → namedE c y → typ c x s → typ c y s →
          (∀ e ∈ l, ∃ z, pext c e x z ∧ pext c e y z ∧ (isObjProp c e → namedE c z)) → x = y
    | .int => ∃ l, o = listVal c l ∧ ∀ x, typ c x s ↔ ∀ e ∈ l, typ c x e
    | .uni => ∃ l, o = listVal c l ∧ ∀ x, typ c x s ↔ ∃ e ∈ l, typ c x e
    | .com => ∀ x, ¬ (typ c x s ∧ typ c x o)
    | .oneOf => ∃ l, o = listVal c l ∧ ∀ e ∈ l, typ c e s
    | .onProp => ∃ R, s = .ce R ∧ WK c R ∧ rProp c R = some o
    | .svf => ∃ R, s = .ce R ∧ WK c R ∧ rSvf c R = some o
    | .avf => ∃ R, s = .ce R ∧ WK c R ∧ rAvf c R = some o
    | .hv => ∃ R, s = .ce R ∧ WK c R ∧ rHv c R = some o
    | .maxc => ∃ R, s = .ce R ∧ WK c R ∧ rMaxc c R = some o
    | .maxqc => ∃ R, s = .ce R ∧ WK c R ∧ rMaxqc c R = some o
    | .onClass => ∃ R, s = .ce R ∧ WK c R ∧ rOnClass c R = some o
    | .onDR => ∃ R, s = .ce R ∧ WK c R ∧ rOnDR c R = some o
    | .src => ∃ a q b, s = .npa a q b ∧ o = a
    | .aprop => ∃ a q b, s = .npa a q b ∧ o = q ∧ isProp c q ∧ ¬ pext c q a b
    | .tgt => ∃ a q b, s = .npa a q b ∧ o = b
    | .free => True
    | .user => pextI c i s o) := rfl

/-- A user-free predicate kind: true of everything. -/
theorem Tm_free {i : IRI} (h : pk i = .free) (s o : E c) : Tm c s (.ent i) o := by
  rw [Tm_ent, h]; trivial

/-! ## Classes -/

@[simp] theorem mk_cls : mk (.owl "Class") = .cls := rfl
@[simp] theorem mk_objProp : mk (.owl "ObjectProperty") = .objProp := rfl
@[simp] theorem mk_dataProp : mk (.owl "DatatypeProperty") = .dataProp := rfl
@[simp] theorem mk_named : mk (.owl "NamedIndividual") = .named := rfl
@[simp] theorem mk_fp : mk (.owl "FunctionalProperty") = .fp := rfl
@[simp] theorem mk_ifp : mk (.owl "InverseFunctionalProperty") = .ifp := rfl
@[simp] theorem mk_irp : mk (.owl "IrreflexiveProperty") = .irp := rfl
@[simp] theorem mk_symp : mk (.owl "SymmetricProperty") = .symp := rfl
@[simp] theorem mk_asyp : mk (.owl "AsymmetricProperty") = .asyp := rfl
@[simp] theorem mk_trp : mk (.owl "TransitiveProperty") = .trp := rfl
@[simp] theorem mk_allDiff : mk (.owl "AllDifferent") = .allDiff := rfl
@[simp] theorem mk_adc : mk (.owl "AllDisjointClasses") = .adc := rfl
@[simp] theorem mk_adp : mk (.owl "AllDisjointProperties") = .adp := rfl
@[simp] theorem mk_restriction : mk (.owl "Restriction") = .top := rfl
@[simp] theorem mk_ontology : mk (.owl "Ontology") = .top := rfl
@[simp] theorem mk_annotationProperty : mk (.owl "AnnotationProperty") = .top := rfl
@[simp] theorem mk_npa : mk (.owl "NegativePropertyAssertion") = .top := rfl
@[simp] theorem mk_axiom : mk (.owl "Axiom") = .top := rfl
@[simp] theorem mk_annotation : mk (.owl "Annotation") = .top := rfl
@[simp] theorem mk_datatype : mk (.rdfs "Datatype") = .top := rfl
@[simp] theorem mk_thing : mk (.owl "Thing") = .none := rfl
@[simp] theorem mk_nothing : mk (.owl "Nothing") = .none := rfl
@[simp] theorem mk_user (s : String) : mk (.user s) = .none := rfl
@[simp] theorem mk_xsd (s : String) : mk (.xsd s) = .none := rfl
@[simp] theorem mk_rdf (s : String) : mk (.rdf s) = .none := rfl

theorem mk_rdfs {s : String} (h : s ≠ "Datatype") : mk (.rdfs s) = .none := by
  unfold mk; split <;> simp_all

theorem typ_meta {i : IRI} {m : MK} (h : mk i = m) (hm : m ≠ .none) (x : E c) :
    typ c x (.ent i) ↔ metaSem c m x := by
  simp [typ, h, hm]

theorem typ_none {i : IRI} (h : mk i = .none) (x : E c) : typ c x (.ent i) ↔ cext1Ent c i x := by
  simp [typ, h]

theorem typ_of_nonMeta {e : E c} (h : nonMeta c e) (x : E c) : typ c x e ↔ ext1 c e x := by
  cases e with
  | ent i => have := h i rfl; simp [typ, ext1, this]
  | _ => rfl

theorem nonMeta_of_ne_ent {e : E c} (h : ∀ i, e ≠ .ent i) : nonMeta c e :=
  fun i he => absurd he (h i)

@[simp] theorem typ_ce (x : E c) (CE : ClassExpr) : typ c x (.ce CE) ↔ cx c CE x := Iff.rfl
@[simp] theorem typ_dr (x : E c) (DR : DataRange) : typ c x (.dr DR) ↔ dx c DR x := Iff.rfl

theorem typ_thing (x : E c) : typ c x (.ent V.owlThing) ↔ isObj c x := by
  rw [typ_none (i := V.owlThing) rfl]
  cases x with
  | obj o => simp [cext1Ent, isObj, c.J.cls_thing]
  | dat d => simp [cext1Ent, isObj]
  | _ => simp [cext1Ent, isObj]

theorem typ_nothing (x : E c) : ¬ typ c x (.ent V.owlNothing) := by
  rw [typ_none (i := V.owlNothing) rfl]
  cases x with
  | obj o => simp [cext1Ent, c.J.cls_nothing]
  | dat d => simp [cext1Ent]
  | _ => simp [cext1Ent]

theorem cext1Ent_thing (x : E c) : cext1Ent c V.owlThing x ↔ isObj c x := by
  have := typ_thing (c := c) x; rwa [typ_none (i := V.owlThing) rfl] at this

/-! ## Properties -/

theorem isObjPropI_user {i : IRI} (h : isObjPropI c i) : ∃ s, i = .user s := by
  cases i <;> simp_all [isObjPropI, IRI.isReserved]

theorem isDataPropI_user {i : IRI} (h : isDataPropI c i) : ∃ s, i = .user s := by
  cases i <;> simp_all [isDataPropI, IRI.isReserved]

theorem isProp_cases {e : E c} (h : isProp c e) :
    (∃ i, e = .ent i ∧ ∃ s, i = .user s) ∨ ∃ P, e = .invP P := by
  rcases h with h | h
  · cases e with
    | ent i => exact Or.inl ⟨i, rfl, isObjPropI_user h⟩
    | invP P => exact Or.inr ⟨P, rfl⟩
    | _ => exact absurd h id
  · cases e with
    | ent i => exact Or.inl ⟨i, rfl, isDataPropI_user h⟩
    | _ => exact absurd h id

/-- A property term reads as its extension. -/
theorem Tm_prop {p : E c} (h : isProp c p) (a b : E c) : Tm c a p b ↔ pext c p a b := by
  rcases isProp_cases h with ⟨i, rfl, s, rfl⟩ | ⟨P, rfl⟩
  · simp [Tm_ent, pext]
  · rfl

theorem isObjProp_not_data {e : E c} (h : isObjProp c e) : ¬ isDataProp c e := by
  cases e with
  | ent i => intro hd; exact hd.2.1 h.2
  | _ => simp [isDataProp]

theorem isDataProp_not_obj {e : E c} (h : isDataProp c e) : ¬ isObjProp c e :=
  fun ho => isObjProp_not_data ho h

theorem pextI_obj {i : IRI} (h : (i, Kind.objectProperty) ∈ c.O.uses) (a b : E c) :
    pextI c i a b ↔ opRel c i a b := by
  simp [pextI, h]

theorem pextI_data {i : IRI} (h1 : (i, Kind.objectProperty) ∉ c.O.uses)
    (h2 : (i, Kind.dataProperty) ∈ c.O.uses) (a b : E c) : pextI c i a b ↔ dpRel c i a b := by
  simp [pextI, h1, h2]

/-- An object property term relates two objects. -/
theorem pext_obj {p a b : E c} (hp : isObjProp c p) (h : pext c p a b) :
    ∃ x y, a = .obj x ∧ b = .obj y := by
  cases p with
  | ent i =>
    rw [pext, pextI_obj hp.2] at h
    cases a <;> cases b <;> simp_all [opRel]
  | invP P =>
    obtain ⟨-, h⟩ := h
    rw [pextI_obj hp.2] at h
    cases a <;> cases b <;> simp_all [opRel]
  | _ => exact absurd hp id

/-- A data property term relates an object to a data value. -/
theorem pext_data {p a b : E c} (hp : isDataProp c p) (h : pext c p a b) :
    ∃ x d, a = .obj x ∧ b = .dat d := by
  cases p with
  | ent i =>
    rw [pext, pextI_data hp.2.1 hp.2.2] at h
    cases a <;> cases b <;> simp_all [dpRel]
  | _ => exact absurd hp id

theorem pext_subj {p a b : E c} (hp : isProp c p) (h : pext c p a b) : isObj c a := by
  rcases hp with hp | hp
  · obtain ⟨x, y, rfl, rfl⟩ := pext_obj hp h; trivial
  · obtain ⟨x, d, rfl, rfl⟩ := pext_data hp h; trivial

/-! ## Lists -/

theorem listVal_ne_nil_lst {l l' : List (E c)} (h : listVal c l = .lst l') : l = l' ∧ l' ≠ [] := by
  cases l with
  | nil => simp [listVal] at h
  | cons e l => simp only [listVal, Dom.lst.injEq] at h; exact ⟨h, by rw [← h]; simp⟩

theorem listVal_cons (e : E c) (l : List (E c)) : listVal c (e :: l) = .lst (e :: l) := rfl

theorem listVal_eq_nil {l : List (E c)} (h : listVal c l = .ent (.rdf "nil")) : l = [] := by
  cases l with
  | nil => rfl
  | cons => simp [listVal] at h

theorem listVal_inj {l l' : List (E c)} (h : listVal c l = listVal c l') : l = l' := by
  cases l with
  | nil => exact (listVal_eq_nil h.symm).symm
  | cons e l =>
    rw [listVal_cons] at h
    exact (listVal_ne_nil_lst h.symm).1.symm

end Sound
end Full
end OwlRlPr1
