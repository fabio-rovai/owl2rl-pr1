import OwlRlPr1.Full.Statement

/-!
# A model of all 78 rules for "safe" graphs

For a graph `G` that passes a decidable check (`Safe`), the structure
`model D G` satisfies every instance of every rule of Tables 4-9 for the
datatype map `D`, and every triple of `G` under both readings of blank
nodes. It is the tool for two kinds of statement:

* non-vacuity: R ∪ FO(RDF(O)) is satisfiable for an RL ontology O
  (`Full/NonVacuity.lean`);
* first-order non-entailment: a triple that is false in `model D G` is not
  entailed by FO(G) ∪ R, which refutes the "if" direction of PR1 and shows
  which repairs are needed (`Full/Findings.lean`).

The domain is the data values of D and the RDF terms. A literal with a data
value denotes the value (so dt-eq and dt-diff hold), every other term denotes
itself. `T(s, p, o)` is read by the kind of `p`:

* `owl:sameAs` is identity and `owl:differentFrom` is difference, so the
  equality rules of Table 4 hold;
* `rdf:type` is true except for `owl:Nothing`, the property characteristics,
  the `owl:All...` classes (never), the RL datatypes (exactly the values in
  the value space), and the other reserved classes (exactly the triples of
  `G`);
* `rdfs:subClassOf` and `owl:equivalentClass` are inclusion and equality of
  those `rdf:type` extensions;
* `rdfs:subPropertyOf` and `owl:equivalentProperty` are identity;
* the vocabulary of the rules with a `false` head or a `sameAs` head that
  could fire (`rdfs:domain`, `owl:hasKey`, `owl:onClass`, ...) is never true;
* the other reserved predicates hold exactly of the triples of `G`;
* every other predicate (user IRIs, blank nodes, literals) is true of
  everything.

`Safe G` checks that `G` only uses this vocabulary in ways the structure
satisfies.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace SafeModel

/-- Reserved predicates that are never true. -/
def falsePreds : List IRI :=
  [.rdfs "domain", .rdfs "range", .owl "propertyChainAxiom", .owl "propertyDisjointWith",
   .owl "inverseOf", .owl "hasKey", .owl "sourceIndividual", .owl "complementOf",
   .owl "maxCardinality", .owl "onClass", .owl "disjointWith", .owl "members",
   .owl "distinctMembers"]

/-- Classes with no instance. -/
def falseTypes : List IRI :=
  [V.owlNothing, .owl "FunctionalProperty", .owl "InverseFunctionalProperty",
   .owl "IrreflexiveProperty", .owl "SymmetricProperty", .owl "AsymmetricProperty",
   .owl "TransitiveProperty", .owl "AllDifferent", .owl "AllDisjointClasses",
   .owl "AllDisjointProperties"]

/-- Reserved classes with every element as an instance. -/
def trueTypes : List IRI :=
  [V.owlThing, .owl "Class", .rdfs "Datatype", .owl "AnnotationProperty", V.rdfsLiteral]

/-- Kinds of predicate. -/
inductive PK where
  | same | diff | type | sco | eqc | idp | none | syn | free
  deriving DecidableEq

def predKind (i : IRI) : PK :=
  if i = .owl "sameAs" then .same
  else if i = .owl "differentFrom" then .diff
  else if i = .rdf "type" then .type
  else if i = .rdfs "subClassOf" then .sco
  else if i = .owl "equivalentClass" then .eqc
  else if i = .rdfs "subPropertyOf" ∨ i = .owl "equivalentProperty" then .idp
  else if i ∈ falsePreds then .none
  else if i.isReserved then .syn
  else .free

/-- Kinds of class. -/
inductive TK where
  | none | dt | syn | all
  deriving DecidableEq

def typeKind (i : IRI) : TK :=
  if i ∈ falseTypes then .none
  else if i ∈ rlDatatypes ∧ i ≠ V.rdfsLiteral then .dt
  else if i.isReserved ∧ i ∉ trueTypes then .syn
  else .all

variable (D : DatatypeMap) (G : Graph)

/-- The domain: data values and RDF terms. -/
inductive SD (Val : Type) where
  | val (v : Val)
  | node (n : Node)

/-- The denotation of a term. -/
def cst : Node → SD D.Val
  | .lit lt => match D.value lt with
    | some v => .val v
    | none => .node (.lit lt)
  | .iri i => .node (.iri i)
  | .bnode b => .node (.bnode b)

/-- `(s, p, o)` is the image of a triple of `G`. -/
def inG (s p o : SD D.Val) : Prop := ∃ t ∈ G, cst D t.s = s ∧ cst D t.p = p ∧ cst D t.o = o

/-- `T(s, rdf:type, o)`. -/
def typeOK (s o : SD D.Val) : Prop :=
  match o with
  | .node (.iri i) =>
    match typeKind i with
    | .none => False
    | .dt => ∃ v, s = .val v ∧ D.ndt i = true ∧ D.vs i v
    | .syn => inG D G s (.node (.iri (.rdf "type"))) o
    | .all => True
  | _ => True

/-- The predicate T. -/
def T (s p o : SD D.Val) : Prop :=
  match p with
  | .node (.iri i) =>
    match predKind i with
    | .same => s = o
    | .diff => s ≠ o
    | .type => typeOK D G s o
    | .sco => ∀ x, typeOK D G x s → typeOK D G x o
    | .eqc => ∀ x, typeOK D G x s ↔ typeOK D G x o
    | .idp => s = o
    | .none => False
    | .syn => inG D G s p o
    | .free => True
  | _ => True

/-- The structure. -/
@[reducible] def model : Structure where
  D := SD D.Val
  T := T D G
  const := cst D

/-! ## Safety -/

/-- Every element is an instance of the denotation of `n`. -/
def freeNode : Node → Bool
  | .iri i => !i.isReserved || trueTypes.contains i
  | _ => true

/-- The denotation of `n` is a predicate true of everything. -/
def freePred : Node → Bool
  | .iri i => !i.isReserved
  | _ => true

def synCheck (i : IRI) (t : Triple) : Bool :=
  (if i = .owl "intersectionOf" ∨ i = .owl "unionOf" ∨ i = .owl "someValuesFrom" ∨
      i = .owl "hasValue" ∨ i = .owl "oneOf" then freeNode t.s else true) &&
  (if i = .owl "allValuesFrom" then freeNode t.s && freeNode t.o else true) &&
  (if i = .owl "onProperty" then freePred t.o else true) &&
  (if i = .rdf "first" then freeNode t.o else true)

/-- A triple the structure satisfies, used only in ways the rules preserve. -/
def tripleSafe (t : Triple) : Bool :=
  match t.p with
  | .iri i =>
    match predKind i with
    | .same => t.s == t.o
    | .diff => false
    | .type => match t.o with
      | .iri j => match typeKind j with
        | .none | .dt => false
        | _ => true
      | _ => true
    | .sco => freeNode t.o
    | .eqc => freeNode t.s && freeNode t.o
    | .idp => t.s == t.o
    | .none => false
    | .syn => synCheck i t
    | .free => true
  | _ => true

/-- The safety check. -/
def Safe : Bool := G.all tripleSafe

/-! ## Evaluation lemmas -/

variable {D G}

@[simp] theorem cst_iri (i : IRI) : cst D (.iri i) = .node (.iri i) := rfl
@[simp] theorem cst_bnode (b : BNode) : cst D (.bnode b) = .node (.bnode b) := rfl

theorem cst_eq_iri {n : Node} {i : IRI} (h : cst D n = .node (.iri i)) : n = .iri i := by
  cases n with
  | iri j => simp only [cst, SD.node.injEq, Node.iri.injEq] at h; rw [h]
  | bnode b => simp [cst] at h
  | lit lt =>
    simp only [cst] at h
    split at h <;> simp at h

theorem freeNode_typeOK {n : Node} (h : freeNode n = true) (x : SD D.Val) :
    typeOK D G x (cst D n) := by
  cases n with
  | bnode b => trivial
  | lit lt =>
    simp only [cst]
    split <;> trivial
  | iri i =>
    simp only [freeNode, Bool.or_eq_true, Bool.not_eq_true'] at h
    show typeOK D G x (.node (.iri i))
    have hk : typeKind i = .all := by
      rcases h with h | h
      · cases i <;> simp_all [typeKind, IRI.isReserved, falseTypes, rlDatatypes, V.owlNothing, V.rdfsLiteral]
      · simp only [trueTypes, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [typeOK, hk]

theorem freePred_T {n : Node} (h : freePred n = true) (s o : SD D.Val) :
    T D G s (cst D n) o := by
  cases n with
  | bnode b => trivial
  | lit lt =>
    simp only [cst]
    split <;> trivial
  | iri i =>
    simp only [freePred, Bool.not_eq_true'] at h
    have hk : predKind i = .free := by
      cases i <;> simp_all [predKind, IRI.isReserved, falsePreds]
    show T D G s (.node (.iri i)) o
    simp only [T, hk]

/-- The predicate kinds the rules use. -/
theorem pk_sameAs : predKind (.owl "sameAs") = .same := by decide
theorem pk_differentFrom : predKind (.owl "differentFrom") = .diff := by decide
theorem pk_type : predKind (.rdf "type") = .type := by decide
theorem pk_sco : predKind (.rdfs "subClassOf") = .sco := by decide
theorem pk_eqc : predKind (.owl "equivalentClass") = .eqc := by decide
theorem pk_spo : predKind (.rdfs "subPropertyOf") = .idp := by decide
theorem pk_eqp : predKind (.owl "equivalentProperty") = .idp := by decide

theorem pk_none {i : IRI} (h : i ∈ falsePreds) : predKind i = .none := by
  simp only [falsePreds, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem tk_none {i : IRI} (h : i ∈ falseTypes) : typeKind i = .none := by
  simp only [typeKind, h, if_true]

@[simp] theorem T_sameAs (s o : SD D.Val) : T D G s (.node (.iri (.owl "sameAs"))) o ↔ s = o := by
  simp only [T, pk_sameAs]
@[simp] theorem T_differentFrom (s o : SD D.Val) :
    T D G s (.node (.iri (.owl "differentFrom"))) o ↔ s ≠ o := by
  simp only [T, pk_differentFrom]
@[simp] theorem T_type (s o : SD D.Val) : T D G s (.node (.iri (.rdf "type"))) o ↔ typeOK D G s o := by
  simp only [T, pk_type]
@[simp] theorem T_sco (s o : SD D.Val) :
    T D G s (.node (.iri (.rdfs "subClassOf"))) o ↔ ∀ x, typeOK D G x s → typeOK D G x o := by
  simp only [T, pk_sco]
@[simp] theorem T_eqc (s o : SD D.Val) :
    T D G s (.node (.iri (.owl "equivalentClass"))) o ↔ ∀ x, typeOK D G x s ↔ typeOK D G x o := by
  simp only [T, pk_eqc]
@[simp] theorem T_spo (s o : SD D.Val) : T D G s (.node (.iri (.rdfs "subPropertyOf"))) o ↔ s = o := by
  simp only [T, pk_spo]
@[simp] theorem T_eqp (s o : SD D.Val) :
    T D G s (.node (.iri (.owl "equivalentProperty"))) o ↔ s = o := by
  simp only [T, pk_eqp]

theorem T_none {i : IRI} (h : i ∈ falsePreds) (s o : SD D.Val) : ¬ T D G s (.node (.iri i)) o := by
  simp only [T, pk_none h]; exact id

theorem typeOK_none {i : IRI} (h : i ∈ falseTypes) (s : SD D.Val) :
    ¬ typeOK D G s (.node (.iri i)) := by
  simp only [typeOK, tk_none h]; exact id

theorem typeOK_all {i : IRI} (h : typeKind i = .all) (s : SD D.Val) : typeOK D G s (.node (.iri i)) := by
  simp only [typeOK, h]

/-- A syntactic predicate holds only of images of triples of `G`. -/
theorem T_syn {i : IRI} (h : predKind i = .syn) {s o : SD D.Val} (hT : T D G s (.node (.iri i)) o) :
    ∃ t ∈ G, t.p = .iri i ∧ cst D t.s = s ∧ cst D t.o = o := by
  simp only [T, h] at hT
  obtain ⟨t, ht, hs, hp, ho⟩ := hT
  exact ⟨t, ht, cst_eq_iri hp, hs, ho⟩

theorem safe_mem (hS : Safe G = true) {t : Triple} (ht : t ∈ G) : tripleSafe t = true :=
  List.all_eq_true.1 hS t ht

/-- What safety gives for a triple with a syntactic predicate. -/
theorem safe_syn (hS : Safe G = true) {t : Triple} {i : IRI} (ht : t ∈ G) (hp : t.p = .iri i)
    (hk : predKind i = .syn) : synCheck i t = true := by
  have := safe_mem hS ht
  simp only [tripleSafe, hp, hk] at this
  exact this

theorem pk_syn_of (i : IRI) (hr : i.isReserved = true) (hn : i ∉ falsePreds)
    (h1 : i ≠ .owl "sameAs") (h2 : i ≠ .owl "differentFrom") (h3 : i ≠ .rdf "type")
    (h4 : i ≠ .rdfs "subClassOf") (h5 : i ≠ .owl "equivalentClass")
    (h6 : i ≠ .rdfs "subPropertyOf") (h7 : i ≠ .owl "equivalentProperty") : predKind i = .syn := by
  simp [predKind, h1, h2, h3, h4, h5, h6, h7, hn, hr]

theorem pk_first : predKind (.rdf "first") = .syn := by decide
theorem pk_intersectionOf : predKind (.owl "intersectionOf") = .syn := by decide
theorem pk_unionOf : predKind (.owl "unionOf") = .syn := by decide
theorem pk_someValuesFrom : predKind (.owl "someValuesFrom") = .syn := by decide
theorem pk_allValuesFrom : predKind (.owl "allValuesFrom") = .syn := by decide
theorem pk_hasValue : predKind (.owl "hasValue") = .syn := by decide
theorem pk_oneOf : predKind (.owl "oneOf") = .syn := by decide
theorem pk_onProperty : predKind (.owl "onProperty") = .syn := by decide

/-- Subjects of the "class-building" syntactic predicates are free. -/
theorem subject_free (hS : Safe G = true) {i : IRI}
    (hi : i = .owl "intersectionOf" ∨ i = .owl "unionOf" ∨ i = .owl "someValuesFrom" ∨
      i = .owl "hasValue" ∨ i = .owl "oneOf" ∨ i = .owl "allValuesFrom")
    {s o : SD D.Val} (hT : T D G s (.node (.iri i)) o) (x : SD D.Val) : typeOK D G x s := by
  have hk : predKind i = .syn := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t, ht, hp, hs, -⟩ := T_syn hk hT
  have hc := safe_syn hS ht hp hk
  rw [← hs]
  apply freeNode_typeOK
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [synCheck]

theorem avf_object_free (hS : Safe G = true) {s o : SD D.Val}
    (hT : T D G s (.node (.iri (.owl "allValuesFrom"))) o) (x : SD D.Val) : typeOK D G x o := by
  obtain ⟨t, ht, hp, -, ho⟩ := T_syn pk_allValuesFrom hT
  have hc := safe_syn hS ht hp pk_allValuesFrom
  rw [← ho]
  apply freeNode_typeOK
  simp_all [synCheck]

theorem first_object_free (hS : Safe G = true) {s o : SD D.Val}
    (hT : T D G s (.node (.iri (.rdf "first"))) o) (x : SD D.Val) : typeOK D G x o := by
  obtain ⟨t, ht, hp, -, ho⟩ := T_syn pk_first hT
  have hc := safe_syn hS ht hp pk_first
  rw [← ho]
  apply freeNode_typeOK
  simp_all [synCheck]

theorem onProperty_free (hS : Safe G = true) {s p : SD D.Val}
    (hT : T D G s (.node (.iri (.owl "onProperty"))) p) (u y : SD D.Val) : T D G u p y := by
  obtain ⟨t, ht, hp, -, ho⟩ := T_syn pk_onProperty hT
  have hc := safe_syn hS ht hp pk_onProperty
  rw [← ho]
  apply freePred_T
  simp_all [synCheck]

/-! ## Atoms -/

/-- How a rule atom evaluates in the structure. -/
theorem holds_tr (σ : Var → SD D.Val) (s p o : Term) :
    (Rules.tr s p o).holds (model D G) σ ↔
      T D G (s.eval (model D G) σ) (p.eval (model D G) σ) (o.eval (model D G) σ) := Iff.rfl

@[simp] theorem eval_var (σ : Var → SD D.Val) (x : Var) :
    (Term.var x).eval (model D G) σ = σ x := rfl
@[simp] theorem eval_c (σ : Var → SD D.Val) (i : IRI) :
    (Rules.c i).eval (model D G) σ = .node (.iri i) := rfl
@[simp] theorem eval_v (σ : Var → SD D.Val) (s : String) :
    (Rules.v s).eval (model D G) σ = σ (.v s) := rfl
@[simp] theorem eval_vi (σ : Var → SD D.Val) (s : String) (k : Nat) :
    (Rules.vi s k).eval (model D G) σ = σ (.i s k) := rfl
@[simp] theorem eval_lit (σ : Var → SD D.Val) (lt : Literal) :
    (Rules.lit lt).eval (model D G) σ = cst D (.lit lt) := rfl

/-- Every element of a `LIST` is the object of an `rdf:first` atom in it. -/
theorem listGo_first (tag : String) :
    ∀ (es : List Term) (h : Term) (k : Nat), ∀ e ∈ es,
      ∃ h', Rules.tr h' Rules.rdfFirst e ∈ Rules.listGo tag h k es
  | [], _, _, e, he => absurd he (List.not_mem_nil)
  | [e'], h, _, e, he => by
    simp only [List.mem_singleton] at he; subst he
    exact ⟨h, by simp [Rules.listGo]⟩
  | e1 :: e2 :: es, h, k, e, he => by
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨h, by simp [Rules.listGo]⟩
    · obtain ⟨h', hm⟩ := listGo_first tag (e2 :: es) (.var (.cell tag k)) (k + 1) e
        (by simpa using he)
      exact ⟨h', by simp only [Rules.listGo, List.mem_cons]; exact Or.inr (Or.inr hm)⟩

theorem mem_idx {s : String} {n : Nat} {t : Term} (h : t ∈ Rules.idx s n) :
    ∃ k, t = Rules.vi s k := by
  simp only [Rules.idx, List.mem_map, List.mem_range] at h
  obtain ⟨k, -, rfl⟩ := h
  exact ⟨k + 1, rfl⟩

/-- A list element of a `LIST` in the body is free. -/
theorem list_elem_free (hS : Safe G = true) {r : Rule} {σ : Var → SD D.Val}
    (hb : ∀ a ∈ r.body, a.holds (model D G) σ) {tag : String} {h : Term} {es : List Term}
    (hsub : ∀ a ∈ Rules.LIST tag h es, a ∈ r.body) {e : Term} (he : e ∈ es) (x : SD D.Val) :
    typeOK D G x (e.eval (model D G) σ) := by
  obtain ⟨h', hm⟩ := listGo_first tag es h 2 e he
  have := hb _ (hsub _ hm)
  exact first_object_free hS this x

end SafeModel
end Full
end OwlRlPr1
