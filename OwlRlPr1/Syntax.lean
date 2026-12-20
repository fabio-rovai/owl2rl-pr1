/-!
# The structural fragment

Only what the counterexample and its repair need: named classes, object and
data properties, named and anonymous individuals, declarations, `HasKey`, the
four assertion forms Theorem PR1 allows in `O2`, and the three annotation
axioms PR1 excludes from `O1`.

Every construct here is in OWL 2 RL. The RL grammar (Profiles §4.2.5) is

    HasKey := 'HasKey' '(' axiomAnnotations subClassExpression
              '(' { ObjectPropertyExpression } ')' '(' { DataPropertyExpression } ')' ')'
    ClassAssertion := 'ClassAssertion' '(' axiomAnnotations superClassExpression Individual ')'

and a named class is both a `subClassExpression` and a `superClassExpression`.
The complete RL grammar (Profiles §6.3) keeps

    Individual := NamedIndividual | AnonymousIndividual

whereas EL and QL say "does not support anonymous individuals" and set
`Individual := NamedIndividual` (Profiles §2.2.1, §3.2.1).
`FunctionalObjectProperty` is an RL axiom as in the structural specification
(Profiles §4.2.5, "OWL 2 RL axioms about property expressions are as in the
structural specification"); the fragment has no property chains or transitive
properties, so every object property is simple and the global restriction on
functional properties (Structural Spec §11.2) holds.
https://www.w3.org/TR/owl2-profiles/
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1

/-- IRIs that an ontology may use as entity names. The reserved RDF, RDFS and
OWL vocabulary lives in a separate type (`Reserved`, in `RDF.lean`), so no
entity name can collide with it. `C`, `dp`, `op`, `a`, `b`, `n` are the names
the examples use (`c`, `d` and `f` are the extra names of the third
example); `other k` is an unbounded supply of further IRIs, so an
interpretation must interpret infinitely many names, not only the mentioned
ones. -/
inductive IRI where
  | C | dp | op | a | b | n | c | d | f
  | other (k : Nat)
  deriving DecidableEq, Repr

/-- Node IDs of anonymous individuals (`_:x` in the functional syntax). -/
inductive NodeID where
  | x
  | other (k : Nat)
  deriving DecidableEq, Repr

/-- Literals. `one` is `"1"` and `two` is `"2"` (both `xsd:string`, which is
what an untyped literal without a language tag abbreviates); `other k` stands
for every further literal. -/
inductive Lit where
  | one | two
  | other (k : Nat)
  deriving DecidableEq, Repr

/-- An individual is named (an IRI) or anonymous (a node ID). -/
inductive Individual where
  | named (i : IRI)
  | anon (x : NodeID)
  deriving DecidableEq, Repr

/-- The axioms of the fragment. Class and property expressions are names, so
`hasKey c ops dps` is `HasKey( c ( ops ) ( dps ) )`. -/
inductive Axiom where
  | declClass (c : IRI)
  | declObjectProperty (p : IRI)
  | declDataProperty (p : IRI)
  | declAnnotationProperty (p : IRI)
  | declNamedIndividual (i : IRI)
  | hasKey (c : IRI) (ops dps : List IRI)
  | functionalObjectProperty (p : IRI)
  | classAssertion (c : IRI) (x : Individual)
  | objectPropertyAssertion (p : IRI) (x y : Individual)
  | dataPropertyAssertion (p : IRI) (x : Individual) (v : Lit)
  | sameIndividual (xs : List Individual)
  | subAnnotationPropertyOf (ap1 ap2 : IRI)
  | annotationPropertyDomain (ap u : IRI)
  | annotationPropertyRange (ap u : IRI)
  deriving Repr

/-- An ontology without an ontology IRI and without imports: a list of axioms. -/
abbrev Ontology := List Axiom

/-- The types of entity an IRI can be used as, within the fragment. -/
inductive Kind where
  | cls | objectProperty | dataProperty | annotationProperty | individual
  deriving DecidableEq, Repr

/-- The named-entity uses of an individual. -/
def Individual.uses : Individual → List (IRI × Kind)
  | .named i => [(i, .individual)]
  | .anon _ => []

/-- Every (IRI, type of entity) pair an axiom uses, declarations included.
The `U` of `AnnotationPropertyDomain( AP U )` is a bare IRI, not an entity. -/
def Axiom.uses : Axiom → List (IRI × Kind)
  | .declClass c => [(c, .cls)]
  | .declObjectProperty p => [(p, .objectProperty)]
  | .declDataProperty p => [(p, .dataProperty)]
  | .declAnnotationProperty p => [(p, .annotationProperty)]
  | .declNamedIndividual i => [(i, .individual)]
  | .hasKey c ops dps =>
      (c, .cls) :: (ops.map fun p => (p, .objectProperty)) ++ (dps.map fun p => (p, .dataProperty))
  | .functionalObjectProperty p => [(p, .objectProperty)]
  | .classAssertion c x => (c, .cls) :: x.uses
  | .objectPropertyAssertion p x y => (p, .objectProperty) :: (x.uses ++ y.uses)
  | .dataPropertyAssertion p x _ => (p, .dataProperty) :: x.uses
  | .sameIndividual xs => xs.flatMap Individual.uses
  | .subAnnotationPropertyOf a1 a2 => [(a1, .annotationProperty), (a2, .annotationProperty)]
  | .annotationPropertyDomain ap _ => [(ap, .annotationProperty)]
  | .annotationPropertyRange ap _ => [(ap, .annotationProperty)]

/-- The (IRI, type) pairs an axiom declares. -/
def Axiom.decls : Axiom → List (IRI × Kind)
  | .declClass c => [(c, .cls)]
  | .declObjectProperty p => [(p, .objectProperty)]
  | .declDataProperty p => [(p, .dataProperty)]
  | .declAnnotationProperty p => [(p, .annotationProperty)]
  | .declNamedIndividual i => [(i, .individual)]
  | _ => []

def Ontology.uses (O : Ontology) : List (IRI × Kind) := O.flatMap Axiom.uses
def Ontology.decls (O : Ontology) : List (IRI × Kind) := O.flatMap Axiom.decls

/-- PR1, first hypothesis: "neither O1 nor O2 contains a IRI that is used for
more than one type of entity (i.e., no IRIs is used both as, say, a class and
an individual)". Stated over the finite list of uses, so it is decidable;
`PunningFree.unique` gives the unbounded form. -/
def PunningFree (O : Ontology) : Prop :=
  ∀ u ∈ O.uses, ∀ v ∈ O.uses, u.1 = v.1 → u.2 = v.2

instance (O : Ontology) : Decidable (PunningFree O) := by
  unfold PunningFree; exact inferInstance

theorem PunningFree.unique {O : Ontology} (h : PunningFree O) {i : IRI} {k₁ k₂ : Kind}
    (h₁ : (i, k₁) ∈ O.uses) (h₂ : (i, k₂) ∈ O.uses) : k₁ = k₂ :=
  h _ h₁ _ h₂ rfl

/-- Whether an axiom is one of the three annotation axioms PR1 excludes. -/
def Axiom.isAnnotationAxiom : Axiom → Bool
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- PR1, second hypothesis: "O1 does not contain SubAnnotationPropertyOf,
AnnotationPropertyDomain, and AnnotationPropertyRange axioms". -/
def NoAnnotationAxioms (O : Ontology) : Prop :=
  ∀ ax ∈ O, ax.isAnnotationAxiom = false

instance (O : Ontology) : Decidable (NoAnnotationAxioms O) := by
  unfold NoAnnotationAxioms; exact inferInstance

/-- PR1, third hypothesis, for one axiom: an assertion of one of the four
allowed forms, "for a, a1, ..., an named individuals". -/
def Axiom.isPR1Assertion : Axiom → Bool
  | .classAssertion _ (.named _) => true
  | .objectPropertyAssertion _ (.named _) (.named _) => true
  | .dataPropertyAssertion _ (.named _) _ => true
  | .sameIndividual xs => xs.all fun | .named _ => true | .anon _ => false
  | _ => false

def OnlyPR1Assertions (O : Ontology) : Prop :=
  ∀ ax ∈ O, ax.isPR1Assertion = true

instance (O : Ontology) : Decidable (OnlyPR1Assertions O) := by
  unfold OnlyPR1Assertions; exact inferInstance

/-- Structural Spec §9.5: "In each such axiom in an OWL ontology, m or n (or
both) MUST be larger than zero." -/
def KeysNonEmpty (O : Ontology) : Prop :=
  ∀ ax ∈ O, match ax with
    | .hasKey _ ops dps => ops ++ dps ≠ []
    | _ => True

instance (O : Ontology) : Decidable (KeysNonEmpty O) := by
  unfold KeysNonEmpty
  refine @List.decidableBAll _ _ (fun ax => ?_) O
  cases ax <;> simp only <;> exact inferInstance

/-- Structural Spec §5.8.1, the typing constraints of OWL 2 DL, for the
fragment: every IRI used as a class, an object property, a data property or an
annotation property is declared as one ("If an object property with an IRI I
occurs in some axiom in Ax, then I is declared in Ax as an object property",
and likewise for the others). Individuals need no declaration ("An IRI I can
be used as an individual in O even if I is not declared as an individual in
O"). The remaining clauses (no IRI declared as two kinds of property, or as a
class and a datatype) follow from `PunningFree`. -/
def TypingConstraints (O : Ontology) : Prop :=
  ∀ u ∈ O.uses, u.2 ≠ .individual → u ∈ O.decls

instance (O : Ontology) : Decidable (TypingConstraints O) := by
  unfold TypingConstraints; exact inferInstance

/-- The anonymous individuals an axiom mentions. -/
def Individual.anons : Individual → List NodeID
  | .named _ => []
  | .anon x => [x]

def Axiom.anons : Axiom → List NodeID
  | .classAssertion _ x => x.anons
  | .objectPropertyAssertion _ x y => x.anons ++ y.anons
  | .dataPropertyAssertion _ x _ => x.anons
  | .sameIndividual xs => xs.flatMap Individual.anons
  | _ => []

def Ontology.anons (O : Ontology) : List NodeID := O.flatMap Axiom.anons

/-- Whether an axiom is `ObjectPropertyAssertion( OPE _:x a )` or
`ObjectPropertyAssertion( OPE a _:x )` with `a` named. -/
def Axiom.linksAnonToNamed (x : NodeID) : Axiom → Bool
  | .objectPropertyAssertion _ (.anon y) (.named _) => y == x
  | .objectPropertyAssertion _ (.named _) (.anon y) => y == x
  | _ => false

/-- Whether an axiom is an object property assertion between two anonymous
individuals (an edge of the anonymous individual graph). -/
def Axiom.anonEdge : Axiom → Bool
  | .objectPropertyAssertion _ (.anon _) (.anon _) => true
  | _ => false

/-- Whether an anonymous individual occurs in a `SameIndividual` axiom (the
fragment has no `DifferentIndividuals`, negative assertions, `ObjectOneOf` or
`ObjectHasValue`). -/
def Axiom.anonInSame : Axiom → Bool
  | .sameIndividual xs => xs.any fun | .anon _ => true | .named _ => false
  | _ => false

/-- Structural Spec §11.2, "Restrictions on the Usage of Anonymous
Individuals", in a form that is sufficient and, when the anonymous individual
graph has no edges, exact:
* no anonymous individual occurs in `SameIndividual` (the other forbidden
  places are outside the fragment);
* there is no `ObjectPropertyAssertion` between two anonymous individuals, so
  the anonymous individual graph F has no edges: it is a forest whose trees are
  single vertices, and the "at most one assertion per edge" clause is vacuous;
* each such tree, that is each anonymous individual `_:x`, has "at most one
  assertion of the form ObjectPropertyAssertion( OPE _:x a ) or
  ObjectPropertyAssertion( OPE a _:x ) with a a named individual". -/
def AnonRestrictions (O : Ontology) : Prop :=
  (∀ ax ∈ O, ax.anonInSame = false) ∧
  (∀ ax ∈ O, ax.anonEdge = false) ∧
  (∀ x ∈ O.anons, (O.filter (Axiom.linksAnonToNamed x)).length ≤ 1)

instance (O : Ontology) : Decidable (AnonRestrictions O) := by
  unfold AnonRestrictions; exact inferInstance

/-- An OWL 2 RL ontology, within the fragment: the RL grammar holds by
construction (every class expression is a class name), so what is left to
check is the key restriction of §9.5, the OWL 2 DL typing constraints of
§5.8.1 and the anonymous-individual restrictions of §11.2. -/
def InRL (O : Ontology) : Prop :=
  KeysNonEmpty O ∧ TypingConstraints O ∧ AnonRestrictions O

instance (O : Ontology) : Decidable (InRL O) := by
  unfold InRL; exact inferInstance

/-- `InRL` without the typing constraints. PR1 requires every axiom of `O2` to
be an assertion, and an ontology whose only axioms are property or class
assertions cannot meet §5.8.1 (the property or class would have to be declared
in it). So for `O2` with a property assertion, this is the strongest version of
"O2 is an OWL 2 RL ontology" that PR1's own third hypothesis leaves
satisfiable. -/
def InRLUntyped (O : Ontology) : Prop :=
  KeysNonEmpty O ∧ AnonRestrictions O

instance (O : Ontology) : Decidable (InRLUntyped O) := by
  unfold InRLUntyped; exact inferInstance

/-- The hypotheses of Theorem PR1 that the fragment can express, with `O2`
read as `InRLUntyped` (see there). -/
structure PR1Hyp (O1 O2 : Ontology) : Prop where
  rl1 : InRL O1
  rl2 : InRLUntyped O2
  pun1 : PunningFree O1
  pun2 : PunningFree O2
  noAnn1 : NoAnnotationAxioms O1
  asserts2 : OnlyPR1Assertions O2

/-- The same hypotheses with `O2` required to meet the OWL 2 DL typing
constraints too, that is, to be an OWL 2 RL ontology in the full sense. -/
structure PR1HypStrict (O1 O2 : Ontology) : Prop extends PR1Hyp O1 O2 where
  typed2 : TypingConstraints O2

end OwlRlPr1
