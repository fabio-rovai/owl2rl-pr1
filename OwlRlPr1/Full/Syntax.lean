/-!
# The structural specification of OWL 2, in full

OWL 2 Web Ontology Language Structural Specification and Functional-Style
Syntax (Second Edition), W3C Recommendation 11 December 2012,
https://www.w3.org/TR/owl2-syntax/. Every production of the functional-style
grammar that an OWL 2 ontology can use is a constructor here, so that the
Direct Semantics (`Full/Direct.lean`) and the mapping to RDF
(`Full/RDF.lean`) can be stated for the whole language and OWL 2 RL can be
carved out of it by predicates (`Full/RLGrammar.lean`).

Why one syntax with sort predicates rather than three RL inductives. Profiles
§4.2 (https://www.w3.org/TR/owl2-profiles/#Profile_Specification_3): "OWL 2
RL is defined not only in terms of the set of supported constructs, but it
also restricts the places in which these constructs can be used", and §4.2.5:
"OWL 2 RL redefines all axioms of the structural specification ... that
refer to class expressions. In particular, it restricts various class axioms
to use the appropriate form of class expressions (i.e., one of
subClassExpression, superClassExpression, or equivClassExpression)". The
profile is a restriction of one language, the Direct Semantics and the RDF
mapping are defined once for that language, and Theorem PR1 compares an RL
ontology with its image under maps defined on all of OWL 2. Separate RL
inductives would need three copies of the semantics and the mapping and
coercions between them; predicates need none, and they are decidable.

Lists versus sets. Structural Specification §2.1: "By
default, all associations are sets; that is, the objects in them are
unordered and repetitions are disallowed." Associations are Lean lists here;
the set reading is imposed by `Ontology.WellFormed` (no repetitions), and the
order of a list is used only where the specification orders it (property
chains, the order of `T(SEQ ...)` in the RDF mapping).

Literals. §5.7: "Each literal consists of a lexical form, which is a string,
and a datatype", and "Literals of the form "abc@"^^rdf:PlainLiteral SHOULD be
abbreviated in functional-style syntax ontology documents to "abc"" (the
abbreviations "are purely syntactic shortcuts and are thus not reflected in
the structural specification"). So a literal is a pair (lexical form,
datatype IRI).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- IRIs. Structural Spec §2.4: "Two IRIs are structurally equivalent if and
only if their string representations are identical", and Table 2 declares
the prefixes `rdf:` <http://www.w3.org/1999/02/22-rdf-syntax-ns#>, `rdfs:`
<http://www.w3.org/2000/01/rdf-schema#>, `xsd:`
<http://www.w3.org/2001/XMLSchema#> and `owl:` <http://www.w3.org/2002/07/owl#>;
"IRIs with prefixes rdf:, rdfs:, xsd:, and owl: constitute the reserved
vocabulary of OWL 2".

An IRI with one of the four reserved prefixes is its local name under that
constructor; every other IRI is `user s`, with `s` its full string. The
encoding is injective on IRIs written canonically (a `user` string never
starts with a reserved prefix); a non-canonical `user` value is just one more
non-reserved IRI, and no definition or theorem depends on canonicity. -/
inductive IRI where
  | rdf (name : String)
  | rdfs (name : String)
  | xsd (name : String)
  | owl (name : String)
  | user (iri : String)
  deriving DecidableEq, Repr

/-- Whether an IRI is in the reserved vocabulary (§2.4). -/
def IRI.isReserved : IRI → Bool
  | .user _ => false
  | _ => true

namespace V
/-! The reserved IRIs that the grammar, the semantics, the mapping and the
rules mention. -/
def owlThing : IRI := .owl "Thing"
def owlNothing : IRI := .owl "Nothing"
def owlTopObjectProperty : IRI := .owl "topObjectProperty"
def owlBottomObjectProperty : IRI := .owl "bottomObjectProperty"
def owlTopDataProperty : IRI := .owl "topDataProperty"
def owlBottomDataProperty : IRI := .owl "bottomDataProperty"
def rdfsLiteral : IRI := .rdfs "Literal"
def rdfPlainLiteral : IRI := .rdf "PlainLiteral"
def rdfXMLLiteral : IRI := .rdf "XMLLiteral"
def xsdString : IRI := .xsd "string"
def xsdInteger : IRI := .xsd "integer"
def xsdNonNegativeInteger : IRI := .xsd "nonNegativeInteger"
def xsdBoolean : IRI := .xsd "boolean"
def owlReal : IRI := .owl "real"
def owlRational : IRI := .owl "rational"
end V

/-- Node IDs of anonymous individuals: `_:x` is `"x"`. -/
abbrev NodeID := String

/-- Literals (§5.7): "Each literal consists of a lexical form, which is a
string, and a datatype". `"abc"@en` is `⟨"abc@en", rdf:PlainLiteral⟩` and
`"abc"` is `⟨"abc@", rdf:PlainLiteral⟩`, as §5.7 spells them out. -/
structure Literal where
  lex : String
  dt : IRI
  deriving DecidableEq, Repr

/-- `Individual := NamedIndividual | AnonymousIndividual`,
`NamedIndividual := IRI`, `AnonymousIndividual := nodeID`. -/
inductive Individual where
  | named (i : IRI)
  | anon (x : NodeID)
  deriving DecidableEq, Repr

/-- `ObjectPropertyExpression := ObjectProperty | InverseObjectProperty`,
`InverseObjectProperty := 'ObjectInverseOf' '(' ObjectProperty ')'`.
`DataPropertyExpression := DataProperty` is a plain IRI throughout. -/
inductive OPE where
  | op (P : IRI)
  | inv (P : IRI)
  deriving DecidableEq, Repr

/-- `INV(OPE)` of Structural Spec §11.1: "If OPE is an object property OP,
then INV(OPE) = ObjectInverseOf( OP ). if OPE is of the form ObjectInverseOf(
OP ) for OP an object property, then INV(OPE) = OP." -/
def OPE.INV : OPE → OPE
  | .op P => .inv P
  | .inv P => .op P

/-- The named object property of an expression. -/
def OPE.name : OPE → IRI
  | .op P | .inv P => P

/-- Data ranges, §7:

    DataRange := Datatype | DataIntersectionOf | DataUnionOf | DataComplementOf |
                 DataOneOf | DatatypeRestriction
    DataIntersectionOf := 'DataIntersectionOf' '(' DataRange DataRange { DataRange } ')'
    DataUnionOf := 'DataUnionOf' '(' DataRange DataRange { DataRange } ')'
    DataComplementOf := 'DataComplementOf' '(' DataRange ')'
    DataOneOf := 'DataOneOf' '(' Literal { Literal } ')'
    DatatypeRestriction := 'DatatypeRestriction' '(' Datatype constrainingFacet
                           restrictionValue { constrainingFacet restrictionValue } ')'

The arities `DataRange DataRange { DataRange }` are checked by
`Ontology.WellFormed`. -/
inductive DataRange where
  | datatype (DT : IRI)
  | intersectionOf (DRs : List DataRange)
  | unionOf (DRs : List DataRange)
  | complementOf (DR : DataRange)
  | oneOf (lts : List Literal)
  | datatypeRestriction (DT : IRI) (fs : List (IRI × Literal))
  deriving Repr

/-- Class expressions, §8:

    ClassExpression := Class | ObjectIntersectionOf | ObjectUnionOf |
      ObjectComplementOf | ObjectOneOf | ObjectSomeValuesFrom | ObjectAllValuesFrom |
      ObjectHasValue | ObjectHasSelf | ObjectMinCardinality | ObjectMaxCardinality |
      ObjectExactCardinality | DataSomeValuesFrom | DataAllValuesFrom | DataHasValue |
      DataMinCardinality | DataMaxCardinality | DataExactCardinality
    ObjectMinCardinality := 'ObjectMinCardinality' '(' nonNegativeInteger
                            ObjectPropertyExpression [ ClassExpression ] ')'
    DataSomeValuesFrom := 'DataSomeValuesFrom' '(' DataPropertyExpression
                          { DataPropertyExpression } DataRange ')'

The optional `[ ClassExpression ]` and `[ DataRange ]` of the six
cardinality productions are two constructors each (`objectMinCardinality`
without, `objectMinCardinalityQ` with), because the Direct Semantics (Table
4) and the RDF mapping (Table 1) give the two forms separate rows. -/
inductive ClassExpr where
  | cls (C : IRI)
  | objectIntersectionOf (CEs : List ClassExpr)
  | objectUnionOf (CEs : List ClassExpr)
  | objectComplementOf (CE : ClassExpr)
  | objectOneOf (as : List Individual)
  | objectSomeValuesFrom (P : OPE) (CE : ClassExpr)
  | objectAllValuesFrom (P : OPE) (CE : ClassExpr)
  | objectHasValue (P : OPE) (a : Individual)
  | objectHasSelf (P : OPE)
  | objectMinCardinality (n : Nat) (P : OPE)
  | objectMaxCardinality (n : Nat) (P : OPE)
  | objectExactCardinality (n : Nat) (P : OPE)
  | objectMinCardinalityQ (n : Nat) (P : OPE) (CE : ClassExpr)
  | objectMaxCardinalityQ (n : Nat) (P : OPE) (CE : ClassExpr)
  | objectExactCardinalityQ (n : Nat) (P : OPE) (CE : ClassExpr)
  | dataSomeValuesFrom (Ps : List IRI) (DR : DataRange)
  | dataAllValuesFrom (Ps : List IRI) (DR : DataRange)
  | dataHasValue (P : IRI) (lt : Literal)
  | dataMinCardinality (n : Nat) (P : IRI)
  | dataMaxCardinality (n : Nat) (P : IRI)
  | dataExactCardinality (n : Nat) (P : IRI)
  | dataMinCardinalityQ (n : Nat) (P : IRI) (DR : DataRange)
  | dataMaxCardinalityQ (n : Nat) (P : IRI) (DR : DataRange)
  | dataExactCardinalityQ (n : Nat) (P : IRI) (DR : DataRange)
  deriving Repr

/-- `AnnotationValue := AnonymousIndividual | IRI | Literal` (§10.1). -/
inductive AnnotationValue where
  | anon (x : NodeID)
  | iri (i : IRI)
  | lit (lt : Literal)
  deriving DecidableEq, Repr

/-- `AnnotationSubject := IRI | AnonymousIndividual` (§10.2.1). -/
inductive AnnotationSubject where
  | iri (i : IRI)
  | anon (x : NodeID)
  deriving DecidableEq, Repr

/-- `Annotation := 'Annotation' '(' annotationAnnotations AnnotationProperty
AnnotationValue ')'`, `annotationAnnotations := { Annotation }` (§10.1). -/
inductive Annotation where
  | mk (anns : List Annotation) (AP : IRI) (av : AnnotationValue)
  deriving Repr

/-- `Entity := 'Class' '(' Class ')' | 'Datatype' '(' Datatype ')' |
'ObjectProperty' '(' ObjectProperty ')' | 'DataProperty' '(' DataProperty ')' |
'AnnotationProperty' '(' AnnotationProperty ')' | 'NamedIndividual' '('
NamedIndividual ')'` (§5.8). -/
inductive Entity where
  | cls (C : IRI)
  | datatype (DT : IRI)
  | objectProperty (P : IRI)
  | dataProperty (P : IRI)
  | annotationProperty (P : IRI)
  | namedIndividual (a : IRI)
  deriving DecidableEq, Repr

/-- Axioms, §9 and §10.2, without their `axiomAnnotations` (those are on
`AnnAxiom`):

    Axiom := Declaration | ClassAxiom | ObjectPropertyAxiom | DataPropertyAxiom |
             DatatypeDefinition | HasKey | Assertion | AnnotationAxiom

`SubObjectPropertyOf` has two constructors, for the two forms of
`subObjectPropertyExpression := ObjectPropertyExpression | propertyExpressionChain`,
because Table 6 of the Direct Semantics and Table 1 of the mapping give them
separate rows. -/
inductive Axiom where
  | declaration (e : Entity)
  | subClassOf (CE1 CE2 : ClassExpr)
  | equivalentClasses (CEs : List ClassExpr)
  | disjointClasses (CEs : List ClassExpr)
  | disjointUnion (C : IRI) (CEs : List ClassExpr)
  | subObjectPropertyOf (P1 P2 : OPE)
  | subObjectPropertyChainOf (chain : List OPE) (P : OPE)
  | equivalentObjectProperties (Ps : List OPE)
  | disjointObjectProperties (Ps : List OPE)
  | inverseObjectProperties (P1 P2 : OPE)
  | objectPropertyDomain (P : OPE) (CE : ClassExpr)
  | objectPropertyRange (P : OPE) (CE : ClassExpr)
  | functionalObjectProperty (P : OPE)
  | inverseFunctionalObjectProperty (P : OPE)
  | reflexiveObjectProperty (P : OPE)
  | irreflexiveObjectProperty (P : OPE)
  | symmetricObjectProperty (P : OPE)
  | asymmetricObjectProperty (P : OPE)
  | transitiveObjectProperty (P : OPE)
  | subDataPropertyOf (P1 P2 : IRI)
  | equivalentDataProperties (Ps : List IRI)
  | disjointDataProperties (Ps : List IRI)
  | dataPropertyDomain (P : IRI) (CE : ClassExpr)
  | dataPropertyRange (P : IRI) (DR : DataRange)
  | functionalDataProperty (P : IRI)
  | datatypeDefinition (DT : IRI) (DR : DataRange)
  | hasKey (CE : ClassExpr) (ops : List OPE) (dps : List IRI)
  | sameIndividual (as : List Individual)
  | differentIndividuals (as : List Individual)
  | classAssertion (CE : ClassExpr) (a : Individual)
  | objectPropertyAssertion (P : OPE) (a1 a2 : Individual)
  | negativeObjectPropertyAssertion (P : OPE) (a1 a2 : Individual)
  | dataPropertyAssertion (P : IRI) (a : Individual) (lt : Literal)
  | negativeDataPropertyAssertion (P : IRI) (a : Individual) (lt : Literal)
  | annotationAssertion (AP : IRI) (s : AnnotationSubject) (v : AnnotationValue)
  | subAnnotationPropertyOf (AP1 AP2 : IRI)
  | annotationPropertyDomain (AP : IRI) (U : IRI)
  | annotationPropertyRange (AP : IRI) (U : IRI)
  deriving Repr

/-- An axiom with its `axiomAnnotations := { Annotation }`. -/
structure AnnAxiom where
  anns : List Annotation := []
  ax : Axiom
  deriving Repr

/-- An ontology (§3.7):

    Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ]
                directlyImportsDocuments ontologyAnnotations axioms ')'
    directlyImportsDocuments := { 'Import' '(' IRI ')' }
    ontologyAnnotations := { Annotation }
    axioms := { Axiom }

`header` is the optional `ontologyIRI [ versionIRI ]`. Imports are the IRIs
of the directly imported documents only; the documents themselves are not
part of the structure, so the axiom closure of an ontology is its own axioms
exactly when `imports = []` (see `Ontology.NoImports`). -/
structure Ontology where
  header : Option (IRI × Option IRI) := none
  imports : List IRI := []
  annotations : List Annotation := []
  axioms : List AnnAxiom
  deriving Repr

/-- The ontology with no IRI, no imports, no annotations and these
unannotated axioms. -/
def Ontology.ofAxioms (l : List Axiom) : Ontology :=
  { axioms := l.map fun ax => { ax := ax } }

/-- The axioms with their annotations dropped. -/
def Ontology.axs (O : Ontology) : List Axiom := O.axioms.map AnnAxiom.ax

theorem Ontology.axs_ofAxioms (l : List Axiom) : (Ontology.ofAxioms l).axs = l := by
  simp [Ontology.ofAxioms, Ontology.axs, List.map_map, Function.comp_def]

/-- Direct Semantics §2.3.7 interprets "all axioms in the axiom closure of
O". Without imports the closure is `O.axs`. -/
def Ontology.NoImports (O : Ontology) : Prop := O.imports = []

instance (O : Ontology) : Decidable O.NoImports := by
  unfold Ontology.NoImports; exact inferInstance

end Full
end OwlRlPr1
