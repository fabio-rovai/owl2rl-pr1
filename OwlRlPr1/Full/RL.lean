import OwlRlPr1.Full.Uses

/-!
# OWL 2 RL membership, typing, punning and the global restrictions

Everything here is a decidable predicate on `Ontology`:

* `Ontology.WellFormed`: the arities and set conventions of the structural
  specification's productions;
* `Ontology.RLGrammar`: the OWL 2 RL grammar of Profiles §4.2;
* `Ontology.Typing`: the typing constraints of Structural Spec §5.8.1;
* `Ontology.NoPunning`: PR1's first hypothesis;
* `Ontology.GlobalRestrictions`: Structural Spec §11.2, including the
  restrictions on anonymous individuals;
* `Ontology.InRL`: an OWL 2 RL ontology, which by Profiles §4.2 ("each OWL 2
  RL ontology must satisfy the global restrictions on axioms defined in
  Section 11 of the structural specification") and the Conformance
  definition of an RL ontology document (an OWL 2 DL ontology that meets the
  RL grammar) is the conjunction of the four syntactic conditions;
* `Ontology.OverMap D`: the conditions of OWL 2 DL that depend on the
  datatype map (literals in VLT, datatypes in NDT).

The checks that need a fixpoint (simple properties, the property-hierarchy
order, forests of anonymous individuals) are computed with explicit fuel
bounded by the size of the ontology, so the kernel evaluates them.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-! ## The OWL 2 RL grammar, Profiles §4.2 -/

mutual
/-- RL data ranges, Profiles §4.2.4: "A data range expression is restricted
in OWL 2 RL to the predefined datatypes admitted in OWL 2 RL and the
intersection of data ranges. DataRange := Datatype | DataIntersectionOf". -/
def DataRange.isRL : DataRange → Bool
  | .datatype DT => rlDatatypes.contains DT
  | .intersectionOf DRs => DataRange.isRLAll DRs
  | _ => false
def DataRange.isRLAll : List DataRange → Bool
  | [] => true
  | DR :: DRs => DR.isRL && DataRange.isRLAll DRs
end

/-- `owl:Thing` as a class expression. -/
def ClassExpr.isThing : ClassExpr → Bool
  | .cls C => C == V.owlThing
  | _ => false

mutual
/-- Profiles §4.2.3:

    subClassExpression :=
        Class other than owl:Thing |
        subObjectIntersectionOf | subObjectUnionOf | ObjectOneOf |
        subObjectSomeValuesFrom | ObjectHasValue |
        DataSomeValuesFrom | DataHasValue
    subObjectIntersectionOf := 'ObjectIntersectionOf' '(' subClassExpression subClassExpression { subClassExpression } ')'
    subObjectUnionOf := 'ObjectUnionOf' '(' subClassExpression subClassExpression { subClassExpression } ')'
    subObjectSomeValuesFrom :=
        'ObjectSomeValuesFrom' '(' ObjectPropertyExpression subClassExpression ')' |
        'ObjectSomeValuesFrom' '(' ObjectPropertyExpression owl:Thing ')'

`DataSomeValuesFrom` is the structural production with an RL data range
(Profiles §4.2.4). -/
def ClassExpr.isSub : ClassExpr → Bool
  | .cls C => C != V.owlThing
  | .objectIntersectionOf CEs => ClassExpr.isSubAll CEs
  | .objectUnionOf CEs => ClassExpr.isSubAll CEs
  | .objectOneOf _ => true
  | .objectSomeValuesFrom _ CE => CE.isThing || CE.isSub
  | .objectHasValue _ _ => true
  | .dataSomeValuesFrom _ DR => DR.isRL
  | .dataHasValue _ _ => true
  | _ => false
def ClassExpr.isSubAll : List ClassExpr → Bool
  | [] => true
  | CE :: CEs => CE.isSub && ClassExpr.isSubAll CEs
end

mutual
/-- Profiles §4.2.3:

    superClassExpression :=
        Class other than owl:Thing |
        superObjectIntersectionOf | superObjectComplementOf |
        superObjectAllValuesFrom | ObjectHasValue | superObjectMaxCardinality |
        DataAllValuesFrom | DataHasValue | superDataMaxCardinality
    superObjectIntersectionOf := 'ObjectIntersectionOf' '(' superClassExpression superClassExpression { superClassExpression } ')'
    superObjectComplementOf := 'ObjectComplementOf' '(' subClassExpression ')'
    superObjectAllValuesFrom := 'ObjectAllValuesFrom' '(' ObjectPropertyExpression superClassExpression ')'
    superObjectMaxCardinality :=
        'ObjectMaxCardinality' '(' zeroOrOne ObjectPropertyExpression [ subClassExpression ] ')' |
        'ObjectMaxCardinality' '(' zeroOrOne ObjectPropertyExpression owl:Thing ')'
    superDataMaxCardinality := 'DataMaxCardinality' '(' zeroOrOne DataPropertyExpression [ DataRange ] ')'

with `zeroOrOne := '0' | '1'`. -/
def ClassExpr.isSuper : ClassExpr → Bool
  | .cls C => C != V.owlThing
  | .objectIntersectionOf CEs => ClassExpr.isSuperAll CEs
  | .objectComplementOf CE => CE.isSub
  | .objectAllValuesFrom _ CE => CE.isSuper
  | .objectHasValue _ _ => true
  | .objectMaxCardinality n _ => n ≤ 1
  | .objectMaxCardinalityQ n _ CE => n ≤ 1 && (CE.isSub || CE.isThing)
  | .dataAllValuesFrom _ DR => DR.isRL
  | .dataHasValue _ _ => true
  | .dataMaxCardinality n _ => n ≤ 1
  | .dataMaxCardinalityQ n _ DR => n ≤ 1 && DR.isRL
  | _ => false
def ClassExpr.isSuperAll : List ClassExpr → Bool
  | [] => true
  | CE :: CEs => CE.isSuper && ClassExpr.isSuperAll CEs
end

mutual
/-- Profiles §4.2.3:

    equivClassExpression :=
        Class other than owl:Thing |
        equivObjectIntersectionOf |
        ObjectHasValue |
        DataHasValue
    equivObjectIntersectionOf := 'ObjectIntersectionOf' '(' equivClassExpression equivClassExpression { equivClassExpression } ')' -/
def ClassExpr.isEquiv : ClassExpr → Bool
  | .cls C => C != V.owlThing
  | .objectIntersectionOf CEs => ClassExpr.isEquivAll CEs
  | .objectHasValue _ _ => true
  | .dataHasValue _ _ => true
  | _ => false
def ClassExpr.isEquivAll : List ClassExpr → Bool
  | [] => true
  | CE :: CEs => CE.isEquiv && ClassExpr.isEquivAll CEs
end

/-- The RL axioms, Profiles §4.2.5:

    ClassAxiom := SubClassOf | EquivalentClasses | DisjointClasses
    SubClassOf := 'SubClassOf' '(' axiomAnnotations subClassExpression superClassExpression ')'
    EquivalentClasses := 'EquivalentClasses' '(' axiomAnnotations equivClassExpression equivClassExpression { equivClassExpression } ')'
    DisjointClasses := 'DisjointClasses' '(' axiomAnnotations subClassExpression subClassExpression { subClassExpression } ')'
    ObjectPropertyDomain := 'ObjectPropertyDomain' '(' axiomAnnotations ObjectPropertyExpression superClassExpression ')'
    ObjectPropertyRange := 'ObjectPropertyRange' '(' axiomAnnotations ObjectPropertyExpression superClassExpression ')'
    DataPropertyDomain := 'DataPropertyDomain' '(' axiomAnnotations DataPropertyExpression superClassExpression ')'
    ObjectPropertyAxiom :=
        SubObjectPropertyOf | EquivalentObjectProperties |
        DisjointObjectProperties | InverseObjectProperties |
        ObjectPropertyDomain | ObjectPropertyRange |
        FunctionalObjectProperty | InverseFunctionalObjectProperty |
        IrreflexiveObjectProperty |
        SymmetricObjectProperty | AsymmetricObjectProperty
        TransitiveObjectProperty
    ClassAssertion := 'ClassAssertion' '(' axiomAnnotations superClassExpression Individual ')'
    HasKey := 'HasKey' '(' axiomAnnotations subClassExpression '(' { ObjectPropertyExpression } ')' '(' { DataPropertyExpression } ')' ')'

"OWL 2 RL supports all axioms of OWL 2 apart from disjoint unions of classes
(DisjointUnion) and reflexive object property axioms
(ReflexiveObjectProperty)", and "All other axioms in OWL 2 RL are defined as
in the structural specification". Data ranges inside axioms are RL data
ranges (§4.2.4). -/
def Axiom.isRL : Axiom → Bool
  | .subClassOf CE1 CE2 => CE1.isSub && CE2.isSuper
  | .equivalentClasses CEs => ClassExpr.isEquivAll CEs
  | .disjointClasses CEs => ClassExpr.isSubAll CEs
  | .disjointUnion _ _ => false
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE =>
      CE.isSuper
  | .reflexiveObjectProperty _ => false
  | .dataPropertyRange _ DR | .datatypeDefinition _ DR => DR.isRL
  | .hasKey CE _ _ => CE.isSub
  | .classAssertion CE _ => CE.isSuper
  | _ => true

/-- The properties OWL 2 RL leaves out, Profiles §4.2.1: "OWL 2 RL does not
support the predefined object and data properties owl:topObjectProperty,
owl:bottomObjectProperty, owl:topDataProperty, and owl:bottomDataProperty." -/
def rlExcludedProperties : List IRI :=
  [V.owlTopObjectProperty, V.owlBottomObjectProperty, V.owlTopDataProperty,
   V.owlBottomDataProperty]

namespace Ontology
variable (O : Ontology)

/-- The OWL 2 RL grammar: every axiom is an RL axiom, no excluded property
is used, and every literal has a datatype OWL 2 RL supports (owl:real and
owl:rational "MUST NOT be used in OWL 2 RL"). -/
def RLGrammar : Prop :=
  (∀ a ∈ O.axioms, a.ax.isRL = true) ∧
  (∀ u ∈ O.uses, (u.2 = .objectProperty ∨ u.2 = .dataProperty) → u.1 ∉ rlExcludedProperties) ∧
  (∀ lt ∈ O.lits, lt.dt ∈ rlDatatypes)

instance : Decidable O.RLGrammar := by unfold RLGrammar; exact inferInstance

end Ontology

/-! ## Well-formedness of the productions -/

mutual
/-- Arity of a data range, Structural Spec §7: "All datatypes have arity
one"; for DataIntersectionOf and DataUnionOf "All data ranges DRi MUST be of
the same arity, and the resulting data range is of that arity as well";
DataComplementOf "has the arity equal to the arity of DR"; DataOneOf "has
arity one". A datatype restriction restricts a datatype, so it has arity
one. -/
def DataRange.arity : DataRange → Nat
  | .datatype _ => 1
  | .intersectionOf [] => 1
  | .intersectionOf (DR :: _) => DR.arity
  | .unionOf [] => 1
  | .unionOf (DR :: _) => DR.arity
  | .complementOf DR => DR.arity
  | .oneOf _ => 1
  | .datatypeRestriction _ _ => 1
/-- The productions' arities hold: `DataRange DataRange { DataRange }` for
intersections and unions, `Literal { Literal }` for DataOneOf, at least one
facet for DatatypeRestriction, components of the same arity. -/
def DataRange.wf : DataRange → Bool
  | .datatype _ => true
  | .intersectionOf DRs => decide (2 ≤ DRs.length) && DataRange.wfAll DRs &&
      DataRange.sameArity DRs
  | .unionOf DRs => decide (2 ≤ DRs.length) && DataRange.wfAll DRs && DataRange.sameArity DRs
  | .complementOf DR => DR.wf
  | .oneOf lts => decide (1 ≤ lts.length)
  | .datatypeRestriction _ fs => decide (1 ≤ fs.length)
def DataRange.wfAll : List DataRange → Bool
  | [] => true
  | DR :: DRs => DR.wf && DataRange.wfAll DRs
def DataRange.sameArity : List DataRange → Bool
  | [] => true
  | [_] => true
  | DR1 :: DR2 :: DRs => DR1.arity == DR2.arity && DataRange.sameArity (DR2 :: DRs)
end

mutual
/-- Arities of the class-expression productions (`ClassExpression
ClassExpression { ClassExpression }`, `Individual { Individual }`), no
repeated individuals in `ObjectOneOf` (Structural Spec §2.1: "By default,
all associations are sets"), and "DataSomeValuesFrom( DPE1 ... DPEn DR )
consists of n data property expressions DPEi, 1 ≤ i ≤ n, and a data range DR
whose arity MUST be n" (§8.4.1; likewise §8.4.2 for DataAllValuesFrom).
Qualified data cardinalities take a unary data range. Repetitions in lists of
class expressions are not excluded: the Direct Semantics tables index their
arguments ("for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k"), and
that is the reading used throughout. -/
def ClassExpr.wf : ClassExpr → Bool
  | .cls _ => true
  | .objectIntersectionOf CEs => decide (2 ≤ CEs.length) && ClassExpr.wfAll CEs
  | .objectUnionOf CEs => decide (2 ≤ CEs.length) && ClassExpr.wfAll CEs
  | .objectComplementOf CE => CE.wf
  | .objectOneOf as => decide (1 ≤ as.length) && decide as.Nodup
  | .objectSomeValuesFrom _ CE | .objectAllValuesFrom _ CE => CE.wf
  | .objectMinCardinalityQ _ _ CE | .objectMaxCardinalityQ _ _ CE
  | .objectExactCardinalityQ _ _ CE => CE.wf
  | .dataSomeValuesFrom Ps DR | .dataAllValuesFrom Ps DR =>
      decide (1 ≤ Ps.length) && Ps.length == DR.arity && DR.wf
  | .dataMinCardinalityQ _ _ DR | .dataMaxCardinalityQ _ _ DR
  | .dataExactCardinalityQ _ _ DR => DR.arity == 1 && DR.wf
  | _ => true
def ClassExpr.wfAll : List ClassExpr → Bool
  | [] => true
  | CE :: CEs => CE.wf && ClassExpr.wfAll CEs
end

/-- Arities and set conventions of the axiom productions: two or more
arguments where the production is `X X { X }`; no repetitions in sets of
individuals and properties (§2.1); `ObjectPropertyChain` has at least two
elements and is a list ("propertyExpressionChain := 'ObjectPropertyChain' '('
ObjectPropertyExpression ObjectPropertyExpression { ObjectPropertyExpression }
')'"); "In each such axiom in an OWL ontology, m or n (or both) MUST be
larger than zero" (§9.5, keys); "The arity of DR MUST be one" (§9.3.5,
DataPropertyRange). -/
def Axiom.wf : Axiom → Bool
  | .subClassOf CE1 CE2 => CE1.wf && CE2.wf
  | .equivalentClasses CEs | .disjointClasses CEs =>
      decide (2 ≤ CEs.length) && ClassExpr.wfAll CEs
  | .disjointUnion _ CEs => decide (2 ≤ CEs.length) && ClassExpr.wfAll CEs
  | .subObjectPropertyChainOf ch _ => decide (2 ≤ ch.length)
  | .equivalentObjectProperties Ps | .disjointObjectProperties Ps =>
      decide (2 ≤ Ps.length) && decide Ps.Nodup
  | .equivalentDataProperties Ps | .disjointDataProperties Ps =>
      decide (2 ≤ Ps.length) && decide Ps.Nodup
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE => CE.wf
  | .dataPropertyRange _ DR | .datatypeDefinition _ DR => DR.arity == 1 && DR.wf
  | .hasKey CE ops dps => CE.wf && decide (1 ≤ ops.length + dps.length) &&
      decide ops.Nodup && decide dps.Nodup
  | .sameIndividual as | .differentIndividuals as => decide (2 ≤ as.length) && decide as.Nodup
  | .classAssertion CE _ => CE.wf
  | _ => true

namespace Ontology
variable (O : Ontology)

def WellFormed : Prop := ∀ a ∈ O.axioms, a.ax.wf = true

instance : Decidable O.WellFormed := by unfold WellFormed; exact inferInstance

/-! ## Punning (PR1's first hypothesis) -/

/-- PR1: "neither O1 nor O2 contains a IRI that is used for more than one type
of entity (i.e., no IRIs is used both as, say, a class and an individual)".
Declarations count as uses. -/
def NoPunning : Prop := ∀ u ∈ O.uses, ∀ w ∈ O.uses, u.1 = w.1 → u.2 = w.2

instance : Decidable O.NoPunning := by unfold NoPunning; exact inferInstance

theorem NoPunning.unique {O : Ontology} (h : O.NoPunning) {i : IRI} {k₁ k₂ : Kind}
    (h₁ : (i, k₁) ∈ O.uses) (h₂ : (i, k₂) ∈ O.uses) : k₁ = k₂ :=
  h _ h₁ _ h₂ rfl

/-! ## Typing constraints, Structural Spec §5.8.1 -/

/-- The built-in annotation properties, Structural Spec §5.5: rdfs:label,
rdfs:comment, rdfs:seeAlso, rdfs:isDefinedBy, owl:deprecated,
owl:versionInfo, owl:priorVersion, owl:backwardCompatibleWith,
owl:incompatibleWith. This is also the range of "each built-in annotation
property of OWL 2 RL" in rule prp-ap. -/
def _root_.OwlRlPr1.Full.builtinAnnotationProperties : List IRI :=
  [.rdfs "label", .rdfs "comment", .rdfs "seeAlso", .rdfs "isDefinedBy",
   .owl "deprecated", .owl "versionInfo", .owl "priorVersion",
   .owl "backwardCompatibleWith", .owl "incompatibleWith"]

/-- Table 5 of Structural Spec §5.8, "Declarations of Built-In Entities":
"Declaration( Class( owl:Thing ) ) Declaration( Class( owl:Nothing ) )
Declaration( ObjectProperty( owl:topObjectProperty ) ) Declaration(
ObjectProperty( owl:bottomObjectProperty ) ) Declaration( DataProperty(
owl:topDataProperty ) ) Declaration( DataProperty( owl:bottomDataProperty ) )
Declaration( Datatype( rdfs:Literal ) ) Declaration( Datatype( I ) ) for each
IRI I of a datatype in the OWL 2 datatype map (see Section 4) Declaration(
AnnotationProperty( I ) ) for each IRI I of a built-in annotation property
listed in Section 5.5". -/
def _root_.OwlRlPr1.Full.builtinDecls : List Use :=
  [(V.owlThing, .cls), (V.owlNothing, .cls),
   (V.owlTopObjectProperty, .objectProperty), (V.owlBottomObjectProperty, .objectProperty),
   (V.owlTopDataProperty, .dataProperty), (V.owlBottomDataProperty, .dataProperty),
   (V.rdfsLiteral, .datatype)] ++
  owl2DatatypeMapIRIs.map (·, .datatype) ++
  builtinAnnotationProperties.map (·, .annotationProperty)

/-- "An IRI I is declared to be of type T in Ax if a declaration axiom of type
T for I is contained in Ax or in the set of built-in declarations listed in
Table 5." -/
def declared (u : Use) : Bool := O.decls.contains u || builtinDecls.contains u

/-- Structural Spec §5.8.1, "The set Ax satisfies the typing constraints of
OWL 2 DL if all of the following conditions are satisfied":

* "If an object property with an IRI I occurs in some axiom in Ax, then I is
  declared in Ax as an object property." (likewise data and annotation
  properties)
* "No IRI I is declared in Ax as being of more than one type of property;
  that is, no I is declared in Ax to be both object and data, object and
  annotation, or data and annotation property."
* "If a class with an IRI I occurs in some axiom in Ax, then I is declared in
  Ax as a class." (likewise datatypes)
* "No IRI I is declared in ax to be both a class and a datatype."

and "An IRI I can be used as an individual in O even if I is not declared as
an individual in O." -/
def _root_.OwlRlPr1.Full.Kind.isProperty : Kind → Bool
  | .objectProperty | .dataProperty | .annotationProperty => true
  | _ => false

def Typing : Prop :=
  (O.axiomUses.all fun u => u.2 == .individual || O.declared u) = true ∧
  (O.axiomUses.all fun u => O.axiomUses.all fun w =>
    !(u.1 == w.1 && u.2.isProperty && w.2.isProperty && O.declared u && O.declared w) ||
      u.2 == w.2) = true ∧
  (O.axiomUses.all fun u => O.axiomUses.all fun w =>
    !(u.1 == w.1 && u.2 == .cls && w.2 == .datatype && O.declared u && O.declared w)) = true

instance : Decidable O.Typing := by unfold Typing; exact inferInstance

end Ontology

/-! ## Global restrictions, Structural Spec §11 -/

/-- The edges of the relation → of §11.1, closed under INV: "if Ax contains
an axiom SubObjectPropertyOf( OPE1 OPE2 ), then OPE1 → OPE2 holds; and if Ax
contains an axiom EquivalentObjectProperties( OPE1 OPE2 ), then OPE1 → OPE2
and OPE2 → OPE1 hold; and if Ax contains an axiom InverseObjectProperties(
OPE1 OPE2 ), then OPE1 → INV(OPE2) and INV(OPE2) → OPE1 hold; and if Ax
contains an axiom SymmetricObjectProperty(OPE), then OPE → INV(OPE) holds;
and if OPE1 → OPE2 holds, then INV(OPE1) → INV(OPE2) holds as well." -/
def Axiom.hierarchyEdges : Axiom → List (OPE × OPE)
  | .subObjectPropertyOf P1 P2 => [(P1, P2)]
  | .equivalentObjectProperties Ps => Ps.flatMap fun P => Ps.map fun Q => (P, Q)
  | .inverseObjectProperties P1 P2 => [(P1, P2.INV), (P2.INV, P1)]
  | .symmetricObjectProperty P => [(P, P.INV)]
  | _ => []

/-- "An object property expression OPE is composite in the set of axioms Ax
if OPE is equal to owl:topObjectProperty or owl:bottomObjectProperty, or Ax
contains an axiom of the form SubObjectPropertyOf( ObjectPropertyChain( OPE1
... OPEn ) OPE ) with n > 1, or SubObjectPropertyOf( ObjectPropertyChain(
OPE1 ... OPEn ) INV(OPE) ) with n > 1, or TransitiveObjectProperty( OPE ), or
TransitiveObjectProperty( INV(OPE) )." -/
def compositeIn (Ax : List Axiom) (P : OPE) : Bool :=
  P == .op V.owlTopObjectProperty || P == .op V.owlBottomObjectProperty ||
  Ax.any fun
    | .subObjectPropertyChainOf ch Q => decide (1 < ch.length) && (Q == P || Q == P.INV)
    | .transitiveObjectProperty Q => Q == P || Q == P.INV
    | _ => false

/-- One round of backward reachability: add every source of an edge whose
target is already in `S`. -/
def predStep (E : List (OPE × OPE)) (S : List OPE) : List OPE :=
  S ++ (E.filter fun e => S.contains e.2 && !S.contains e.1).map Prod.fst

def predIter (E : List (OPE × OPE)) : Nat → List OPE → List OPE
  | 0, S => S
  | n + 1, S => predIter E n (predStep E S)

namespace Ontology
variable (O : Ontology)

/-- The edges of →, with the INV closure. -/
def hierarchy : List (OPE × OPE) :=
  let E := O.axs.flatMap Axiom.hierarchyEdges
  E ++ E.map fun e => (e.1.INV, e.2.INV)

/-- `{ OPE' | OPE' →* OPE }`. Each round adds an expression or stops
changing, and there are at most `2 * |hierarchy|` expressions on edges, so
`|hierarchy| * 2 + 1` rounds reach the fixpoint. -/
def below (P : OPE) : List OPE := predIter O.hierarchy (O.hierarchy.length * 2 + 1) [P]

/-- "An object property expression OPE is simple in Ax if, for each object
property expression OPE' such that OPE' →* OPE holds, OPE' is not composite." -/
def simple (P : OPE) : Bool := (O.below P).all fun Q => !compositeIn O.axs Q

/-- "Restriction on Simple Roles. Each class expression and each axiom in Ax
of type from the following two lists contains only simple object properties.
ObjectMinCardinality, ObjectMaxCardinality, ObjectExactCardinality, and
ObjectHasSelf . FunctionalObjectProperty, InverseFunctionalObjectProperty,
IrreflexiveObjectProperty, AsymmetricObjectProperty, and
DisjointObjectProperties." -/
def SimpleRoles : Prop := ∀ ax ∈ O.axs, ∀ P ∈ ax.simpleOPEs, O.simple P = true

instance : Decidable O.SimpleRoles := by unfold SimpleRoles; exact inferInstance

/-- The pairs `OPEi < OPE` that a chain axiom forces, §11.2 "Restriction on
the Property Hierarchy": each SubObjectPropertyOf( ObjectPropertyChain( OPE1
... OPEn ) OPE ) with n ≥ 2 fulfils one of "OPE is equal to
owl:topObjectProperty, or n = 2 and OPE1 = OPE2 = OPE, or OPEi < OPE for each
1 ≤ i ≤ n, or OPE1 = OPE and OPEi < OPE for each 2 ≤ i ≤ n, or OPEn = OPE and
OPEi < OPE for each 1 ≤ i ≤ n-1". The options are tried in that order of
strength: each later option forces a superset of the pairs of an earlier
applicable one, except that "OPE1 = OPE" and "OPEn = OPE" are exclusive
unless n = 2 with both equal (option 2), so taking the first applicable
option loses no witness. -/
def chainPairs : Axiom → List (OPE × OPE)
  | .subObjectPropertyChainOf ch P =>
      if P == .op V.owlTopObjectProperty then []
      else if ch.length == 2 && ch.all (· == P) then []
      else if ch.head? == some P then (ch.drop 1).map (·, P)
      else if ch.getLast? == some P then (ch.dropLast).map (·, P)
      else ch.map (·, P)
  | _ => []

end Ontology

/-- One closure round for the order: transitivity, and "OP1 < OP2 if and only
if INV(OP1) < OP2 for all object properties OP1 and OP2" (for a named OP2,
`(a, OP2)` forces `(INV a, OP2)`). -/
def orderStep (R : List (OPE × OPE)) : List (OPE × OPE) :=
  let trans := R.flatMap fun e => (R.filter fun f => f.1 == e.2).map fun f => (e.1, f.2)
  let inv := R.filterMap fun e => match e.2 with
    | .op _ => some (e.1.INV, e.2)
    | .inv _ => none
  let new := (trans ++ inv).filter fun e => !R.contains e
  R ++ new.eraseDups

def orderIter : Nat → List (OPE × OPE) → List (OPE × OPE)
  | 0, R => R
  | n + 1, R => orderIter n (orderStep R)

namespace Ontology
variable (O : Ontology)

/-- The least relation that contains the forced pairs and is closed under
transitivity and the INV condition. A strict partial order meeting §11.2
exists iff this one is irreflexive and "If OPE1 < OPE2 holds, then OPE2 →*
OPE1 does not hold": every admissible order contains it, and both conditions
are inherited by subsets. Pairs range over at most `(2k)^2` expressions for
the `k` expressions in the forced pairs, so `(2k)^2 + 1` rounds reach the
fixpoint. -/
def chainOrder : List (OPE × OPE) :=
  let R := O.axs.flatMap chainPairs
  orderIter ((2 * R.length + 2) * (2 * R.length + 2) + 1) R

/-- §11.2, "Restriction on the Property Hierarchy". -/
def PropertyHierarchy : Prop :=
  ∀ e ∈ O.chainOrder, e.1 ≠ e.2 ∧ e.2 ∉ O.below e.1

instance : Decidable O.PropertyHierarchy := by unfold PropertyHierarchy; exact inferInstance

/-- §11.2, "Restriction on owl:topDataProperty. The owl:topDataProperty
property occurs in Ax only in the superDataPropertyExpression part of
SubDataPropertyOf axioms." -/
def TopDataProperty : Prop :=
  ∀ ax ∈ O.axs, (match ax with
    | .subDataPropertyOf P1 _ => [(P1, Kind.dataProperty)]
    | ax => ax.uses) |>.all (fun u => !(u.1 == V.owlTopDataProperty && u.2 == Kind.dataProperty))

instance : Decidable O.TopDataProperty := by unfold TopDataProperty; exact inferInstance

/-- The datatypes defined by `DatatypeDefinition` axioms, with repetitions. -/
def definedDatatypes : List IRI := O.axs.filterMap fun
  | .datatypeDefinition DT _ => some DT
  | _ => none

/-- The dependency pairs `(DT1, DT)` for "each axiom of the form
DatatypeDefinition( DT DR ) and each datatype DT1 occurring in DR". -/
def datatypeDeps : List (IRI × IRI) := O.axs.flatMap fun
  | .datatypeDefinition DT DR => DR.datatypes.map (·, DT)
  | _ => []

end Ontology

def depStep (R : List (IRI × IRI)) : List (IRI × IRI) :=
  let trans := R.flatMap fun e => (R.filter fun f => f.1 == e.2).map fun f => (e.1, f.2)
  R ++ (trans.filter fun e => !R.contains e).eraseDups

def depIter : Nat → List (IRI × IRI) → List (IRI × IRI)
  | 0, R => R
  | n + 1, R => depIter n (depStep R)

namespace Ontology
variable (O : Ontology)

/-- §11.2, "Restrictions on Datatypes. Each datatype occurring in Ax
satisfies exactly one of the following conditions: it is rdfs:Literal, or it
is contained in the OWL 2 datatype map, or it is defined by a single datatype
definition axiom in Ax. A strict partial order (i.e., an irreflexive and
transitive relation) < on the set of all datatypes in Ax exists such that,
for each axiom of the form DatatypeDefinition( DT DR ) and each datatype DT1
occurring in DR, we have DT1 < DT." The order exists iff the transitive
closure of the dependency pairs is irreflexive. -/
def DatatypeRestrictions : Prop :=
  (∀ DT ∈ O.datatypes,
    ([DT == V.rdfsLiteral, owl2DatatypeMapIRIs.contains DT,
      O.definedDatatypes.count DT == 1].count true) = 1) ∧
  (∀ e ∈ depIter ((O.datatypeDeps.length + 1) * (O.datatypeDeps.length + 1)) O.datatypeDeps,
    e.1 ≠ e.2)

instance : Decidable O.DatatypeRestrictions := by
  unfold DatatypeRestrictions; exact inferInstance

/-! ### Anonymous individuals -/

/-- The edges `{_:x, _:y}` of the anonymous individual graph, one per
assertion `ObjectPropertyAssertion( OPE _:x _:y )`. -/
def anonEdges : List (NodeID × NodeID) := O.axs.filterMap fun
  | .objectPropertyAssertion _ (.anon x) (.anon y) => some (x, y)
  | _ => none

/-- The number of assertions `ObjectPropertyAssertion( OPE _:x a )` or
`ObjectPropertyAssertion( OPE a _:x )` with `a` named. -/
def namedLinks (x : NodeID) : Nat := O.axs.countP fun
  | .objectPropertyAssertion _ (.anon y) (.named _) => y == x
  | .objectPropertyAssertion _ (.named _) (.anon y) => y == x
  | _ => false

end Ontology

/-- Union of components for a forest test: adding an edge between two
vertices of the same component closes a cycle. `comps` is a list of disjoint
components. Returns `none` on a cycle. -/
def addEdge (comps : List (List NodeID)) (e : NodeID × NodeID) : Option (List (List NodeID)) :=
  let cx := comps.find? (·.contains e.1)
  let cy := comps.find? (·.contains e.2)
  match cx, cy with
  | some a, some b =>
      if a.contains e.2 then none
      else some ((a ++ b) :: comps.filter fun c => !(c.contains e.1 || c.contains e.2))
  | _, _ => none

def addEdges (comps : List (List NodeID)) : List (NodeID × NodeID) → Option (List (List NodeID))
  | [] => some comps
  | e :: es => (addEdge comps e).bind fun c => addEdges c es

namespace Ontology
variable (O : Ontology)

/-- The distinct anonymous individuals occurring in Ax. -/
def anonVertices : List NodeID := O.anons.eraseDups

/-- The distinct undirected edges. -/
def anonPairs : List (NodeID × NodeID) :=
  (O.anonEdges.map fun e => if e.1 ≤ e.2 then e else (e.2, e.1)).eraseDups

/-- The trees of F, when F is a forest. -/
def anonForest : Option (List (List NodeID)) :=
  addEdges (O.anonVertices.map fun x => [x]) O.anonPairs

/-- The first two clauses of `AnonRestrictions`, per axiom. -/
def _root_.OwlRlPr1.Full.Axiom.anonOK : Axiom → Bool
  | .sameIndividual as | .differentIndividuals as => as.all fun a => a.anons.isEmpty
  | .negativeObjectPropertyAssertion _ a1 a2 => a1.anons.isEmpty && a2.anons.isEmpty
  | .negativeDataPropertyAssertion _ a _ => a.anons.isEmpty
  | .subClassOf CE1 CE2 => CE1.anons.isEmpty && CE2.anons.isEmpty
  | .equivalentClasses CEs | .disjointClasses CEs | .disjointUnion _ CEs =>
      (ClassExpr.anonsL CEs).isEmpty
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE
  | .hasKey CE _ _ | .classAssertion CE _ => CE.anons.isEmpty
  | _ => true

/-- The forest clauses: F is a forest and each tree has an anonymous
individual with at most one link to a named individual. -/
def anonForestOK : Bool :=
  match O.anonForest with
  | none => false
  | some trees => trees.all fun t => t.any fun x => decide (O.namedLinks x ≤ 1)

/-- §11.2, "Restrictions on the Usage of Anonymous Individuals":

* "No anonymous individual occurs in Ax in an axiom of type from the
  following list: SameIndividual, DifferentIndividuals,
  NegativeObjectPropertyAssertion, or NegativeDataPropertyAssertion."
* "No anonymous individual occurs in Ax in a class expression of type from
  the following list: ObjectOneOf or ObjectHasValue."
* "The anonymous individual graph for Ax is the undirected graph F whose
  vertices are anonymous individuals occurring in Ax, and that contains an
  (undirected) edge between each pair of anonymous individuals _:x and _:y
  for each assertion in Ax of the form ObjectPropertyAssertion( OPE _:x _:y
  ). Such F is required to satisfy all of the following conditions: F is a
  forest — that is, it should be possible to partition F into zero or more
  disjoint undirected trees; for each pair of anonymous individuals _:x and
  _:y connected by an edge in F, the set Ax contains at most one assertion of
  the form ObjectPropertyAssertion( OPE _:x _:y ) or ObjectPropertyAssertion(
  OPE _:y _:x ); and each tree in F contains at least one anonymous
  individual _:x such that the set Ax contains at most one assertion of the
  form ObjectPropertyAssertion( OPE _:x a ) or ObjectPropertyAssertion( OPE a
  _:x ) with a a named individual."

Class expressions can mention individuals only through `ObjectOneOf` and
`ObjectHasValue`, so the second clause is: no class expression of an axiom
has an anonymous individual. A self-loop `ObjectPropertyAssertion( OPE _:x
_:x )` is a cycle, so F is then not a forest. -/
def AnonRestrictions : Prop :=
  (O.axs.all Axiom.anonOK) = true ∧
  (∀ e ∈ O.anonEdges, e.1 ≠ e.2) ∧
  (∀ e ∈ O.anonPairs, (O.anonEdges.filter fun f => f == e || f == (e.2, e.1)).length ≤ 1) ∧
  O.anonForestOK = true

instance : Decidable O.AnonRestrictions := by unfold AnonRestrictions; exact inferInstance

/-- Structural Spec §11.2, all five restrictions. -/
def GlobalRestrictions : Prop :=
  O.TopDataProperty ∧ O.DatatypeRestrictions ∧ O.SimpleRoles ∧ O.PropertyHierarchy ∧
  O.AnonRestrictions

instance : Decidable O.GlobalRestrictions := by unfold GlobalRestrictions; exact inferInstance

/-- An OWL 2 RL ontology. -/
def InRL : Prop := O.WellFormed ∧ O.RLGrammar ∧ O.Typing ∧ O.GlobalRestrictions

instance : Decidable O.InRL := by unfold InRL; exact inferInstance

/-- The conditions of OWL 2 DL that depend on the datatype map D: Structural
Spec §5.7, "The lexical form of each literal occurring in an OWL 2 DL
ontology MUST belong to the lexical space of the literal's datatype" (so
every literal is in VLT), and the datatypes of the ontology are in D:
Direct Semantics Theorem DS1 assumes "each datatype mentioned in O1 and O2
is rdfs:Literal, a datatype defined in the respective ontology, or it occurs
in NDT". -/
def OverMap (D : DatatypeMap) : Prop :=
  (∀ lt ∈ O.lits, D.InVLT lt = true) ∧
  (∀ DT ∈ O.datatypes, DT = V.rdfsLiteral ∨ D.ndt DT = true ∨ DT ∈ O.definedDatatypes)

instance (D : DatatypeMap) : Decidable (O.OverMap D) := by unfold OverMap; exact inferInstance

/-- No anonymous individual occurs anywhere in the ontology. -/
def AnonFree : Prop := O.anons = []

instance : Decidable O.AnonFree := by unfold AnonFree; exact inferInstance

end Ontology

end Full
end OwlRlPr1
