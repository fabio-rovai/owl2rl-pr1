import OwlRlPr1.Full.Datatype

/-!
# What an ontology uses

Collectors for the entities, literals and anonymous individuals that occur in
expressions, axioms and ontologies. Every check of `Full/RL.lean` (punning,
typing, the global restrictions, RL membership, literals in the datatype map)
is a bounded quantification over one of these lists, so each is decidable.
All recursion is structural (mutual blocks over the nested lists), so the
kernel reduces the checks and `decide` proves them on concrete ontologies.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- The six entity types of Structural Spec §5.8: "it says whether I is used
in O as a class, datatype, object property, data property, annotation
property, an individual, or a combination thereof". -/
inductive Kind where
  | cls | datatype | objectProperty | dataProperty | annotationProperty | individual
  deriving DecidableEq, Repr

/-- An entity use: an IRI at a position of a given type. -/
abbrev Use := IRI × Kind

def Individual.uses : Individual → List Use
  | .named i => [(i, .individual)]
  | .anon _ => []

def Individual.anons : Individual → List NodeID
  | .named _ => []
  | .anon x => [x]

def OPE.uses (P : OPE) : List Use := [(P.name, .objectProperty)]

mutual
/-- Entity uses of a data range. -/
def DataRange.uses : DataRange → List Use
  | .datatype DT => [(DT, .datatype)]
  | .intersectionOf DRs => DataRange.usesL DRs
  | .unionOf DRs => DataRange.usesL DRs
  | .complementOf DR => DR.uses
  | .oneOf lts => lts.map fun lt => (lt.dt, .datatype)
  | .datatypeRestriction DT fs => (DT, .datatype) :: fs.map fun f => (f.2.dt, .datatype)
def DataRange.usesL : List DataRange → List Use
  | [] => []
  | DR :: DRs => DR.uses ++ DataRange.usesL DRs
end

mutual
/-- Literals of a data range. -/
def DataRange.lits : DataRange → List Literal
  | .datatype _ => []
  | .intersectionOf DRs => DataRange.litsL DRs
  | .unionOf DRs => DataRange.litsL DRs
  | .complementOf DR => DR.lits
  | .oneOf lts => lts
  | .datatypeRestriction _ fs => fs.map Prod.snd
def DataRange.litsL : List DataRange → List Literal
  | [] => []
  | DR :: DRs => DR.lits ++ DataRange.litsL DRs
end

mutual
/-- Datatypes that occur in a data range. -/
def DataRange.datatypes : DataRange → List IRI
  | .datatype DT => [DT]
  | .intersectionOf DRs => DataRange.datatypesL DRs
  | .unionOf DRs => DataRange.datatypesL DRs
  | .complementOf DR => DR.datatypes
  | .oneOf lts => lts.map Literal.dt
  | .datatypeRestriction DT fs => DT :: fs.map fun f => f.2.dt
def DataRange.datatypesL : List DataRange → List IRI
  | [] => []
  | DR :: DRs => DR.datatypes ++ DataRange.datatypesL DRs
end

mutual
/-- Entity uses of a class expression. -/
def ClassExpr.uses : ClassExpr → List Use
  | .cls C => [(C, .cls)]
  | .objectIntersectionOf CEs => ClassExpr.usesL CEs
  | .objectUnionOf CEs => ClassExpr.usesL CEs
  | .objectComplementOf CE => CE.uses
  | .objectOneOf as => as.flatMap Individual.uses
  | .objectSomeValuesFrom P CE => P.uses ++ CE.uses
  | .objectAllValuesFrom P CE => P.uses ++ CE.uses
  | .objectHasValue P a => P.uses ++ a.uses
  | .objectHasSelf P => P.uses
  | .objectMinCardinality _ P => P.uses
  | .objectMaxCardinality _ P => P.uses
  | .objectExactCardinality _ P => P.uses
  | .objectMinCardinalityQ _ P CE => P.uses ++ CE.uses
  | .objectMaxCardinalityQ _ P CE => P.uses ++ CE.uses
  | .objectExactCardinalityQ _ P CE => P.uses ++ CE.uses
  | .dataSomeValuesFrom Ps DR => Ps.map (·, .dataProperty) ++ DR.uses
  | .dataAllValuesFrom Ps DR => Ps.map (·, .dataProperty) ++ DR.uses
  | .dataHasValue P lt => [(P, .dataProperty), (lt.dt, .datatype)]
  | .dataMinCardinality _ P => [(P, .dataProperty)]
  | .dataMaxCardinality _ P => [(P, .dataProperty)]
  | .dataExactCardinality _ P => [(P, .dataProperty)]
  | .dataMinCardinalityQ _ P DR => (P, .dataProperty) :: DR.uses
  | .dataMaxCardinalityQ _ P DR => (P, .dataProperty) :: DR.uses
  | .dataExactCardinalityQ _ P DR => (P, .dataProperty) :: DR.uses
def ClassExpr.usesL : List ClassExpr → List Use
  | [] => []
  | CE :: CEs => CE.uses ++ ClassExpr.usesL CEs
end

mutual
/-- Literals of a class expression. -/
def ClassExpr.lits : ClassExpr → List Literal
  | .objectIntersectionOf CEs => ClassExpr.litsL CEs
  | .objectUnionOf CEs => ClassExpr.litsL CEs
  | .objectComplementOf CE => CE.lits
  | .objectSomeValuesFrom _ CE => CE.lits
  | .objectAllValuesFrom _ CE => CE.lits
  | .objectMinCardinalityQ _ _ CE => CE.lits
  | .objectMaxCardinalityQ _ _ CE => CE.lits
  | .objectExactCardinalityQ _ _ CE => CE.lits
  | .dataSomeValuesFrom _ DR => DR.lits
  | .dataAllValuesFrom _ DR => DR.lits
  | .dataHasValue _ lt => [lt]
  | .dataMinCardinalityQ _ _ DR => DR.lits
  | .dataMaxCardinalityQ _ _ DR => DR.lits
  | .dataExactCardinalityQ _ _ DR => DR.lits
  | _ => []
def ClassExpr.litsL : List ClassExpr → List Literal
  | [] => []
  | CE :: CEs => CE.lits ++ ClassExpr.litsL CEs
end

mutual
/-- Datatypes that occur in a class expression. -/
def ClassExpr.datatypes : ClassExpr → List IRI
  | .objectIntersectionOf CEs => ClassExpr.datatypesL CEs
  | .objectUnionOf CEs => ClassExpr.datatypesL CEs
  | .objectComplementOf CE => CE.datatypes
  | .objectSomeValuesFrom _ CE => CE.datatypes
  | .objectAllValuesFrom _ CE => CE.datatypes
  | .objectMinCardinalityQ _ _ CE => CE.datatypes
  | .objectMaxCardinalityQ _ _ CE => CE.datatypes
  | .objectExactCardinalityQ _ _ CE => CE.datatypes
  | .dataSomeValuesFrom _ DR => DR.datatypes
  | .dataAllValuesFrom _ DR => DR.datatypes
  | .dataHasValue _ lt => [lt.dt]
  | .dataMinCardinalityQ _ _ DR => DR.datatypes
  | .dataMaxCardinalityQ _ _ DR => DR.datatypes
  | .dataExactCardinalityQ _ _ DR => DR.datatypes
  | _ => []
def ClassExpr.datatypesL : List ClassExpr → List IRI
  | [] => []
  | CE :: CEs => CE.datatypes ++ ClassExpr.datatypesL CEs
end

mutual
/-- Anonymous individuals of a class expression (only `ObjectOneOf` and
`ObjectHasValue` mention individuals). -/
def ClassExpr.anons : ClassExpr → List NodeID
  | .objectIntersectionOf CEs => ClassExpr.anonsL CEs
  | .objectUnionOf CEs => ClassExpr.anonsL CEs
  | .objectComplementOf CE => CE.anons
  | .objectOneOf as => as.flatMap Individual.anons
  | .objectSomeValuesFrom _ CE => CE.anons
  | .objectAllValuesFrom _ CE => CE.anons
  | .objectHasValue _ a => a.anons
  | .objectMinCardinalityQ _ _ CE => CE.anons
  | .objectMaxCardinalityQ _ _ CE => CE.anons
  | .objectExactCardinalityQ _ _ CE => CE.anons
  | _ => []
def ClassExpr.anonsL : List ClassExpr → List NodeID
  | [] => []
  | CE :: CEs => CE.anons ++ ClassExpr.anonsL CEs
end

mutual
/-- The object property expressions that occur in a class expression in a
position the simple-role restriction covers (cardinalities and
`ObjectHasSelf`, Structural Spec §11.2). -/
def ClassExpr.simpleOPEs : ClassExpr → List OPE
  | .objectIntersectionOf CEs => ClassExpr.simpleOPEsL CEs
  | .objectUnionOf CEs => ClassExpr.simpleOPEsL CEs
  | .objectComplementOf CE => CE.simpleOPEs
  | .objectSomeValuesFrom _ CE => CE.simpleOPEs
  | .objectAllValuesFrom _ CE => CE.simpleOPEs
  | .objectHasSelf P => [P]
  | .objectMinCardinality _ P => [P]
  | .objectMaxCardinality _ P => [P]
  | .objectExactCardinality _ P => [P]
  | .objectMinCardinalityQ _ P CE => P :: CE.simpleOPEs
  | .objectMaxCardinalityQ _ P CE => P :: CE.simpleOPEs
  | .objectExactCardinalityQ _ P CE => P :: CE.simpleOPEs
  | _ => []
def ClassExpr.simpleOPEsL : List ClassExpr → List OPE
  | [] => []
  | CE :: CEs => CE.simpleOPEs ++ ClassExpr.simpleOPEsL CEs
end

mutual
/-- Uses of an annotation: its property, and those of nested annotations. -/
def Annotation.uses : Annotation → List Use
  | .mk anns AP _ => (AP, .annotationProperty) :: Annotation.usesL anns
def Annotation.usesL : List Annotation → List Use
  | [] => []
  | a :: as => a.uses ++ Annotation.usesL as
end

mutual
/-- Literals and anonymous individuals of an annotation's values. -/
def Annotation.lits : Annotation → List Literal
  | .mk anns _ (.lit lt) => lt :: Annotation.litsL anns
  | .mk anns _ _ => Annotation.litsL anns
def Annotation.litsL : List Annotation → List Literal
  | [] => []
  | a :: as => a.lits ++ Annotation.litsL as
end

mutual
def Annotation.anons : Annotation → List NodeID
  | .mk anns _ (.anon x) => x :: Annotation.anonsL anns
  | .mk anns _ _ => Annotation.anonsL anns
def Annotation.anonsL : List Annotation → List NodeID
  | [] => []
  | a :: as => a.anons ++ Annotation.anonsL as
end

def Entity.use : Entity → Use
  | .cls C => (C, .cls)
  | .datatype DT => (DT, .datatype)
  | .objectProperty P => (P, .objectProperty)
  | .dataProperty P => (P, .dataProperty)
  | .annotationProperty P => (P, .annotationProperty)
  | .namedIndividual a => (a, .individual)

def AnnotationValue.lits : AnnotationValue → List Literal
  | .lit lt => [lt]
  | _ => []

def AnnotationValue.anons : AnnotationValue → List NodeID
  | .anon x => [x]
  | _ => []

def AnnotationSubject.anons : AnnotationSubject → List NodeID
  | .anon x => [x]
  | _ => []

def dpUses (Ps : List IRI) : List Use := Ps.map (·, .dataProperty)

/-- Every entity use of an axiom, declarations included. The `U` of
`AnnotationPropertyDomain( AP U )`, the subject and the IRI value of an
annotation are bare IRIs, not entities (§10.2: "AnnotationSubject := IRI |
AnonymousIndividual"). -/
def Axiom.uses : Axiom → List Use
  | .declaration e => [e.use]
  | .subClassOf CE1 CE2 => CE1.uses ++ CE2.uses
  | .equivalentClasses CEs => ClassExpr.usesL CEs
  | .disjointClasses CEs => ClassExpr.usesL CEs
  | .disjointUnion C CEs => (C, .cls) :: ClassExpr.usesL CEs
  | .subObjectPropertyOf P1 P2 => P1.uses ++ P2.uses
  | .subObjectPropertyChainOf ch P => ch.flatMap OPE.uses ++ P.uses
  | .equivalentObjectProperties Ps => Ps.flatMap OPE.uses
  | .disjointObjectProperties Ps => Ps.flatMap OPE.uses
  | .inverseObjectProperties P1 P2 => P1.uses ++ P2.uses
  | .objectPropertyDomain P CE => P.uses ++ CE.uses
  | .objectPropertyRange P CE => P.uses ++ CE.uses
  | .functionalObjectProperty P | .inverseFunctionalObjectProperty P
  | .reflexiveObjectProperty P | .irreflexiveObjectProperty P
  | .symmetricObjectProperty P | .asymmetricObjectProperty P
  | .transitiveObjectProperty P => P.uses
  | .subDataPropertyOf P1 P2 => dpUses [P1, P2]
  | .equivalentDataProperties Ps => dpUses Ps
  | .disjointDataProperties Ps => dpUses Ps
  | .dataPropertyDomain P CE => (P, .dataProperty) :: CE.uses
  | .dataPropertyRange P DR => (P, .dataProperty) :: DR.uses
  | .functionalDataProperty P => [(P, .dataProperty)]
  | .datatypeDefinition DT DR => (DT, .datatype) :: DR.uses
  | .hasKey CE ops dps => CE.uses ++ ops.flatMap OPE.uses ++ dpUses dps
  | .sameIndividual as => as.flatMap Individual.uses
  | .differentIndividuals as => as.flatMap Individual.uses
  | .classAssertion CE a => CE.uses ++ a.uses
  | .objectPropertyAssertion P a1 a2 => P.uses ++ a1.uses ++ a2.uses
  | .negativeObjectPropertyAssertion P a1 a2 => P.uses ++ a1.uses ++ a2.uses
  | .dataPropertyAssertion P a lt => (P, .dataProperty) :: a.uses ++ [(lt.dt, .datatype)]
  | .negativeDataPropertyAssertion P a lt => (P, .dataProperty) :: a.uses ++ [(lt.dt, .datatype)]
  | .annotationAssertion AP _ v => (AP, .annotationProperty) :: (v.lits.map fun lt => (lt.dt, .datatype))
  | .subAnnotationPropertyOf AP1 AP2 => [(AP1, .annotationProperty), (AP2, .annotationProperty)]
  | .annotationPropertyDomain AP _ => [(AP, .annotationProperty)]
  | .annotationPropertyRange AP _ => [(AP, .annotationProperty)]

/-- Every literal of an axiom. -/
def Axiom.lits : Axiom → List Literal
  | .subClassOf CE1 CE2 => CE1.lits ++ CE2.lits
  | .equivalentClasses CEs | .disjointClasses CEs => ClassExpr.litsL CEs
  | .disjointUnion _ CEs => ClassExpr.litsL CEs
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE => CE.lits
  | .dataPropertyRange _ DR | .datatypeDefinition _ DR => DR.lits
  | .hasKey CE _ _ => CE.lits
  | .classAssertion CE _ => CE.lits
  | .dataPropertyAssertion _ _ lt | .negativeDataPropertyAssertion _ _ lt => [lt]
  | .annotationAssertion _ _ v => v.lits
  | _ => []

/-- Every datatype that occurs in an axiom. -/
def Axiom.datatypes : Axiom → List IRI
  | .declaration (.datatype DT) => [DT]
  | .subClassOf CE1 CE2 => CE1.datatypes ++ CE2.datatypes
  | .equivalentClasses CEs | .disjointClasses CEs => ClassExpr.datatypesL CEs
  | .disjointUnion _ CEs => ClassExpr.datatypesL CEs
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE =>
      CE.datatypes
  | .dataPropertyRange _ DR => DR.datatypes
  | .datatypeDefinition DT DR => DT :: DR.datatypes
  | .hasKey CE _ _ => CE.datatypes
  | .classAssertion CE _ => CE.datatypes
  | .dataPropertyAssertion _ _ lt | .negativeDataPropertyAssertion _ _ lt => [lt.dt]
  | .annotationAssertion _ _ v => v.lits.map Literal.dt
  | _ => []

/-- Every anonymous individual of an axiom. -/
def Axiom.anons : Axiom → List NodeID
  | .subClassOf CE1 CE2 => CE1.anons ++ CE2.anons
  | .equivalentClasses CEs | .disjointClasses CEs => ClassExpr.anonsL CEs
  | .disjointUnion _ CEs => ClassExpr.anonsL CEs
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE => CE.anons
  | .hasKey CE _ _ => CE.anons
  | .sameIndividual as | .differentIndividuals as => as.flatMap Individual.anons
  | .classAssertion CE a => CE.anons ++ a.anons
  | .objectPropertyAssertion _ a1 a2 | .negativeObjectPropertyAssertion _ a1 a2 =>
      a1.anons ++ a2.anons
  | .dataPropertyAssertion _ a _ | .negativeDataPropertyAssertion _ a _ => a.anons
  | .annotationAssertion _ s v => s.anons ++ v.anons
  | _ => []

/-- The object property expressions of an axiom that the simple-role
restriction of §11.2 covers: those in cardinality restrictions and
`ObjectHasSelf`, and the arguments of "FunctionalObjectProperty,
InverseFunctionalObjectProperty, IrreflexiveObjectProperty,
AsymmetricObjectProperty, and DisjointObjectProperties". -/
def Axiom.simpleOPEs : Axiom → List OPE
  | .subClassOf CE1 CE2 => CE1.simpleOPEs ++ CE2.simpleOPEs
  | .equivalentClasses CEs | .disjointClasses CEs => ClassExpr.simpleOPEsL CEs
  | .disjointUnion _ CEs => ClassExpr.simpleOPEsL CEs
  | .objectPropertyDomain _ CE | .objectPropertyRange _ CE | .dataPropertyDomain _ CE =>
      CE.simpleOPEs
  | .hasKey CE _ _ => CE.simpleOPEs
  | .classAssertion CE _ => CE.simpleOPEs
  | .functionalObjectProperty P | .inverseFunctionalObjectProperty P
  | .irreflexiveObjectProperty P | .asymmetricObjectProperty P => [P]
  | .disjointObjectProperties Ps => Ps
  | _ => []

/-- An axiom with its annotations. -/
def AnnAxiom.uses (a : AnnAxiom) : List Use := a.ax.uses ++ Annotation.usesL a.anns
def AnnAxiom.lits (a : AnnAxiom) : List Literal := a.ax.lits ++ Annotation.litsL a.anns
def AnnAxiom.anons (a : AnnAxiom) : List NodeID := a.ax.anons ++ Annotation.anonsL a.anns

namespace Ontology
variable (O : Ontology)

/-- Uses in the axioms (with their annotations): the scope of the typing
constraints, which speak of IRIs that occur "in some axiom in Ax". -/
def axiomUses : List Use := O.axioms.flatMap AnnAxiom.uses

/-- Every use in the ontology, ontology annotations included: the scope of
PR1's "contains a IRI that is used for more than one type of entity". -/
def uses : List Use := O.axiomUses ++ Annotation.usesL O.annotations

/-- Every literal of the ontology. -/
def lits : List Literal := O.axioms.flatMap AnnAxiom.lits ++ Annotation.litsL O.annotations

/-- Every datatype occurring in the axioms. -/
def datatypes : List IRI := O.axs.flatMap Axiom.datatypes

/-- Every anonymous individual of the ontology. -/
def anons : List NodeID := O.axioms.flatMap AnnAxiom.anons ++ Annotation.anonsL O.annotations

/-- Declared (IRI, type) pairs. -/
def decls : List Use := O.axs.flatMap fun
  | .declaration e => [e.use]
  | _ => []

end Ontology

end Full
end OwlRlPr1
