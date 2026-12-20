import OwlRlPr1.Fragment.Syntax

/-!
# RDF(O): the mapping to RDF graphs, for the fragment

https://www.w3.org/TR/owl2-mapping-to-rdf/ Table 1, rows used here:

    SEQ                         (main node rdf:nil)
    SEQ y1 ... yn               _:x rdf:first T(y1) . _:x rdf:rest T(SEQ y2 ... yn) .   (main node _:x)
    Ontology( axiom1 ... )      _:x rdf:type owl:Ontology . T(axiom1) . ...
    Declaration( Class( C ) )                 T(C) rdf:type owl:Class .
    Declaration( ObjectProperty( OP ) )       T(OP) rdf:type owl:ObjectProperty .
    Declaration( DataProperty( DP ) )         T(DP) rdf:type owl:DatatypeProperty .
    Declaration( AnnotationProperty( AP ) )   T(AP) rdf:type owl:AnnotationProperty .
    Declaration( NamedIndividual( *:a ) )     T(*:a) rdf:type owl:NamedIndividual .
    HasKey( CE ( OPE1 ... OPEm ) ( DPE1 ... DPEn ) )
                                T(CE) owl:hasKey T(SEQ OPE1 ... OPEm DPE1 ... DPEn ) .
    FunctionalObjectProperty( OPE )       T(OPE) rdf:type owl:FunctionalProperty .
    SameIndividual( a1 ... an ) T(a1) owl:sameAs T(a2) . ... T(an-1) owl:sameAs T(an) .
    ClassAssertion( CE a )      T(a) rdf:type T(CE) .
    ObjectPropertyAssertion( OP a1 a2 )   T(a1) T(OP) T(a2) .
    DataPropertyAssertion( DPE a lt )     T(a) T(DPE) T(lt) .
    SubAnnotationPropertyOf( AP1 AP2 )    T(AP1) rdfs:subPropertyOf T(AP2) .
    AnnotationPropertyDomain( AP U )      T(AP) rdfs:domain T(U) .
    AnnotationPropertyRange( AP U )       T(AP) rdfs:range T(U) .

"each generated blank node (i.e., each blank node that does not correspond to
an anonymous individual) is fresh in each application of a mapping rule": an
anonymous individual `_:x` keeps its own blank node, and the list cells of the
`k`-th axiom are the blank nodes `cell k j`, fresh by construction. The
ontologies have no IRI, so the header is the blank node `header`.

Triples are generalised (blank nodes and literals anywhere), as the rules'
predicate T is.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1

/-- The reserved IRIs the mapping and the rules use. -/
inductive Reserved where
  | rdfType | rdfFirst | rdfRest | rdfNil
  | rdfsSubPropertyOf | rdfsDomain | rdfsRange
  | owlSameAs | owlHasKey | owlOntology | owlFunctionalProperty
  | owlClass | owlObjectProperty | owlDatatypeProperty | owlAnnotationProperty
  | owlNamedIndividual
  deriving DecidableEq, Repr

/-- Blank nodes: one per anonymous individual, one per generated list cell
(axiom index `k`, position `j`), and the ontology header. -/
inductive BNode where
  | anon (x : NodeID)
  | cell (k j : Nat)
  | header
  deriving DecidableEq, Repr

/-- RDF terms. -/
inductive Node where
  | iri (i : IRI)
  | rsv (r : Reserved)
  | lit (l : Lit)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

structure Triple where
  s : Node
  p : Node
  o : Node
  deriving DecidableEq, Repr

abbrev Graph := List Triple

/-- `T(a)` for an individual: an IRI, or the anonymous individual's own blank
node. -/
def Individual.node : Individual → Node
  | .named i => .iri i
  | .anon x => .bnode (.anon x)

/-- The main node of `T(SEQ ys)` for the list of axiom `k`, from position `j`. -/
def seqNode (k j : Nat) : List IRI → Node
  | [] => .rsv .rdfNil
  | _ :: _ => .bnode (.cell k j)

/-- The triples of `T(SEQ ys)` for the list of axiom `k`, from position `j`. -/
def seqTriples (k : Nat) : Nat → List IRI → Graph
  | _, [] => []
  | j, y :: ys =>
      ⟨.bnode (.cell k j), .rsv .rdfFirst, .iri y⟩ ::
      ⟨.bnode (.cell k j), .rsv .rdfRest, seqNode k (j + 1) ys⟩ ::
      seqTriples k (j + 1) ys

/-- `T(a1) owl:sameAs T(a2) . ... T(an-1) owl:sameAs T(an) .` -/
def sameChain : List Individual → Graph
  | x :: y :: rest => ⟨x.node, .rsv .owlSameAs, y.node⟩ :: sameChain (y :: rest)
  | _ => []

/-- `T(ax)` for the axiom at index `k`. -/
def Axiom.toRDF (k : Nat) : Axiom → Graph
  | .declClass c => [⟨.iri c, .rsv .rdfType, .rsv .owlClass⟩]
  | .declObjectProperty p => [⟨.iri p, .rsv .rdfType, .rsv .owlObjectProperty⟩]
  | .declDataProperty p => [⟨.iri p, .rsv .rdfType, .rsv .owlDatatypeProperty⟩]
  | .declAnnotationProperty p => [⟨.iri p, .rsv .rdfType, .rsv .owlAnnotationProperty⟩]
  | .declNamedIndividual i => [⟨.iri i, .rsv .rdfType, .rsv .owlNamedIndividual⟩]
  | .hasKey c ops dps =>
      ⟨.iri c, .rsv .owlHasKey, seqNode k 0 (ops ++ dps)⟩ :: seqTriples k 0 (ops ++ dps)
  | .functionalObjectProperty p => [⟨.iri p, .rsv .rdfType, .rsv .owlFunctionalProperty⟩]
  | .classAssertion c a => [⟨a.node, .rsv .rdfType, .iri c⟩]
  | .objectPropertyAssertion p a b => [⟨a.node, .iri p, b.node⟩]
  | .dataPropertyAssertion p a v => [⟨a.node, .iri p, .lit v⟩]
  | .sameIndividual xs => sameChain xs
  | .subAnnotationPropertyOf a1 a2 => [⟨.iri a1, .rsv .rdfsSubPropertyOf, .iri a2⟩]
  | .annotationPropertyDomain ap u => [⟨.iri ap, .rsv .rdfsDomain, .iri u⟩]
  | .annotationPropertyRange ap u => [⟨.iri ap, .rsv .rdfsRange, .iri u⟩]

/-- The axiom triples, numbering axioms from `k`. -/
def axiomsRDF : Nat → Ontology → Graph
  | _, [] => []
  | k, ax :: O => ax.toRDF k ++ axiomsRDF (k + 1) O

/-- `RDF(O)`. -/
def RDF (O : Ontology) : Graph :=
  ⟨.bnode .header, .rsv .rdfType, .rsv .owlOntology⟩ :: axiomsRDF 0 O

end OwlRlPr1
