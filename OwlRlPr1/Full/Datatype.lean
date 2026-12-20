import OwlRlPr1.Full.Syntax

/-!
# Datatype maps, as a parameter

Direct Semantics §2.1 (https://www.w3.org/TR/owl2-direct-semantics/#Vocabulary):
"A datatype map, formalizing datatype maps from the OWL 2 Specification [OWL
2 Specification], is a 6-tuple D = ( NDT , NLS , NFS , ⋅ DT , ⋅ LS , ⋅ FS )
with the following components:

* NDT is a set of datatypes (more precisely, names of datatypes) that does
  not contain the datatype rdfs:Literal.
* NLS is a function that assigns to each datatype DT ∈ NDT a set NLS(DT) of
  strings called lexical forms. The set NLS(DT) is called the lexical space
  of DT.
* NFS is a function that assigns to each datatype DT ∈ NDT a set NFS(DT) of
  pairs ( F , v ), where F is a constraining facet and v is an arbitrary
  data value called the constraining value. The set NFS(DT) is called the
  facet space of DT.
* For each datatype DT ∈ NDT, the interpretation function ⋅ DT assigns to DT
  a set (DT)DT called the value space of DT.
* For each datatype DT ∈ NDT and each lexical form LV ∈ NLS(DT), the
  interpretation function ⋅ LS assigns to the pair ( LV , DT ) a data value
  ( LV , DT )LS ∈ (DT)DT.
* For each datatype DT ∈ NDT and each pair ( F , v ) ∈ NFS(DT), the
  interpretation function ⋅ FS assigns to ( F , v ) the set ( F , v )FS ⊆
  (DT)DT."

The map is a parameter of everything downstream: the Direct Semantics, the
datatype rules dt-type2, dt-eq, dt-diff and dt-not-type, and both statements
of PR1. The Recommendation also requires that "If, however, D contains a
datatype DT from the OWL 2 datatype map, then ... are required to coincide
with the definitions for DT in the OWL 2 datatype map". XSD value spaces are
not formalised here; a statement proved for every `DatatypeMap` holds in
particular for the OWL 2 datatype map, which meets every field below.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- A datatype map D = ( NDT , NLS , NFS , ⋅ DT , ⋅ LS , ⋅ FS ). `Val` is the
set of data values, the union of the value spaces. NLS and ⋅LS are given
together by `ls`: `LV ∈ NLS(DT)` iff `ls DT LV = some v`, and then
`( LV , DT )LS = v`. NFS is `nfs` and ⋅FS is `fs`; ( F , v )FS is indexed by
the datatype, since §2.1 defines it "for each datatype DT ∈ NDT and each
pair ( F , v ) ∈ NFS(DT)". Membership tests are `Bool`, so whether a literal
is in the vocabulary is decidable. -/
structure DatatypeMap where
  /-- The data values. -/
  Val : Type
  /-- NDT. -/
  ndt : IRI → Bool
  /-- (DT)DT, the value space, for DT ∈ NDT. -/
  vs : IRI → Val → Prop
  /-- NLS and ⋅LS. -/
  ls : IRI → String → Option Val
  /-- NFS: ( F , v ) ∈ NFS(DT). -/
  nfs : IRI → IRI → Val → Bool
  /-- ⋅FS: w ∈ ( F , v )FS, for the datatype DT. -/
  fs : IRI → IRI → Val → Val → Prop
  /-- "NDT is a set of datatypes ... that does not contain the datatype
  rdfs:Literal." -/
  ndt_literal : ndt V.rdfsLiteral = false
  /-- NLS is defined on NDT only: "assigns to each datatype DT ∈ NDT a set
  NLS(DT)". -/
  ls_ndt : ∀ DT LV v, ls DT LV = some v → ndt DT = true
  /-- "( LV , DT )LS ∈ (DT)DT". -/
  ls_vs : ∀ DT LV v, ls DT LV = some v → vs DT v
  /-- NFS is defined on NDT only. -/
  nfs_ndt : ∀ DT F v, nfs DT F v = true → ndt DT = true
  /-- "( F , v )FS ⊆ (DT)DT". -/
  fs_vs : ∀ DT F v w, nfs DT F v = true → fs DT F v w → vs DT w
  /-- Data values are the members of the value spaces: `Val` is ⋃ (DT)DT. -/
  val_vs : ∀ v, ∃ DT, ndt DT = true ∧ vs DT v

namespace DatatypeMap
variable (D : DatatypeMap)

/-- The data value of a literal, ( LV , DT )LS, when the literal is in VLT:
"VLT is a set of literals LV^^DT for each datatype DT ∈ NDT and each lexical
form LV ∈ NLS(DT)" (§2.1). -/
def value (lt : Literal) : Option D.Val := D.ls lt.dt lt.lex

/-- `lt ∈ VLT`. Structural Spec §5.7: "The lexical form of each literal
occurring in an OWL 2 DL ontology MUST belong to the lexical space of the
literal's datatype." -/
def InVLT (lt : Literal) : Bool := (D.value lt).isSome

end DatatypeMap

/-- The datatypes OWL 2 RL supports. Profiles §4.2.1
(https://www.w3.org/TR/owl2-profiles/#Entities_3): "Finally, OWL 2 RL supports
the following datatypes: rdf:PlainLiteral rdf:XMLLiteral rdfs:Literal
xsd:decimal xsd:integer xsd:nonNegativeInteger xsd:nonPositiveInteger
xsd:positiveInteger xsd:negativeInteger xsd:long xsd:int xsd:short xsd:byte
xsd:unsignedLong xsd:unsignedInt xsd:unsignedShort xsd:unsignedByte
xsd:float xsd:double xsd:string xsd:normalizedString xsd:token xsd:language
xsd:Name xsd:NCName xsd:NMTOKEN xsd:boolean xsd:hexBinary xsd:base64Binary
xsd:anyURI xsd:dateTime xsd:dateTimeStamp", and "The owl:real and
owl:rational datatypes MUST NOT be used in OWL 2 RL." This is the range of
"each datatype dt supported in OWL 2 RL" in rules dt-type1, dt-type2 and
dt-not-type. -/
def rlDatatypes : List IRI :=
  [ .rdf "PlainLiteral", .rdf "XMLLiteral", .rdfs "Literal",
    .xsd "decimal", .xsd "integer", .xsd "nonNegativeInteger", .xsd "nonPositiveInteger",
    .xsd "positiveInteger", .xsd "negativeInteger", .xsd "long", .xsd "int", .xsd "short",
    .xsd "byte", .xsd "unsignedLong", .xsd "unsignedInt", .xsd "unsignedShort",
    .xsd "unsignedByte", .xsd "float", .xsd "double", .xsd "string",
    .xsd "normalizedString", .xsd "token", .xsd "language", .xsd "Name", .xsd "NCName",
    .xsd "NMTOKEN", .xsd "boolean", .xsd "hexBinary", .xsd "base64Binary", .xsd "anyURI",
    .xsd "dateTime", .xsd "dateTimeStamp" ]

theorem rlDatatypes_length : rlDatatypes.length = 32 := by decide

/-- The datatypes of the OWL 2 datatype map, Structural Spec §4.1-§4.8
(https://www.w3.org/TR/owl2-syntax/#Datatype_Maps): owl:real, owl:rational,
xsd:decimal, xsd:integer and its derived integer types (§4.1), xsd:double,
xsd:float (§4.2), rdf:PlainLiteral, xsd:string and its derived types (§4.3),
xsd:boolean (§4.4), xsd:hexBinary, xsd:base64Binary (§4.5), xsd:anyURI
(§4.6), xsd:dateTime, xsd:dateTimeStamp (§4.7), rdf:XMLLiteral (§4.8). These
are the RL datatypes without rdfs:Literal, plus owl:real and owl:rational. -/
def owl2DatatypeMapIRIs : List IRI :=
  rlDatatypes.filter (· != V.rdfsLiteral) ++ [V.owlReal, V.owlRational]

theorem owl2DatatypeMapIRIs_length : owl2DatatypeMapIRIs.length = 33 := by decide

namespace DatatypeMap
variable (D : DatatypeMap)

/-- "the data value of lt is contained in the value space of dt", for a
datatype supported in OWL 2 RL. The value space of rdfs:Literal is not part
of D (NDT excludes it); in every interpretation (rdfs:Literal)DT = ΔD
(Direct Semantics §2.2), so every data value is in it. -/
def InValueSpace (dt : IRI) (v : D.Val) : Prop :=
  dt = V.rdfsLiteral ∨ (D.ndt dt = true ∧ D.vs dt v)

/-- "the data value of lt is not contained in the value space of dt": dt
must have a value space in D, so dt ∈ NDT. -/
def NotInValueSpace (dt : IRI) (v : D.Val) : Prop :=
  D.ndt dt = true ∧ ¬ D.vs dt v

end DatatypeMap

end Full
end OwlRlPr1
