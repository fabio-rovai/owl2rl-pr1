import OwlRlPr1.Bridge.Cert
import OwlRlPr1.Bridge.LitTable

/-!
# Decoding OOCert terms

OOCert keeps a term in its N-Triples spelling. `decode lk` turns a spelling
into a `Node` of `Full/RDF.lean`: the vocabulary terms OOCert's checkers
compare against first (`vocab`), then a supplied lookup `lk` (the blank-node
bijection, and any literal the front end spells differently), then an
N-Triples parser. Nothing about `lk` or the parser is trusted: the bridge
checks the decoded graph against `RDF(O1)` and `RDF(O2)`, so a wrong decoding
can only make a check fail. What the proofs need is `VocOK`, that the
vocabulary is decoded right, and `decode_voc` proves it for every `lk`.
-/

namespace OwlRlPr1
namespace Bridge

open Full

/-- The vocabulary of `OOCert.V` and `OOCert.RV`, with its nodes. -/
def vocab : List (String × Node) :=
  [(OOCert.V.type, .iri (.rdf "type")),
   (OOCert.V.first, .iri (.rdf "first")),
   (OOCert.V.rest, .iri (.rdf "rest")),
   (OOCert.V.nil, .iri (.rdf "nil")),
   (OOCert.V.subClassOf, .iri (.rdfs "subClassOf")),
   (OOCert.V.subPropertyOf, .iri (.rdfs "subPropertyOf")),
   (OOCert.V.domain, .iri (.rdfs "domain")),
   (OOCert.V.range, .iri (.rdfs "range")),
   (OOCert.V.transitiveProperty, .iri (.owl "TransitiveProperty")),
   (OOCert.V.symmetricProperty, .iri (.owl "SymmetricProperty")),
   (OOCert.V.inverseOf, .iri (.owl "inverseOf")),
   (OOCert.V.sameAs, .iri (.owl "sameAs")),
   (OOCert.V.equivalentClass, .iri (.owl "equivalentClass")),
   (OOCert.V.equivalentProperty, .iri (.owl "equivalentProperty")),
   (OOCert.V.onProperty, .iri (.owl "onProperty")),
   (OOCert.V.someValuesFrom, .iri (.owl "someValuesFrom")),
   (OOCert.V.allValuesFrom, .iri (.owl "allValuesFrom")),
   (OOCert.V.hasValue, .iri (.owl "hasValue")),
   (OOCert.V.intersectionOf, .iri (.owl "intersectionOf")),
   (OOCert.V.unionOf, .iri (.owl "unionOf")),
   (OOCert.V.oneOf, .iri (.owl "oneOf")),
   (OOCert.RV.disjointWith, .iri (.owl "disjointWith")),
   (OOCert.RV.complementOf, .iri (.owl "complementOf")),
   (OOCert.RV.nothing, .iri (.owl "Nothing")),
   (OOCert.RV.irreflexiveProperty, .iri (.owl "IrreflexiveProperty")),
   (OOCert.RV.asymmetricProperty, .iri (.owl "AsymmetricProperty")),
   (OOCert.RV.propertyDisjointWith, .iri (.owl "propertyDisjointWith")),
   (OOCert.RV.differentFrom, .iri (.owl "differentFrom")),
   (OOCert.RV.sourceIndividual, .iri (.owl "sourceIndividual")),
   (OOCert.RV.assertionProperty, .iri (.owl "assertionProperty")),
   (OOCert.RV.targetIndividual, .iri (.owl "targetIndividual")),
   (OOCert.RV.targetValue, .iri (.owl "targetValue")),
   (OOCert.RV.maxCardinality, .iri (.owl "maxCardinality")),
   (OOCert.RV.maxQualifiedCardinality, .iri (.owl "maxQualifiedCardinality")),
   (OOCert.RV.onClass, .iri (.owl "onClass")),
   (OOCert.RV.thing, .iri (.owl "Thing")),
   (OOCert.RV.zero, nnInt 0)]

/-- `τ` decodes each vocabulary term to the node of its IRI. -/
structure VocOK (τ : OOCert.Term → Node) : Prop where
  type : τ OOCert.V.type = .iri (.rdf "type")
  first : τ OOCert.V.first = .iri (.rdf "first")
  rest : τ OOCert.V.rest = .iri (.rdf "rest")
  nil : τ OOCert.V.nil = .iri (.rdf "nil")
  subClassOf : τ OOCert.V.subClassOf = .iri (.rdfs "subClassOf")
  subPropertyOf : τ OOCert.V.subPropertyOf = .iri (.rdfs "subPropertyOf")
  domain : τ OOCert.V.domain = .iri (.rdfs "domain")
  range : τ OOCert.V.range = .iri (.rdfs "range")
  transitiveProperty : τ OOCert.V.transitiveProperty = .iri (.owl "TransitiveProperty")
  symmetricProperty : τ OOCert.V.symmetricProperty = .iri (.owl "SymmetricProperty")
  inverseOf : τ OOCert.V.inverseOf = .iri (.owl "inverseOf")
  sameAs : τ OOCert.V.sameAs = .iri (.owl "sameAs")
  equivalentClass : τ OOCert.V.equivalentClass = .iri (.owl "equivalentClass")
  equivalentProperty : τ OOCert.V.equivalentProperty = .iri (.owl "equivalentProperty")
  onProperty : τ OOCert.V.onProperty = .iri (.owl "onProperty")
  someValuesFrom : τ OOCert.V.someValuesFrom = .iri (.owl "someValuesFrom")
  allValuesFrom : τ OOCert.V.allValuesFrom = .iri (.owl "allValuesFrom")
  hasValue : τ OOCert.V.hasValue = .iri (.owl "hasValue")
  intersectionOf : τ OOCert.V.intersectionOf = .iri (.owl "intersectionOf")
  unionOf : τ OOCert.V.unionOf = .iri (.owl "unionOf")
  oneOf : τ OOCert.V.oneOf = .iri (.owl "oneOf")
  disjointWith : τ OOCert.RV.disjointWith = .iri (.owl "disjointWith")
  complementOf : τ OOCert.RV.complementOf = .iri (.owl "complementOf")
  nothing : τ OOCert.RV.nothing = .iri (.owl "Nothing")
  irreflexiveProperty : τ OOCert.RV.irreflexiveProperty = .iri (.owl "IrreflexiveProperty")
  asymmetricProperty : τ OOCert.RV.asymmetricProperty = .iri (.owl "AsymmetricProperty")
  propertyDisjointWith : τ OOCert.RV.propertyDisjointWith = .iri (.owl "propertyDisjointWith")
  differentFrom : τ OOCert.RV.differentFrom = .iri (.owl "differentFrom")
  sourceIndividual : τ OOCert.RV.sourceIndividual = .iri (.owl "sourceIndividual")
  assertionProperty : τ OOCert.RV.assertionProperty = .iri (.owl "assertionProperty")
  targetIndividual : τ OOCert.RV.targetIndividual = .iri (.owl "targetIndividual")
  targetValue : τ OOCert.RV.targetValue = .iri (.owl "targetValue")
  maxCardinality : τ OOCert.RV.maxCardinality = .iri (.owl "maxCardinality")
  maxQualifiedCardinality : τ OOCert.RV.maxQualifiedCardinality = .iri (.owl "maxQualifiedCardinality")
  onClass : τ OOCert.RV.onClass = .iri (.owl "onClass")
  thing : τ OOCert.RV.thing = .iri (.owl "Thing")
  zero : τ OOCert.RV.zero = nnInt 0

/-! ## The parser (untrusted) -/

def nsRdf : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def nsRdfs : String := "http://www.w3.org/2000/01/rdf-schema#"
def nsXsd : String := "http://www.w3.org/2001/XMLSchema#"
def nsOwl : String := "http://www.w3.org/2002/07/owl#"

/-- A full IRI, with the four reserved namespaces sent to their
constructors (§2.4: an IRI is reserved when it is in one of them). -/
def parseIRI (s : String) : IRI :=
  if s.startsWith nsRdf then .rdf (s.drop nsRdf.length).toString
  else if s.startsWith nsRdfs then .rdfs (s.drop nsRdfs.length).toString
  else if s.startsWith nsXsd then .xsd (s.drop nsXsd.length).toString
  else if s.startsWith nsOwl then .owl (s.drop nsOwl.length).toString
  else .user s

/-- The full IRI of an `IRI`. -/
def IRI.full : IRI → String
  | .rdf n => nsRdf ++ n
  | .rdfs n => nsRdfs ++ n
  | .xsd n => nsXsd ++ n
  | .owl n => nsOwl ++ n
  | .user s => s

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexNum : List Char → Option Nat
  | [] => some 0
  | c :: cs => do
    let d ← hexVal c
    let r ← hexNum cs
    pure (d * 16 ^ cs.length + r)

/-- N-Triples string escapes. -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
      let n ← hexNum [a, b, c, d]; let r ← unescape rest; pure (Char.ofNat n :: r)
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest => do
      let n ← hexNum [a, b, c, d, e, f, g, h]; let r ← unescape rest; pure (Char.ofNat n :: r)
  | '\\' :: c :: rest => do
      let c' ← match c with
        | 't' => some '\t' | 'b' => some (Char.ofNat 8) | 'n' => some '\n' | 'r' => some '\r'
        | 'f' => some (Char.ofNat 12) | '"' => some '"' | '\'' => some '\'' | '\\' => some '\\'
        | _ => none
      let r ← unescape rest; pure (c' :: r)
  | c :: rest => do let r ← unescape rest; pure (c :: r)

/-- An N-Triples literal. A simple literal `"abc"` is the OWL 2 literal
`"abc@"^^rdf:PlainLiteral` and `"abc"@tag` is `"abc@tag"^^rdf:PlainLiteral`
(Mapping to RDF Graphs, Table 1); `"lex"^^<dt>` is itself. -/
def parseLit? (t : String) : Option Literal := do
  let cs := t.toList
  match cs with
  | '"' :: rest =>
    let i := rest.length - 1 - ((rest.reverse.findIdx? (· == '"')).getD rest.length)
    if i ≥ rest.length then none else
    let body ← unescape (rest.take i)
    let suffix := rest.drop (i + 1)
    match suffix with
    | [] => some ⟨String.ofList body ++ "@", .rdf "PlainLiteral"⟩
    | '@' :: tag => some ⟨String.ofList body ++ "@" ++ String.ofList tag, .rdf "PlainLiteral"⟩
    | '^' :: '^' :: '<' :: dt =>
      if dt.getLast? = some '>' then some ⟨String.ofList body, parseIRI (String.ofList dt.dropLast)⟩
      else none
    | _ => none
  | _ => none

/-- An N-Triples IRI or literal. Blank nodes come from the supplied lookup. -/
def parseTerm? (t : String) : Option Node :=
  if t.startsWith "<" && t.endsWith ">" then
    some (.iri (parseIRI (String.ofList (t.toList.drop 1).dropLast)))
  else if t.startsWith "\"" then (parseLit? t).map .lit
  else none

/-- The node a term that does not parse decodes to. It is a user IRI no
mapping produces, so a graph that contains it fails every structural check. -/
def junk (t : String) : Node := .iri (.user ("urn:x-bridge:unparsed:" ++ t))

/-- The decoder: vocabulary first, then the supplied lookup, then the parser. -/
def decode (lk : String → Option Node) (t : String) : Node :=
  match lookupL vocab t with
  | some n => n
  | none =>
    match lk t with
    | some n => n
    | none => (parseTerm? t).getD (junk t)

theorem decode_vocab {lk : String → Option Node} {t : String} {n : Node}
    (h : lookupL vocab t = some n) : decode lk t = n := by
  simp [decode, h]

/-- The decoder gets the vocabulary right whatever the supplied lookup. -/
theorem decode_voc (lk : String → Option Node) : VocOK (decode lk) where
  type := decode_vocab (by decide)
  first := decode_vocab (by decide)
  rest := decode_vocab (by decide)
  nil := decode_vocab (by decide)
  subClassOf := decode_vocab (by decide)
  subPropertyOf := decode_vocab (by decide)
  domain := decode_vocab (by decide)
  range := decode_vocab (by decide)
  transitiveProperty := decode_vocab (by decide)
  symmetricProperty := decode_vocab (by decide)
  inverseOf := decode_vocab (by decide)
  sameAs := decode_vocab (by decide)
  equivalentClass := decode_vocab (by decide)
  equivalentProperty := decode_vocab (by decide)
  onProperty := decode_vocab (by decide)
  someValuesFrom := decode_vocab (by decide)
  allValuesFrom := decode_vocab (by decide)
  hasValue := decode_vocab (by decide)
  intersectionOf := decode_vocab (by decide)
  unionOf := decode_vocab (by decide)
  oneOf := decode_vocab (by decide)
  disjointWith := decode_vocab (by decide)
  complementOf := decode_vocab (by decide)
  nothing := decode_vocab (by decide)
  irreflexiveProperty := decode_vocab (by decide)
  asymmetricProperty := decode_vocab (by decide)
  propertyDisjointWith := decode_vocab (by decide)
  differentFrom := decode_vocab (by decide)
  sourceIndividual := decode_vocab (by decide)
  assertionProperty := decode_vocab (by decide)
  targetIndividual := decode_vocab (by decide)
  targetValue := decode_vocab (by decide)
  maxCardinality := decode_vocab (by decide)
  maxQualifiedCardinality := decode_vocab (by decide)
  onClass := decode_vocab (by decide)
  thing := decode_vocab (by decide)
  zero := decode_vocab (by decide)

/-- An OOCert triple, decoded. -/
def decT (τ : OOCert.Term → Node) (t : OOCert.Triple) : Full.Triple := ⟨τ t.s, τ t.p, τ t.o⟩

/-- Through `M.nodeVal β`, a decoder that gets the vocabulary right gives a
map `ι` with `Voc`. -/
theorem voc_nodeVal {τ : OOCert.Term → Node} (h : VocOK τ) (M : Structure) (β : BNode → M.D) :
    Voc M (fun t => M.nodeVal β (τ t)) where
  type := by show M.nodeVal β (τ _) = _; rw [h.type]; rfl
  first := by show M.nodeVal β (τ _) = _; rw [h.first]; rfl
  rest := by show M.nodeVal β (τ _) = _; rw [h.rest]; rfl
  nil := by show M.nodeVal β (τ _) = _; rw [h.nil]; rfl
  subClassOf := by show M.nodeVal β (τ _) = _; rw [h.subClassOf]; rfl
  subPropertyOf := by show M.nodeVal β (τ _) = _; rw [h.subPropertyOf]; rfl
  domain := by show M.nodeVal β (τ _) = _; rw [h.domain]; rfl
  range := by show M.nodeVal β (τ _) = _; rw [h.range]; rfl
  transitiveProperty := by show M.nodeVal β (τ _) = _; rw [h.transitiveProperty]; rfl
  symmetricProperty := by show M.nodeVal β (τ _) = _; rw [h.symmetricProperty]; rfl
  inverseOf := by show M.nodeVal β (τ _) = _; rw [h.inverseOf]; rfl
  sameAs := by show M.nodeVal β (τ _) = _; rw [h.sameAs]; rfl
  equivalentClass := by show M.nodeVal β (τ _) = _; rw [h.equivalentClass]; rfl
  equivalentProperty := by show M.nodeVal β (τ _) = _; rw [h.equivalentProperty]; rfl
  onProperty := by show M.nodeVal β (τ _) = _; rw [h.onProperty]; rfl
  someValuesFrom := by show M.nodeVal β (τ _) = _; rw [h.someValuesFrom]; rfl
  allValuesFrom := by show M.nodeVal β (τ _) = _; rw [h.allValuesFrom]; rfl
  hasValue := by show M.nodeVal β (τ _) = _; rw [h.hasValue]; rfl
  intersectionOf := by show M.nodeVal β (τ _) = _; rw [h.intersectionOf]; rfl
  unionOf := by show M.nodeVal β (τ _) = _; rw [h.unionOf]; rfl
  oneOf := by show M.nodeVal β (τ _) = _; rw [h.oneOf]; rfl
  disjointWith := by show M.nodeVal β (τ _) = _; rw [h.disjointWith]; rfl
  complementOf := by show M.nodeVal β (τ _) = _; rw [h.complementOf]; rfl
  nothing := by show M.nodeVal β (τ _) = _; rw [h.nothing]; rfl
  irreflexiveProperty := by show M.nodeVal β (τ _) = _; rw [h.irreflexiveProperty]; rfl
  asymmetricProperty := by show M.nodeVal β (τ _) = _; rw [h.asymmetricProperty]; rfl
  propertyDisjointWith := by show M.nodeVal β (τ _) = _; rw [h.propertyDisjointWith]; rfl
  differentFrom := by show M.nodeVal β (τ _) = _; rw [h.differentFrom]; rfl
  sourceIndividual := by show M.nodeVal β (τ _) = _; rw [h.sourceIndividual]; rfl
  assertionProperty := by show M.nodeVal β (τ _) = _; rw [h.assertionProperty]; rfl
  targetIndividual := by show M.nodeVal β (τ _) = _; rw [h.targetIndividual]; rfl
  targetValue := by show M.nodeVal β (τ _) = _; rw [h.targetValue]; rfl
  maxCardinality := by show M.nodeVal β (τ _) = _; rw [h.maxCardinality]; rfl
  maxQualifiedCardinality := by show M.nodeVal β (τ _) = _; rw [h.maxQualifiedCardinality]; rfl
  onClass := by show M.nodeVal β (τ _) = _; rw [h.onClass]; rfl
  thing := by show M.nodeVal β (τ _) = _; rw [h.thing]; rfl
  zero := by show M.nodeVal β (τ _) = _; rw [h.zero]; rfl

end Bridge
end OwlRlPr1
