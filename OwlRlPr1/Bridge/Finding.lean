import OwlRlPr1.Bridge.Yes
import OwlRlPr1.Full.Sound.Gaps

/-!
# Finding 10: OOCert's cls-int1 arm accepts an empty intersection

`OOCert.checkStep` checks a cls-int1 step by walking the list of the
`owl:intersectionOf` triple (`takeChain`) and requiring `x rdf:type m` for
each member `m` (`allTyped`). For the list `rdf:nil` the walk returns no
members and the step needs no typing premise, so OOCert accepts
`x rdf:type c` from `c owl:intersectionOf rdf:nil` alone, for any `x`
(`accepted`). Rule cls-int1 of Table 6 is stated for `LIST[?x, ?c1, ...,
?cn]`, and the pinned family `t6_r5 : ∀ n, 1 ≤ n → (clsInt1 n).Holds M` has
no member of length 0; no other rule concludes the triple. `not_entailed`
shows that the conclusion does not follow: the Herbrand structure of the
closure `C` of the graph under every rule (computed by `saturate`, checked
by `structCheck`) satisfies `RLTheory Dnil` and FO(G) under both readings,
and `x rdf:type c` is not in it. The datatype map `Dnil` has no data
values, so its datatype rules have no instances.

The bridge refuses the step (`refused`, by `armOK`). The case cannot arise
from a well-formed O1: `ObjectIntersectionOf` and `DataIntersectionOf` take
at least two operands, so `RDF(O1)` has no `owl:intersectionOf rdf:nil`
triple, and the bridge requires the list triple to be asserted and in
`RDF(O1)`.
-/

namespace OwlRlPr1
namespace Bridge
namespace Finding10

open Full

def c : OOCert.Term := "<http://example.org/C>"
def x : OOCert.Term := "<http://example.org/x>"

/-- The asserted graph, in OOCert's spelling. -/
def A : List OOCert.Triple := [⟨c, OOCert.V.intersectionOf, OOCert.V.nil⟩]

/-- The step: cls-int1 with the list `rdf:nil` and no typing premise. -/
def step : OOCert.Step :=
  ⟨.clsInt1, [⟨c, OOCert.V.intersectionOf, OOCert.V.nil⟩], ⟨x, OOCert.V.type, c⟩⟩

/-- OOCert's checker accepts the certificate. -/
theorem accepted : OOCert.checkCert A [step] = true := by
  simp only [OOCert.checkCert, OOCert.checkAll, OOCert.checkStep, step, A,
    Std.HashSet.contains_ofList, Std.HashSet.contains_empty]
  decide

/-- The bridge refuses the step. -/
theorem refused : armOK step = false := by decide

def cN : Node := .iri (.user "http://example.org/C")
def xN : Node := .iri (.user "http://example.org/x")

/-- The lookup the decoder uses for the two IRIs. -/
def lk : String → Option Node := fun s => lookupL [(c, cN), (x, xN)] s

/-- The graph and the conclusion, decoded. -/
def G : Graph := [⟨cN, .iri (.owl "intersectionOf"), .iri (.rdf "nil")⟩]
def t : Full.Triple := ⟨xN, .iri (.rdf "type"), cN⟩

theorem decodes : A.map (decT (decode lk)) = G ∧ decT (decode lk) step.conclusion = t := by
  decide

/-- The closure of `G` under every rule, for `Dnil` (computed by
`saturate`). -/
def C : Graph := [⟨.iri (.user "http://example.org/C"), .iri (.owl "intersectionOf"), .iri (.rdf "nil")⟩,
    ⟨.iri (.user "http://example.org/C"), .iri (.owl "sameAs"), .iri (.user "http://example.org/C")⟩,
    ⟨.iri (.owl "intersectionOf"), .iri (.owl "sameAs"), .iri (.owl "intersectionOf")⟩,
    ⟨.iri (.rdf "nil"), .iri (.owl "sameAs"), .iri (.rdf "nil")⟩,
    ⟨.iri (.owl "Thing"), .iri (.rdf "type"), .iri (.owl "Class")⟩,
    ⟨.iri (.owl "Nothing"), .iri (.rdf "type"), .iri (.owl "Class")⟩,
    ⟨.iri (.rdfs "label"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.rdfs "comment"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.rdfs "seeAlso"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.rdfs "isDefinedBy"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.owl "deprecated"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.owl "versionInfo"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.owl "priorVersion"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.owl "backwardCompatibleWith"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.owl "incompatibleWith"), .iri (.rdf "type"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.rdf "PlainLiteral"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.rdf "XMLLiteral"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.rdfs "Literal"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "decimal"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "integer"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "nonNegativeInteger"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "nonPositiveInteger"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "positiveInteger"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "negativeInteger"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "long"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "int"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "short"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "byte"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "unsignedLong"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "unsignedInt"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "unsignedShort"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "unsignedByte"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "float"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "double"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "string"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "normalizedString"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "token"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "language"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "Name"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "NCName"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "NMTOKEN"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "boolean"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "hexBinary"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "base64Binary"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "anyURI"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "dateTime"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.xsd "dateTimeStamp"), .iri (.rdf "type"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.owl "sameAs"), .iri (.owl "sameAs"), .iri (.owl "sameAs")⟩,
    ⟨.iri (.owl "Thing"), .iri (.owl "sameAs"), .iri (.owl "Thing")⟩,
    ⟨.iri (.rdf "type"), .iri (.owl "sameAs"), .iri (.rdf "type")⟩,
    ⟨.iri (.owl "Class"), .iri (.owl "sameAs"), .iri (.owl "Class")⟩,
    ⟨.iri (.owl "Nothing"), .iri (.owl "sameAs"), .iri (.owl "Nothing")⟩,
    ⟨.iri (.rdfs "label"), .iri (.owl "sameAs"), .iri (.rdfs "label")⟩,
    ⟨.iri (.owl "AnnotationProperty"), .iri (.owl "sameAs"), .iri (.owl "AnnotationProperty")⟩,
    ⟨.iri (.rdfs "comment"), .iri (.owl "sameAs"), .iri (.rdfs "comment")⟩,
    ⟨.iri (.rdfs "seeAlso"), .iri (.owl "sameAs"), .iri (.rdfs "seeAlso")⟩,
    ⟨.iri (.rdfs "isDefinedBy"), .iri (.owl "sameAs"), .iri (.rdfs "isDefinedBy")⟩,
    ⟨.iri (.owl "deprecated"), .iri (.owl "sameAs"), .iri (.owl "deprecated")⟩,
    ⟨.iri (.owl "versionInfo"), .iri (.owl "sameAs"), .iri (.owl "versionInfo")⟩,
    ⟨.iri (.owl "priorVersion"), .iri (.owl "sameAs"), .iri (.owl "priorVersion")⟩,
    ⟨.iri (.owl "backwardCompatibleWith"), .iri (.owl "sameAs"), .iri (.owl "backwardCompatibleWith")⟩,
    ⟨.iri (.owl "incompatibleWith"), .iri (.owl "sameAs"), .iri (.owl "incompatibleWith")⟩,
    ⟨.iri (.rdf "PlainLiteral"), .iri (.owl "sameAs"), .iri (.rdf "PlainLiteral")⟩,
    ⟨.iri (.rdfs "Datatype"), .iri (.owl "sameAs"), .iri (.rdfs "Datatype")⟩,
    ⟨.iri (.rdf "XMLLiteral"), .iri (.owl "sameAs"), .iri (.rdf "XMLLiteral")⟩,
    ⟨.iri (.rdfs "Literal"), .iri (.owl "sameAs"), .iri (.rdfs "Literal")⟩,
    ⟨.iri (.xsd "decimal"), .iri (.owl "sameAs"), .iri (.xsd "decimal")⟩,
    ⟨.iri (.xsd "integer"), .iri (.owl "sameAs"), .iri (.xsd "integer")⟩,
    ⟨.iri (.xsd "nonNegativeInteger"), .iri (.owl "sameAs"), .iri (.xsd "nonNegativeInteger")⟩,
    ⟨.iri (.xsd "nonPositiveInteger"), .iri (.owl "sameAs"), .iri (.xsd "nonPositiveInteger")⟩,
    ⟨.iri (.xsd "positiveInteger"), .iri (.owl "sameAs"), .iri (.xsd "positiveInteger")⟩,
    ⟨.iri (.xsd "negativeInteger"), .iri (.owl "sameAs"), .iri (.xsd "negativeInteger")⟩,
    ⟨.iri (.xsd "long"), .iri (.owl "sameAs"), .iri (.xsd "long")⟩,
    ⟨.iri (.xsd "int"), .iri (.owl "sameAs"), .iri (.xsd "int")⟩,
    ⟨.iri (.xsd "short"), .iri (.owl "sameAs"), .iri (.xsd "short")⟩,
    ⟨.iri (.xsd "byte"), .iri (.owl "sameAs"), .iri (.xsd "byte")⟩,
    ⟨.iri (.xsd "unsignedLong"), .iri (.owl "sameAs"), .iri (.xsd "unsignedLong")⟩,
    ⟨.iri (.xsd "unsignedInt"), .iri (.owl "sameAs"), .iri (.xsd "unsignedInt")⟩,
    ⟨.iri (.xsd "unsignedShort"), .iri (.owl "sameAs"), .iri (.xsd "unsignedShort")⟩,
    ⟨.iri (.xsd "unsignedByte"), .iri (.owl "sameAs"), .iri (.xsd "unsignedByte")⟩,
    ⟨.iri (.xsd "float"), .iri (.owl "sameAs"), .iri (.xsd "float")⟩,
    ⟨.iri (.xsd "double"), .iri (.owl "sameAs"), .iri (.xsd "double")⟩,
    ⟨.iri (.xsd "string"), .iri (.owl "sameAs"), .iri (.xsd "string")⟩,
    ⟨.iri (.xsd "normalizedString"), .iri (.owl "sameAs"), .iri (.xsd "normalizedString")⟩,
    ⟨.iri (.xsd "token"), .iri (.owl "sameAs"), .iri (.xsd "token")⟩,
    ⟨.iri (.xsd "language"), .iri (.owl "sameAs"), .iri (.xsd "language")⟩,
    ⟨.iri (.xsd "Name"), .iri (.owl "sameAs"), .iri (.xsd "Name")⟩,
    ⟨.iri (.xsd "NCName"), .iri (.owl "sameAs"), .iri (.xsd "NCName")⟩,
    ⟨.iri (.xsd "NMTOKEN"), .iri (.owl "sameAs"), .iri (.xsd "NMTOKEN")⟩,
    ⟨.iri (.xsd "boolean"), .iri (.owl "sameAs"), .iri (.xsd "boolean")⟩,
    ⟨.iri (.xsd "hexBinary"), .iri (.owl "sameAs"), .iri (.xsd "hexBinary")⟩,
    ⟨.iri (.xsd "base64Binary"), .iri (.owl "sameAs"), .iri (.xsd "base64Binary")⟩,
    ⟨.iri (.xsd "anyURI"), .iri (.owl "sameAs"), .iri (.xsd "anyURI")⟩,
    ⟨.iri (.xsd "dateTime"), .iri (.owl "sameAs"), .iri (.xsd "dateTime")⟩,
    ⟨.iri (.xsd "dateTimeStamp"), .iri (.owl "sameAs"), .iri (.xsd "dateTimeStamp")⟩,
    ⟨.iri (.owl "Nothing"), .iri (.rdfs "subClassOf"), .iri (.owl "Nothing")⟩,
    ⟨.iri (.owl "Nothing"), .iri (.owl "equivalentClass"), .iri (.owl "Nothing")⟩,
    ⟨.iri (.owl "Nothing"), .iri (.rdfs "subClassOf"), .iri (.owl "Thing")⟩,
    ⟨.iri (.owl "Thing"), .iri (.rdfs "subClassOf"), .iri (.owl "Thing")⟩,
    ⟨.iri (.owl "Thing"), .iri (.owl "equivalentClass"), .iri (.owl "Thing")⟩,
    ⟨.iri (.rdfs "subClassOf"), .iri (.owl "sameAs"), .iri (.rdfs "subClassOf")⟩,
    ⟨.iri (.owl "equivalentClass"), .iri (.owl "sameAs"), .iri (.owl "equivalentClass")⟩]


/-- An index over a list, without hashing, so the kernel can run the
matcher. -/
def Idx.ofList (L : Graph) : Idx where
  all := L
  mem := fun t => L.contains t
  byS := fun n => L.filter (·.s == n)
  byP := fun n => L.filter (·.p == n)
  byO := fun n => L.filter (·.o == n)

theorem Idx.ofList_ok (L : Graph) : (Idx.ofList L).OK := by
  intro t ht
  have hm : t ∈ L := List.contains_iff_mem.1 ht
  simp [Idx.ofList, hm]

set_option maxRecDepth 100000 in
theorem closed : structCheck (Idx.ofList C) = true := by decide

/-- **Finding 10.** OOCert accepts `x rdf:type c` from
`c owl:intersectionOf rdf:nil`, and `RLTheory Dnil` with FO(G) does not
entail it, under either reading. -/
theorem not_entailed (rd : Reading) :
    OOCert.checkCert A [step] = true ∧
    ¬ FOEntails ((RLTheory Sound.Gap.Dnil).add (rd.FO G)) (FOsk [t]) := by
  refine ⟨accepted, fun hent => ?_⟩
  let M := herb (Idx.ofList C).mem
  let ρ : Var → M.D := fun _ => .iri (.user "")
  have hsub : ∀ u ∈ G, (Idx.ofList C).mem u = true := by decide
  have hG : (FOsk G).sat M ρ := by
    rw [sat_FOsk]
    intro u hu
    show (Idx.ofList C).mem ⟨_, _, _⟩ = true
    rw [nodeVal_herb, nodeVal_herb, nodeVal_herb]
    exact hsub u hu
  have h := hent M ρ (by
    intro ψ hψ
    rcases hψ with rfl | ⟨nm, r, hr, rfl⟩
    · cases rd
      · exact FOsk_imp_FOex M ρ hG
      · exact hG
    · apply (Rule.sat_toFormula r M ρ).2
      by_cases hd : nm = .dtType2 ∨ nm = .dtEq ∨ nm = .dtDiff ∨ nm = .dtNotType
      · exfalso
        rcases hd with rfl | rfl | rfl | rfl
        · obtain ⟨_, _, _, _, hv, _⟩ := hr; simp [DatatypeMap.value, Sound.Gap.Dnil] at hv
        · obtain ⟨_, _, _, hv, _⟩ := hr; simp [DatatypeMap.value, Sound.Gap.Dnil] at hv
        · obtain ⟨_, _, _, _, hv, _⟩ := hr; simp [DatatypeMap.value, Sound.Gap.Dnil] at hv
        · obtain ⟨_, _, _, _, hv, _⟩ := hr; simp [DatatypeMap.value, Sound.Gap.Dnil] at hv
      · simp only [not_or] at hd
        exact struct_holds (Idx.ofList_ok C) closed _ hd hr)
  have := sat_FOsk.1 h t (List.mem_singleton_self _)
  rw [nodeVal_herb, nodeVal_herb, nodeVal_herb] at this
  have hno : (Idx.ofList C).mem t = false := by decide
  change (Idx.ofList C).mem ⟨t.s, t.p, t.o⟩ = true at this
  rw [hno] at this
  exact Bool.false_ne_true this

end Finding10
end Bridge
end OwlRlPr1
