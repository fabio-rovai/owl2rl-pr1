import OwlRlPr1.Full.Statement

/-!
# The first-order structure built from a Direct model

For an ontology `O` (playing O1) and an interpretation `J` that satisfies it,
`model c β` is a first-order structure over the single predicate T. Its
domain holds the objects of `J` that pass a filter `keep` (NAMED for the
repaired theorem, everything for the guarded variant), the data values of
`J`, and terms that stand for the syntactic objects the RDF graphs and the
rules talk about: IRIs that are not individual names, inverse properties,
class expressions, data ranges, lists, the nodes of n-ary disjointness and
difference axioms, and negative property assertions.

`T(s, p, o)` is read by the kind of `p`, in the spirit of the "if"
semantics of RDF-Based Semantics:

* `rdf:type` is membership in the extension of `o`, which for a class
  expression is computed from its parts (`cx`), and for the reserved
  property classes (`owl:FunctionalProperty`, ...) is the corresponding
  property characteristic of `s`;
* `owl:sameAs` is identity and `owl:differentFrom` is difference;
* `rdfs:subClassOf`, `rdfs:subPropertyOf`, `rdfs:domain`, `rdfs:range` and
  their relatives are inclusions between extensions;
* the list vocabulary reads `lst` terms; `owl:intersectionOf`,
  `owl:unionOf`, `owl:oneOf`, `owl:hasKey` and `owl:propertyChainAxiom` are
  the semantic conditions on the list members;
* the restriction vocabulary (`owl:onProperty`, `owl:someValuesFrom`, ...)
  holds of a class-expression term exactly when it describes that term, and
  only for well-kinded restrictions (`WK`);
* any other reserved predicate is true of everything, and a user IRI is
  the object or data property it names in `O`.

Every semantic clause is stated through `typ` and `pext`, so each rule of
Tables 4-9 holds in the structure by construction (`Sound/Rules.lean`).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- Structural Spec §5.1-§5.6: reserved IRIs identify only the built-in
entities. "IRIs from the reserved vocabulary other than owl:Thing and
owl:Nothing MUST NOT be used to identify classes in an OWL 2 DL ontology",
"An IRI used to identify a datatype in an OWL 2 DL ontology MUST be
rdfs:Literal, or identify a datatype in the OWL 2 datatype map (see Section
4), or not be in the reserved vocabulary of OWL 2", "IRIs from the reserved
vocabulary other than owl:topObjectProperty and owl:bottomObjectProperty MUST
NOT be used to identify object properties", likewise for data properties and
the built-in annotation properties, and "IRIs from the reserved vocabulary
MUST NOT be used to identify named individuals in an OWL 2 DL ontology". The
allowed pairs are exactly the built-in declarations of Table 5
(`builtinDecls`). `Ontology.InRL` does not include this condition. -/
def Ontology.ReservedOK (O : Ontology) : Prop :=
  ∀ u ∈ O.uses, u.1.isReserved = true → u ∈ builtinDecls

instance (O : Ontology) : Decidable O.ReservedOK := by
  unfold Ontology.ReservedOK; exact inferInstance

/-- `"n"^^xsd:nonNegativeInteger`, the cardinality literal of Table 1. -/
def nnLit (n : Nat) : Literal := ⟨toString n, V.xsdNonNegativeInteger⟩

theorem nnInt_eq (n : Nat) : nnInt n = .lit (nnLit n) := rfl

/-- The datatype map gives the cardinality literals 0 and 1 different values
when it gives them values. The OWL 2 datatype map does (xsd:nonNegativeInteger
is an XSD integer type), and Direct Semantics §2.1 requires "If, however, D
contains a datatype DT from the OWL 2 datatype map, then NLS(DT), NFS(DT),
(DT)DT, ( LV , DT )LS for each LV ∈ NLS(DT), and ( F , v )FS for each ( F , v
) ∈ NFS(DT) are required to coincide with the definitions for DT in the OWL 2
datatype map". `DatatypeMap` does not impose this. -/
def DatatypeMap.SeparatesCards (D : DatatypeMap) : Prop :=
  ∀ v, D.value (nnLit 0) = some v → D.value (nnLit 1) ≠ some v

namespace Sound

/-- The data the structure is built from: the datatype map, O1, an
interpretation, and the objects kept in the domain. -/
structure Ctx where
  D : DatatypeMap
  O : Ontology
  J : Interp D
  keep : J.Obj → Prop
  keep_named : ∀ a, keep (J.ind (.named a))

/-- The domain. -/
inductive Dom (Ob Dt : Type) where
  | obj (o : Ob)
  | dat (d : Dt)
  | ent (i : IRI)
  | invP (P : IRI)
  | ce (CE : ClassExpr)
  | dr (DR : DataRange)
  | lst (l : List (Dom Ob Dt))
  | grp (l : List (Dom Ob Dt))
  | npa (a q b : Dom Ob Dt)
  | litE (lt : Literal)
  | junk

variable (c : Ctx)

abbrev Ob := {o : c.J.Obj // c.keep o}
abbrev E := Dom (Ob c) c.J.Dat

open Dom

def isObj : E c → Prop
  | .obj _ => True
  | _ => False

def isDat : E c → Prop
  | .dat _ => True
  | _ => False

/-- An IRI that O uses only as an individual, or not at all, and that is not
reserved: it denotes an individual. -/
def indName (i : IRI) : Bool :=
  !i.isReserved && c.O.uses.all fun u => u.1 != i || u.2 == .individual

def valIRI (i : IRI) : E c :=
  if indName c i then .obj ⟨c.J.ind (.named i), c.keep_named i⟩ else .ent i

noncomputable def valInd : Individual → E c
  | .named i => valIRI c i
  | .anon x => by
    classical
    exact if h : c.keep (c.J.ind (.anon x)) then .obj ⟨_, h⟩ else .junk

def litVal (lt : Literal) : E c :=
  match c.D.value lt with
  | some v => .dat (.inl v)
  | none => .litE lt

def valOPE : OPE → E c
  | .op P => valIRI c P
  | .inv P => .invP P

def valCE : ClassExpr → E c
  | .cls C => valIRI c C
  | CE => .ce CE

def valDR : DataRange → E c
  | .datatype DT => valIRI c DT
  | DR => .dr DR

def listVal : List (E c) → E c
  | [] => .ent (.rdf "nil")
  | e :: l => .lst (e :: l)

/-! ## Properties -/

def isObjPropI (i : IRI) : Prop := i.isReserved = false ∧ (i, Kind.objectProperty) ∈ c.O.uses

def isDataPropI (i : IRI) : Prop :=
  i.isReserved = false ∧ (i, Kind.objectProperty) ∉ c.O.uses ∧ (i, Kind.dataProperty) ∈ c.O.uses

def isObjProp : E c → Prop
  | .ent i => isObjPropI c i
  | .invP P => isObjPropI c P
  | _ => False

def isDataProp : E c → Prop
  | .ent i => isDataPropI c i
  | _ => False

def isProp (e : E c) : Prop := isObjProp c e ∨ isDataProp c e

def opRel (i : IRI) : E c → E c → Prop
  | .obj x, .obj y => c.J.op i x.1 y.1
  | _, _ => False

def dpRel (i : IRI) : E c → E c → Prop
  | .obj x, .dat d => c.J.dp i x.1 d
  | _, _ => False

/-- The extension of a user IRI as a predicate. -/
def pextI (i : IRI) (a b : E c) : Prop :=
  if (i, Kind.objectProperty) ∈ c.O.uses then opRel c i a b
  else if (i, Kind.dataProperty) ∈ c.O.uses then dpRel c i a b
  else True

/-- The extension of a property term. -/
def pext : E c → E c → E c → Prop
  | .ent i, a, b => pextI c i a b
  | .invP P, a, b => isObjPropI c P ∧ pextI c P b a
  | _, _, _ => False

/-! ## Classes -/

/-- The extension of an IRI as a class or datatype. -/
def cext1Ent (i : IRI) : E c → Prop
  | .obj o => (i = V.owlThing ∨ (i.isReserved = false ∧ (i, Kind.cls) ∈ c.O.uses)) ∧ c.J.cls i o.1
  | .dat d => i ≠ V.owlThing ∧ i ≠ V.owlNothing ∧
      (i.isReserved = true ∨ (i, Kind.datatype) ∈ c.O.uses) ∧ c.J.dt i d
  | _ => False

/-- `#{ y | S y } ≤ n` for the two values of `zeroOrOne`. -/
def maxSem (n : Nat) (S : E c → Prop) : Prop :=
  match n with
  | 0 => ∀ y, ¬ S y
  | 1 => ∀ y₁ y₂, S y₁ → S y₂ → y₁ = y₂
  | _ => True

mutual
/-- The extension of a data range, from its parts. -/
def dx : DataRange → E c → Prop
  | .datatype DT, x => cext1Ent c DT x
  | .intersectionOf DRs, x => dxAll DRs x
  | .unionOf DRs, x => dxAny DRs x
  | _, _ => False
def dxAll : List DataRange → E c → Prop
  | [], _ => True
  | DR :: DRs, x => dx DR x ∧ dxAll DRs x
def dxAny : List DataRange → E c → Prop
  | [], _ => False
  | DR :: DRs, x => dx DR x ∨ dxAny DRs x
end

mutual
/-- The extension of a class expression, from its parts. The constructors
outside OWL 2 RL have the empty extension. -/
noncomputable def cx : ClassExpr → E c → Prop
  | .cls C, x => cext1Ent c C x
  | .objectIntersectionOf CEs, x => cxAll CEs x
  | .objectUnionOf CEs, x => cxAny CEs x
  | .objectComplementOf CE, x => isObj c x ∧ ¬ cx CE x
  | .objectOneOf as, x => ∃ a ∈ as, x = valInd c a
  | .objectSomeValuesFrom P CE, x => ∃ y, pext c (valOPE c P) x y ∧ cx CE y
  | .objectAllValuesFrom P CE, x => isObj c x ∧ ∀ y, pext c (valOPE c P) x y → cx CE y
  | .objectHasValue P a, x => pext c (valOPE c P) x (valInd c a)
  | .objectMaxCardinality n P, x => isObj c x ∧ maxSem c n (pext c (valOPE c P) x)
  | .objectMaxCardinalityQ n P CE, x =>
      isObj c x ∧ maxSem c n (fun y => pext c (valOPE c P) x y ∧ cx CE y)
  | .dataSomeValuesFrom [P] DR, x => ∃ y, pext c (valIRI c P) x y ∧ dx c DR y
  | .dataAllValuesFrom [P] DR, x => isObj c x ∧ ∀ y, pext c (valIRI c P) x y → dx c DR y
  | .dataHasValue P lt, x => pext c (valIRI c P) x (litVal c lt)
  | .dataMaxCardinality n P, x => isObj c x ∧ maxSem c n (pext c (valIRI c P) x)
  | .dataMaxCardinalityQ n P DR, x =>
      isObj c x ∧ maxSem c n (fun y => pext c (valIRI c P) x y ∧ dx c DR y)
  | _, _ => False
noncomputable def cxAll : List ClassExpr → E c → Prop
  | [], _ => True
  | CE :: CEs, x => cx CE x ∧ cxAll CEs x
noncomputable def cxAny : List ClassExpr → E c → Prop
  | [], _ => False
  | CE :: CEs, x => cx CE x ∨ cxAny CEs x
end

/-- The reserved classes whose instances are syntactic objects. -/
inductive MK where
  | none | cls | objProp | dataProp | named | fp | ifp | irp | symp | asyp | trp
  | allDiff | adc | adp | top
  deriving DecidableEq

def mk : IRI → MK
  | .owl "Class" => .cls
  | .owl "ObjectProperty" => .objProp
  | .owl "DatatypeProperty" => .dataProp
  | .owl "NamedIndividual" => .named
  | .owl "FunctionalProperty" => .fp
  | .owl "InverseFunctionalProperty" => .ifp
  | .owl "IrreflexiveProperty" => .irp
  | .owl "SymmetricProperty" => .symp
  | .owl "AsymmetricProperty" => .asyp
  | .owl "TransitiveProperty" => .trp
  | .owl "AllDifferent" => .allDiff
  | .owl "AllDisjointClasses" => .adc
  | .owl "AllDisjointProperties" => .adp
  | .owl "Restriction" => .top
  | .owl "Ontology" => .top
  | .owl "AnnotationProperty" => .top
  | .owl "NegativePropertyAssertion" => .top
  | .owl "Axiom" => .top
  | .owl "Annotation" => .top
  | .owl "ReflexiveProperty" => .top
  | .rdfs "Datatype" => .top
  | _ => .none

/-- The extension of a term as a class, with the reserved classes of `mk`
empty: the level below them. -/
noncomputable def ext1 (cl y : E c) : Prop :=
  match cl with
  | .ent i => mk i = .none ∧ cext1Ent c i y
  | .ce CE => cx c CE y
  | .dr DR => dx c DR y
  | _ => False

def nonMeta (e : E c) : Prop := ∀ i, e = .ent i → mk i = .none

def namedE : E c → Prop
  | .obj o => c.J.named o.1
  | _ => False

/-- The extensions of the reserved classes of `mk`. -/
noncomputable def metaSem : MK → E c → Prop
  | .none, _ => False
  | .cls, x => nonMeta c x ∧ ∀ y, ext1 c x y → isObj c y
  | .objProp, x => isObjProp c x
  | .dataProp, x => isDataProp c x
  | .named, x => namedE c x
  | .fp, x => isProp c x ∧ ∀ a b₁ b₂, pext c x a b₁ → pext c x a b₂ → b₁ = b₂
  | .ifp, x => isProp c x ∧ ∀ a₁ a₂ b, pext c x a₁ b → pext c x a₂ b → a₁ = a₂
  | .irp, x => isProp c x ∧ ∀ a, ¬ pext c x a a
  | .symp, x => isProp c x ∧ ∀ a b, pext c x a b → pext c x b a
  | .asyp, x => isProp c x ∧ ∀ a b, pext c x a b → ¬ pext c x b a
  | .trp, x => isProp c x ∧ ∀ a b d, pext c x a b → pext c x b d → pext c x a d
  | .allDiff, x => ∃ l, x = .grp l ∧ Interp.DistinctPairs l (· ≠ ·)
  | .adc, x => ∃ l, x = .grp l ∧ (∀ e ∈ l, nonMeta c e) ∧
      Interp.DistinctPairs l (fun e e' => ∀ z, ¬ (ext1 c e z ∧ ext1 c e' z))
  | .adp, x => ∃ l, x = .grp l ∧ (∀ e ∈ l, isProp c e) ∧
      Interp.DistinctPairs l (fun e e' => ∀ a b, ¬ (pext c e a b ∧ pext c e' a b))
  | .top, _ => True

/-- `T(x, rdf:type, cl)`. -/
noncomputable def typ (x cl : E c) : Prop :=
  match cl with
  | .ent i => if mk i = .none then cext1Ent c i x else metaSem c (mk i) x
  | _ => ext1 c cl x

/-! ## Restrictions -/

def nonMetaCE : ClassExpr → Prop
  | .cls C => mk C = .none
  | _ => True

/-- Well-kinded restrictions: the property has the kind the restriction
needs, the cardinality is 0 or 1, and the filler is not a reserved class of
`mk` (a data filler is an RL data range). -/
def WK : ClassExpr → Prop
  | .objectSomeValuesFrom P CE => isObjProp c (valOPE c P) ∧ nonMetaCE CE
  | .objectAllValuesFrom P CE => isObjProp c (valOPE c P) ∧ nonMetaCE CE
  | .objectHasValue P _ => isObjProp c (valOPE c P)
  | .objectMaxCardinality n P => isObjProp c (valOPE c P) ∧ n ≤ 1
  | .objectMaxCardinalityQ n P CE => isObjProp c (valOPE c P) ∧ n ≤ 1 ∧ nonMetaCE CE
  | .dataSomeValuesFrom [P] DR => isDataProp c (valIRI c P) ∧ DR.isRL = true
  | .dataAllValuesFrom [P] DR => isDataProp c (valIRI c P) ∧ DR.isRL = true
  | .dataHasValue P _ => isDataProp c (valIRI c P)
  | .dataMaxCardinality n P => isDataProp c (valIRI c P) ∧ n ≤ 1
  | .dataMaxCardinalityQ n P DR => isDataProp c (valIRI c P) ∧ n ≤ 1 ∧ DR.isRL = true
  | _ => False

def rProp : ClassExpr → Option (E c)
  | .objectSomeValuesFrom P _ => some (valOPE c P)
  | .objectAllValuesFrom P _ => some (valOPE c P)
  | .objectHasValue P _ => some (valOPE c P)
  | .objectMaxCardinality _ P => some (valOPE c P)
  | .objectMaxCardinalityQ _ P _ => some (valOPE c P)
  | .dataSomeValuesFrom [P] _ => some (valIRI c P)
  | .dataAllValuesFrom [P] _ => some (valIRI c P)
  | .dataHasValue P _ => some (valIRI c P)
  | .dataMaxCardinality _ P => some (valIRI c P)
  | .dataMaxCardinalityQ _ P _ => some (valIRI c P)
  | _ => none

def rSvf : ClassExpr → Option (E c)
  | .objectSomeValuesFrom _ CE => some (valCE c CE)
  | .dataSomeValuesFrom [_] DR => some (valDR c DR)
  | _ => none

def rAvf : ClassExpr → Option (E c)
  | .objectAllValuesFrom _ CE => some (valCE c CE)
  | .dataAllValuesFrom [_] DR => some (valDR c DR)
  | _ => none

noncomputable def rHv : ClassExpr → Option (E c)
  | .objectHasValue _ a => some (valInd c a)
  | .dataHasValue _ lt => some (litVal c lt)
  | _ => none

def rMaxc : ClassExpr → Option (E c)
  | .objectMaxCardinality n _ => some (litVal c (nnLit n))
  | .dataMaxCardinality n _ => some (litVal c (nnLit n))
  | _ => none

def rMaxqc : ClassExpr → Option (E c)
  | .objectMaxCardinalityQ n _ _ => some (litVal c (nnLit n))
  | .dataMaxCardinalityQ n _ _ => some (litVal c (nnLit n))
  | _ => none

def rOnClass : ClassExpr → Option (E c)
  | .objectMaxCardinalityQ _ _ CE => some (valCE c CE)
  | _ => none

def rOnDR : ClassExpr → Option (E c)
  | .dataMaxCardinalityQ _ _ DR => some (valDR c DR)
  | _ => none

/-- `( y_0 , y_n )` connected by the chain of property terms. -/
def chainRel : List (E c) → E c → E c → Prop
  | [], a, b => a = b
  | e :: l, a, b => ∃ m, pext c e a m ∧ chainRel l m b

/-! ## The predicate T -/

/-- Kinds of predicate. -/
inductive PK where
  | type | same | diff | sco | eqc | spo | eqp | dom | rng | inv | dw | pdw
  | first | rest | members | pca | key | int | uni | com | oneOf
  | onProp | svf | avf | hv | maxc | maxqc | onClass | onDR | src | aprop | tgt
  | free | user
  deriving DecidableEq

def pk : IRI → PK
  | .rdf "type" => .type
  | .owl "sameAs" => .same
  | .owl "differentFrom" => .diff
  | .rdfs "subClassOf" => .sco
  | .owl "equivalentClass" => .eqc
  | .rdfs "subPropertyOf" => .spo
  | .owl "equivalentProperty" => .eqp
  | .rdfs "domain" => .dom
  | .rdfs "range" => .rng
  | .owl "inverseOf" => .inv
  | .owl "disjointWith" => .dw
  | .owl "propertyDisjointWith" => .pdw
  | .rdf "first" => .first
  | .rdf "rest" => .rest
  | .owl "members" => .members
  | .owl "distinctMembers" => .members
  | .owl "propertyChainAxiom" => .pca
  | .owl "hasKey" => .key
  | .owl "intersectionOf" => .int
  | .owl "unionOf" => .uni
  | .owl "complementOf" => .com
  | .owl "oneOf" => .oneOf
  | .owl "onProperty" => .onProp
  | .owl "someValuesFrom" => .svf
  | .owl "allValuesFrom" => .avf
  | .owl "hasValue" => .hv
  | .owl "maxCardinality" => .maxc
  | .owl "maxQualifiedCardinality" => .maxqc
  | .owl "onClass" => .onClass
  | .owl "onDataRange" => .onDR
  | .owl "sourceIndividual" => .src
  | .owl "assertionProperty" => .aprop
  | .owl "targetIndividual" => .tgt
  | .owl "targetValue" => .tgt
  | .user _ => .user
  | _ => .free

/-- T. -/
noncomputable def Tm (s p o : E c) : Prop :=
  match p with
  | .ent i =>
    match pk i with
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
    | .user => pextI c i s o
  | .invP P => pext c (.invP P) s o
  | _ => False

/-- The constants: IRIs by `valIRI`, literals by `litVal`, blank nodes by `β`. -/
def cst (β : BNode → E c) : Node → E c
  | .iri i => valIRI c i
  | .lit lt => litVal c lt
  | .bnode b => β b

/-- The structure. -/
@[reducible] noncomputable def model (β : BNode → E c) : Structure where
  D := E c
  T := Tm c
  const := cst c β

end Sound
end Full
end OwlRlPr1
