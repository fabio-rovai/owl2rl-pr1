import Lean.Data.Json
import OwlRlPr1.Bridge.Guarded
import OwlRlPr1.Bridge.Saturate
import OOCert.Parse
import OOCert.Refute

/-!
# `pr1-cert`

`pr1-cert graph O1.json [O2.json]` prints RDF(O1), RDF(O2) (N-Triples, the
blank nodes of RDF(O1) labelled `_:n0`, `_:n1`, ... in order of first
occurrence) and the literals of both graphs, for the untrusted front end.

`pr1-cert check --o1 O1.json [--o2 O2.json] --cert DIR --bij BIJ.tsv
--table TAB.json [--complete] [--closure C.tsv] [--dump-closure C.tsv]`
prints one JSON verdict. `--closure` replaces the engine closure (asserted
and derived triples) by a supplied one for the no and consistency sides;
`--complete` saturates the closure (untrusted) before checking it;
`--dump-closure` writes the closure that was checked. The verdicts:

* `certified-entailed` (`OwlRlPr1.Bridge.entailed_tab`, or
  `entailed_guarded_tab` for an O1 with anonymous individuals),
* `certified-not-entailed` (`OwlRlPr1.Bridge.not_entailed_tab`),
* `certified-inconsistent` (`OwlRlPr1.Bridge.inconsistent_tab`, or
  `inconsistent_guarded_tab`),
* `certified-consistent` (`OwlRlPr1.Bridge.consistent_tab`),
* `refused`, with the failing check named.

Each verdict holds for every datatype map that agrees with the literal table.
The trusted step is the compiled execution of the checker functions the
theorems are about (`hypCheck`, `o1Check`, `hypCheckGuarded`,
`o1CheckGuarded`, `yesCheck`, `noCheck`,
`refuteCheck`, `consCheck`, and `OOCert.checkCert` and
`OOCert.checkRefutationFast` inside them): the Lean compiler and runtime
evaluate them, and no proof uses `native_decide`. Everything else in this
file (parsing, the diagnostics that name a refusal, the saturation that
completes an engine closure) is untrusted: it only produces inputs to those
functions or explains why one returned `false`.
-/

open Lean (Json)
open OwlRlPr1 OwlRlPr1.Full OwlRlPr1.Full.Rules OwlRlPr1.Bridge

abbrev Ex := Except String

/-! ## JSON to `Ontology` -/

def jStr (j : Json) (k : String) : Ex String := do (← j.getObjVal? k).getStr?
def isK (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

def jIRI (j : Json) : Ex IRI := return parseIRI (← jStr j "i")

def jLit (j : Json) : Ex Literal := do
  let a ← (← j.getObjVal? "l").getArr?
  match a.toList with
  | [l, d] => return ⟨← l.getStr?, parseIRI (← d.getStr?)⟩
  | _ => throw "bad literal"

def jInd (j : Json) : Ex Individual :=
  if isK j "i" then .named <$> jIRI j
  else if isK j "a" then .anon <$> jStr j "a"
  else throw s!"expected an individual, got {j.compress}"

def jFun (j : Json) : Ex (String × List Json) := do
  return (← jStr j "f", (← (← j.getObjVal? "x").getArr?).toList)

def jGroup (j : Json) : Ex (List Json) := do return (← (← j.getObjVal? "g").getArr?).toList

def jNat (j : Json) : Ex Nat := do (← j.getObjVal? "n").getNat?

def jOPE (j : Json) : Ex OPE :=
  if isK j "i" then .op <$> jIRI j else do
    match ← jFun j with
    | ("ObjectInverseOf", [p]) => .inv <$> jIRI p
    | (f, _) => throw s!"expected an object property expression, got {f}"

partial def jDR (j : Json) : Ex DataRange :=
  if isK j "i" then .datatype <$> jIRI j else do
    let (f, xs) ← jFun j
    match f, xs with
    | "DataIntersectionOf", _ => .intersectionOf <$> xs.mapM jDR
    | "DataUnionOf", _ => .unionOf <$> xs.mapM jDR
    | "DataComplementOf", [d] => .complementOf <$> jDR d
    | "DataOneOf", _ => .oneOf <$> xs.mapM jLit
    | "DatatypeRestriction", dt :: rest => do
      let rec facets : List Json → Ex (List (IRI × Literal))
        | [] => pure []
        | f :: v :: r => do return (← jIRI f, ← jLit v) :: (← facets r)
        | _ => throw "odd facet list"
      return .datatypeRestriction (← jIRI dt) (← facets rest)
    | _, _ => throw s!"unknown data range {f}"

partial def jCE (j : Json) : Ex ClassExpr :=
  if isK j "i" then .cls <$> jIRI j else do
    let (f, xs) ← jFun j
    let card (mk : Nat → OPE → ClassExpr) (mkQ : Nat → OPE → ClassExpr → ClassExpr) :
        Ex ClassExpr := match xs with
      | [n, p] => do return mk (← jNat n) (← jOPE p)
      | [n, p, c] => do return mkQ (← jNat n) (← jOPE p) (← jCE c)
      | _ => throw s!"bad {f}"
    let dcard (mk : Nat → IRI → ClassExpr) (mkQ : Nat → IRI → DataRange → ClassExpr) :
        Ex ClassExpr := match xs with
      | [n, p] => do return mk (← jNat n) (← jIRI p)
      | [n, p, d] => do return mkQ (← jNat n) (← jIRI p) (← jDR d)
      | _ => throw s!"bad {f}"
    match f, xs with
    | "ObjectIntersectionOf", _ => .objectIntersectionOf <$> xs.mapM jCE
    | "ObjectUnionOf", _ => .objectUnionOf <$> xs.mapM jCE
    | "ObjectComplementOf", [c] => .objectComplementOf <$> jCE c
    | "ObjectOneOf", _ => .objectOneOf <$> xs.mapM jInd
    | "ObjectSomeValuesFrom", [p, c] => do return .objectSomeValuesFrom (← jOPE p) (← jCE c)
    | "ObjectAllValuesFrom", [p, c] => do return .objectAllValuesFrom (← jOPE p) (← jCE c)
    | "ObjectHasValue", [p, a] => do return .objectHasValue (← jOPE p) (← jInd a)
    | "ObjectHasSelf", [p] => .objectHasSelf <$> jOPE p
    | "ObjectMinCardinality", _ => card .objectMinCardinality .objectMinCardinalityQ
    | "ObjectMaxCardinality", _ => card .objectMaxCardinality .objectMaxCardinalityQ
    | "ObjectExactCardinality", _ => card .objectExactCardinality .objectExactCardinalityQ
    | "DataSomeValuesFrom", _ :: _ => do
      return .dataSomeValuesFrom (← (xs.dropLast).mapM jIRI) (← jDR (xs.getLast!))
    | "DataAllValuesFrom", _ :: _ => do
      return .dataAllValuesFrom (← (xs.dropLast).mapM jIRI) (← jDR (xs.getLast!))
    | "DataHasValue", [p, l] => do return .dataHasValue (← jIRI p) (← jLit l)
    | "DataMinCardinality", _ => dcard .dataMinCardinality .dataMinCardinalityQ
    | "DataMaxCardinality", _ => dcard .dataMaxCardinality .dataMaxCardinalityQ
    | "DataExactCardinality", _ => dcard .dataExactCardinality .dataExactCardinalityQ
    | _, _ => throw s!"unknown class expression {f}"

def jAV (j : Json) : Ex AnnotationValue :=
  if isK j "i" then .iri <$> jIRI j
  else if isK j "l" then .lit <$> jLit j
  else if isK j "a" then .anon <$> jStr j "a"
  else throw "bad annotation value"

def jAS (j : Json) : Ex AnnotationSubject :=
  if isK j "i" then .iri <$> jIRI j
  else if isK j "a" then .anon <$> jStr j "a"
  else throw "bad annotation subject"

partial def jAnn (j : Json) : Ex Annotation := do
  let anns ← (← (← j.getObjVal? "anns").getArr?).toList.mapM jAnn
  return .mk anns (← jIRI (← j.getObjVal? "ap")) (← jAV (← j.getObjVal? "v"))

def jEntity (j : Json) : Ex Entity := do
  match ← jFun j with
  | ("Class", [i]) => .cls <$> jIRI i
  | ("Datatype", [i]) => .datatype <$> jIRI i
  | ("ObjectProperty", [i]) => .objectProperty <$> jIRI i
  | ("DataProperty", [i]) => .dataProperty <$> jIRI i
  | ("AnnotationProperty", [i]) => .annotationProperty <$> jIRI i
  | ("NamedIndividual", [i]) => .namedIndividual <$> jIRI i
  | (f, _) => throw s!"unknown entity {f}"

def jAxiom (j : Json) : Ex Axiom := do
  let (f, xs) ← jFun j
  match f, xs with
  | "Declaration", [e] => .declaration <$> jEntity e
  | "SubClassOf", [a, b] => do return .subClassOf (← jCE a) (← jCE b)
  | "EquivalentClasses", _ => .equivalentClasses <$> xs.mapM jCE
  | "DisjointClasses", _ => .disjointClasses <$> xs.mapM jCE
  | "DisjointUnion", c :: cs => do return .disjointUnion (← jIRI c) (← cs.mapM jCE)
  | "SubObjectPropertyOf", [a, b] =>
    if !isK a "i" && (jStr a "f").toOption == some "ObjectPropertyChain" then do
      let (_, ps) ← jFun a
      return .subObjectPropertyChainOf (← ps.mapM jOPE) (← jOPE b)
    else do return .subObjectPropertyOf (← jOPE a) (← jOPE b)
  | "EquivalentObjectProperties", _ => .equivalentObjectProperties <$> xs.mapM jOPE
  | "DisjointObjectProperties", _ => .disjointObjectProperties <$> xs.mapM jOPE
  | "InverseObjectProperties", [a, b] => do return .inverseObjectProperties (← jOPE a) (← jOPE b)
  | "ObjectPropertyDomain", [p, c] => do return .objectPropertyDomain (← jOPE p) (← jCE c)
  | "ObjectPropertyRange", [p, c] => do return .objectPropertyRange (← jOPE p) (← jCE c)
  | "FunctionalObjectProperty", [p] => .functionalObjectProperty <$> jOPE p
  | "InverseFunctionalObjectProperty", [p] => .inverseFunctionalObjectProperty <$> jOPE p
  | "ReflexiveObjectProperty", [p] => .reflexiveObjectProperty <$> jOPE p
  | "IrreflexiveObjectProperty", [p] => .irreflexiveObjectProperty <$> jOPE p
  | "SymmetricObjectProperty", [p] => .symmetricObjectProperty <$> jOPE p
  | "AsymmetricObjectProperty", [p] => .asymmetricObjectProperty <$> jOPE p
  | "TransitiveObjectProperty", [p] => .transitiveObjectProperty <$> jOPE p
  | "SubDataPropertyOf", [a, b] => do return .subDataPropertyOf (← jIRI a) (← jIRI b)
  | "EquivalentDataProperties", _ => .equivalentDataProperties <$> xs.mapM jIRI
  | "DisjointDataProperties", _ => .disjointDataProperties <$> xs.mapM jIRI
  | "DataPropertyDomain", [p, c] => do return .dataPropertyDomain (← jIRI p) (← jCE c)
  | "DataPropertyRange", [p, d] => do return .dataPropertyRange (← jIRI p) (← jDR d)
  | "FunctionalDataProperty", [p] => .functionalDataProperty <$> jIRI p
  | "DatatypeDefinition", [d, r] => do return .datatypeDefinition (← jIRI d) (← jDR r)
  | "HasKey", [c, ops, dps] => do
    return .hasKey (← jCE c) (← (← jGroup ops).mapM jOPE) (← (← jGroup dps).mapM jIRI)
  | "SameIndividual", _ => .sameIndividual <$> xs.mapM jInd
  | "DifferentIndividuals", _ => .differentIndividuals <$> xs.mapM jInd
  | "ClassAssertion", [c, a] => do return .classAssertion (← jCE c) (← jInd a)
  | "ObjectPropertyAssertion", [p, a, b] => do
    return .objectPropertyAssertion (← jOPE p) (← jInd a) (← jInd b)
  | "NegativeObjectPropertyAssertion", [p, a, b] => do
    return .negativeObjectPropertyAssertion (← jOPE p) (← jInd a) (← jInd b)
  | "DataPropertyAssertion", [p, a, l] => do
    return .dataPropertyAssertion (← jIRI p) (← jInd a) (← jLit l)
  | "NegativeDataPropertyAssertion", [p, a, l] => do
    return .negativeDataPropertyAssertion (← jIRI p) (← jInd a) (← jLit l)
  | "AnnotationAssertion", [p, s, v] => do
    return .annotationAssertion (← jIRI p) (← jAS s) (← jAV v)
  | "SubAnnotationPropertyOf", [a, b] => do return .subAnnotationPropertyOf (← jIRI a) (← jIRI b)
  | "AnnotationPropertyDomain", [p, u] => do return .annotationPropertyDomain (← jIRI p) (← jIRI u)
  | "AnnotationPropertyRange", [p, u] => do return .annotationPropertyRange (← jIRI p) (← jIRI u)
  | _, _ => throw s!"unknown axiom {f} with {xs.length} arguments"

def jOntology (j : Json) : Ex Ontology := do
  let header ← match ← j.getObjVal? "header" with
    | .null => pure none
    | h => do
      let a ← h.getArr?
      match a.toList with
      | [i, .null] => pure (some (parseIRI (← i.getStr?), none))
      | [i, v] => pure (some (parseIRI (← i.getStr?), some (parseIRI (← v.getStr?))))
      | _ => throw "bad header"
  let imports ← (← (← j.getObjVal? "imports").getArr?).toList.mapM fun i => parseIRI <$> i.getStr?
  let anns ← (← (← j.getObjVal? "anns").getArr?).toList.mapM jAnn
  let axioms ← (← (← j.getObjVal? "axioms").getArr?).toList.mapM fun a => do
    let anns ← (← (← a.getObjVal? "anns").getArr?).toList.mapM jAnn
    return ({ anns, ax := ← jAxiom (← a.getObjVal? "ax") } : AnnAxiom)
  return { header, imports, annotations := anns, axioms }

/-! ## The literal table -/

def jTable (j : Json) : Ex LitTable := do
  let lits ← (← (← j.getObjVal? "lits").getArr?).toList.mapM fun e => do
    match (← e.getArr?).toList with
    | [l, d, .null] => return ((⟨← l.getStr?, parseIRI (← d.getStr?)⟩ : Literal), none)
    | [l, d, k] => return ((⟨← l.getStr?, parseIRI (← d.getStr?)⟩ : Literal), some (← k.getNat?))
    | _ => throw "bad lits entry"
  let ndt ← (← (← j.getObjVal? "ndt").getArr?).toList.mapM fun e => do
    match (← e.getArr?).toList with
    | [d, b] => return (parseIRI (← d.getStr?), ← b.getBool?)
    | _ => throw "bad ndt entry"
  let vs ← (← (← j.getObjVal? "vs").getArr?).toList.mapM fun e => do
    match (← e.getArr?).toList with
    | [l, d, t] => return ((⟨← l.getStr?, parseIRI (← d.getStr?)⟩ : Literal), parseIRI (← t.getStr?))
    | _ => throw "bad vs entry"
  return ⟨lits, ndt, vs⟩

/-! ## Printing -/

def ntEscape (s : String) : String :=
  s.foldl (fun acc c => match c with
    | '"' => acc ++ "\\\"" | '\\' => acc ++ "\\\\" | '\n' => acc ++ "\\n" | '\r' => acc ++ "\\r"
    | c => acc.push c) ""

def blankLabel (blanks : Array BNode) (b : BNode) : String :=
  match blanks.findIdx? (· == b) with
  | some k => s!"_:n{k}"
  | none => s!"_:x{repr b}"

def showNode (blanks : Array BNode) : Node → String
  | .iri i => s!"<{Bridge.IRI.full i}>"
  | .bnode b => blankLabel blanks b
  | .lit ⟨lex, dt⟩ =>
    if dt == .rdf "PlainLiteral" then
      let cs := lex.toList
      match cs.reverse.findIdx? (· == '@') with
      | some k =>
        let i := cs.length - 1 - k
        let body := String.ofList (cs.take i)
        let tag := String.ofList (cs.drop (i + 1))
        if tag.isEmpty then s!"\"{ntEscape body}\"" else s!"\"{ntEscape body}\"@{tag}"
      | none => s!"\"{ntEscape lex}\"^^<{Bridge.IRI.full dt}>"
    else s!"\"{ntEscape lex}\"^^<{Bridge.IRI.full dt}>"

def showTriple (blanks : Array BNode) (t : Full.Triple) : String :=
  s!"{showNode blanks t.s} {showNode blanks t.p} {showNode blanks t.o} ."

def nodeBlanks : Node → List BNode
  | .bnode b => [b]
  | _ => []

/-- The blank nodes of a graph, in order of first occurrence. -/
def graphBlanks (G : Graph) : Array BNode := Id.run do
  let mut seen : Std.HashSet BNode := {}
  let mut out : Array BNode := #[]
  for t in G do
    for b in nodeBlanks t.s ++ nodeBlanks t.p ++ nodeBlanks t.o do
      unless seen.contains b do
        seen := seen.insert b
        out := out.push b
  return out

def litJson (lt : Literal) : Json := Json.arr #[Json.str lt.lex, Json.str (Bridge.IRI.full lt.dt)]

/-! ## Diagnostics (untrusted): why a check returned `false` -/

def firstFailingRule (I : Idx) : Option (String × String) := Id.run do
  match walkBound I.all with
  | none => return some ("walkBound", "the rdf:rest triples of the closure contain a cycle")
  | some F =>
    for p in instRules F do
      if !ruleOK I p.2 then
        match p.2.head with
        | .bot => return some (RuleName.label p.1, "a rule with a false head fires")
        | .atoms l =>
          for θ in matchBody I p.2.body [] do
            for a in l do
              let t := gndA θ a
              if !I.mem t then
                return some (RuleName.label p.1, s!"missing {showTriple #[] t}")
          return some (RuleName.label p.1, "rangeOK fails")
    return none

/-- Every rule with an instance that fails in the index, by label. -/
def failingRules (I : Idx) : List String :=
  match walkBound I.all with
  | none => ["walkBound"]
  | some F => ((instRules F).filter (fun p => !ruleOK I p.2)).map (RuleName.label ·.1) |>.eraseDups

/-! ## The check -/

structure Args where
  o1 : Option String := none
  o2 : Option String := none
  cert : Option String := none
  bij : Option String := none
  table : Option String := none
  complete : Bool := false
  closure : Option String := none
  dump : Option String := none
  test : String := ""

partial def parseArgs : List String → Args → Args
  | "--o1" :: v :: r, a => parseArgs r { a with o1 := some v }
  | "--o2" :: v :: r, a => parseArgs r { a with o2 := some v }
  | "--cert" :: v :: r, a => parseArgs r { a with cert := some v }
  | "--bij" :: v :: r, a => parseArgs r { a with bij := some v }
  | "--table" :: v :: r, a => parseArgs r { a with table := some v }
  | "--test" :: v :: r, a => parseArgs r { a with test := v }
  | "--complete" :: r, a => parseArgs r { a with complete := true }
  | "--closure" :: v :: r, a => parseArgs r { a with closure := some v }
  | "--dump-closure" :: v :: r, a => parseArgs r { a with dump := some v }
  | _ :: r, a => parseArgs r a
  | [], a => a

/-- A refusal: the check that failed, a detail, extra fields. -/
structure Refusal where
  check : String
  detail : String
  extra : List (String × Json) := []

abbrev CM := ExceptT Refusal IO

def fail {α : Type} (check detail : String) (extra : List (String × Json) := []) : CM α :=
  throw { check, detail, extra }

def orFail {α : Type} (check : String) : Ex α → CM α
  | .ok a => pure a
  | .error e => fail check e

def readText (p : String) : CM String := do
  match ← (IO.FS.readFile p).toBaseIO with
  | .ok s => pure s
  | .error e => fail "arguments" s!"cannot read {p}: {e}"

def readJ (check p : String) : CM Json := do orFail check (Json.parse (← readText p))

def datatypeMapNote : String :=
  "every datatype map that agrees with the supplied literal table (value classes of the listed literals, NDT membership of the listed datatypes, value-space membership of the listed literals); OverMap, FreshDatatypes and SeparatesCards are decided from the table"

def tableNote : String :=
  "untrusted: written by scripts/bridge/littable.py from the XSD lexical rules for the literals of RDF(O1) and RDF(O2); trusting a verdict for the OWL 2 datatype map means trusting that classification of the listed literals, or replacing it by a formalisation of the XSD value spaces"

def trustedNote : String :=
  "compiled execution of the proved checker functions by the Lean compiler and runtime: the theorems are about these functions, and no proof uses native_decide"

/-- The hypothesis checks one by one, for naming a refusal. `hypCheck` and
`o1Check` are the conjunctions the theorems use; these parts only name the
conjunct that failed. -/
def o1Parts (tab : LitTable) (O1 : Ontology) : List (String × Bool) :=
  [("O1.InRL: WellFormed", decide O1.WellFormed), ("O1.InRL: RLGrammar", decide O1.RLGrammar),
   ("O1.InRL: Typing", decide O1.Typing), ("O1.InRL: GlobalRestrictions", decide O1.GlobalRestrictions),
   ("O1.InRL", decide O1.InRL), ("O1.OverMap (decided from the table)", tab.mapOK O1),
   ("O1.NoPunning", decide O1.NoPunning),
   ("O1.NoAnnotationPropertyAxioms", decide O1.NoAnnotationPropertyAxioms),
   ("O1.NoImports", decide O1.NoImports),
   ("O1.AnonFree (repair (a), first variant)", decide O1.AnonFree),
   ("O1.NoQualifiedDataMax (repair (b))", decide O1.NoQualifiedDataMax),
   ("O1.FreshDatatypes (decided from the table, repair (e))", tab.freshOK O1),
   ("O1.ReservedOK (Gap A)", decide O1.ReservedOK),
   ("D.SeparatesCards (decided from the table, Gap B)", tab.separates)]

def o2Parts (tab : LitTable) (O2 : Ontology) : List (String × Bool) :=
  [("O2.InRL: WellFormed", decide O2.WellFormed), ("O2.InRL: RLGrammar", decide O2.RLGrammar),
   ("O2.InRL: Typing", decide O2.Typing), ("O2.InRL: GlobalRestrictions", decide O2.GlobalRestrictions),
   ("O2.InRL", decide O2.InRL), ("O2.OverMap (decided from the table)", tab.mapOK O2),
   ("O2.NoPunning", decide O2.NoPunning), ("O2.NoImports", decide O2.NoImports),
   ("O2.RepairedO2 (repairs (c) and (d))", decide O2.RepairedO2)]

/-- The guarded variant of repair (a) replaces `O1.AnonFree` by
`O1.DeclaresIndividuals`. -/
def guardedParts (parts : List (String × Bool)) (O1 : Ontology) : List (String × Bool) :=
  parts.map fun p => if p.1.startsWith "O1.AnonFree" then
    ("O1.DeclaresIndividuals (repair (a), guarded variant)", decide O1.DeclaresIndividuals) else p

def firstFalse (parts : List (String × Bool)) (whole : String) (detail : String := "decided false") :
    CM Unit :=
  match parts.find? (fun p => !p.2) with
  | some (n, _) => fail s!"hypothesis {n}" detail
  | none => fail whole detail

def firstFalseName (parts : List (String × Bool)) : String :=
  match parts.find? (fun p => !p.2) with
  | some (n, _) => n
  | none => "none"

def lenJ (n : Nat) : Json := Lean.toJson n

def check (a : Args) : CM (List (String × Json)) := do
  let t0 ← IO.monoMsNow
  let some o1p := a.o1 | fail "arguments" "--o1 is required"
  let some cdir := a.cert | fail "arguments" "--cert is required"
  let some tp := a.table | fail "arguments" "--table is required"
  let some bp := a.bij | fail "arguments" "--bij is required"
  let O1 ← orFail "front end: O1" (jOntology (← readJ "front end: O1" o1p))
  let O2 ← match a.o2 with
    | none => pure none
    | some p => some <$> orFail "front end: O2" (jOntology (← readJ "front end: O2" p))
  let tab ← orFail "literal table" (jTable (← readJ "literal table" tp))
  let A ← orFail "certificate: asserted.tsv" (OOCert.Parse.parseTriples (← readText s!"{cdir}/asserted.tsv"))
  let steps ← orFail "certificate: derivations.tsv"
    (OOCert.Parse.parseSteps (← readText s!"{cdir}/derivations.tsv"))
  let refutation ← if ← (System.FilePath.pathExists s!"{cdir}/refutation.tsv" : IO Bool) then
      some <$> orFail "certificate: refutation.tsv"
        (OOCert.RefuteParse.parseRefutation (← readText s!"{cdir}/refutation.tsv"))
    else pure none
  let G1 := RDF O1
  let G2 := (O2.map RDF).getD []
  let blanks := graphBlanks G1
  -- the bijection, one line `OO-label TAB _:nK` per blank node of RDF(O1)
  let mut bij : Std.HashMap String Node := {}
  let mut targets : Std.HashSet Nat := {}
  for l in ((← readText bp).splitOn "\n").filter (!·.isEmpty) do
    match l.splitOn "\t" with
    | [ol, ours] =>
      let some k := (String.ofList (ours.toList.drop 3)).toNat?
        | fail "structural: bijection" s!"bad label {ours}"
      if h : k < blanks.size then
        if bij.contains ol then fail "structural: bijection" s!"{ol} is mapped twice"
        if targets.contains k then
          fail "structural: bijection" s!"{ours} is the image of two labels: not injective"
        bij := bij.insert ol (.bnode blanks[k])
        targets := targets.insert k
      else fail "structural: bijection" s!"{ours} is not a blank node of RDF(O1)"
    | _ => fail "structural: bijection" s!"bad line {l}"
  let bijF := bij
  let τ := decode (fun s => bijF.get? s)
  let t1 ← IO.monoMsNow
  -- the structural cross-check: decoded asserted graph = RDF(O1), as sets
  let g1set := Std.HashSet.ofList G1
  let aset := Std.HashSet.ofList (A.map (decT τ))
  let extra := A.filter fun t => !g1set.contains (decT τ t)
  let missing := G1.filter fun t => !aset.contains t
  if !extra.isEmpty || !missing.isEmpty then
    let ex := ((extra.filter fun t => isGround (decT τ t)) ++ extra.filter fun t => !isGround (decT τ t)).take 3
      |>.map fun t => Json.str s!"{t.s} {t.p} {t.o}"
    let mi := ((missing.filter isGround) ++ missing.filter fun t => !isGround t).take 3
      |>.map fun t => Json.str (showTriple blanks t)
    let gx := (extra.filter fun t => isGround (decT τ t)).length
    let gm := (missing.filter isGround).length
    fail "structural: asserted graph = RDF(O1)"
      s!"{extra.length} asserted triples are not in RDF(O1) ({gx} without blank nodes), {missing.length} triples of RDF(O1) are not asserted ({gm} without blank nodes)"
      [("not_in_rdf_o1", Json.arr ex.toArray), ("not_asserted", Json.arr mi.toArray)]
  if targets.size != blanks.size then
    fail "structural: bijection" s!"{blanks.size - targets.size} blank nodes of RDF(O1) have no preimage"
  -- the hypotheses
  -- pr1Corrected (O1.AnonFree) or the soundness half of pr1CorrectedGuarded
  -- (O1.DeclaresIndividuals): OOCert has no prp-key arm, so its certificates
  -- are instances of both rule sets. The no and consistency sides need the
  -- first.
  let partsC := o1Parts tab O1 ++ ((O2.map (o2Parts tab)).getD [])
  let partsG := guardedParts partsC O1
  let corr := match O2 with | some O2 => hypCheck tab O1 O2 | none => o1Check tab O1
  let guard := match O2 with | some O2 => hypCheckGuarded tab O1 O2 | none => o1CheckGuarded tab O1
  unless corr || guard do
    firstFalse partsC (if O2.isSome then "hypCheck" else "o1Check")
      s!"decided false; the guarded variant fails too, at {firstFalseName partsG}"
  let route : List (String × Json) := if corr then [("hypotheses", Json.str "PR1CorrectedHyp")]
    else [("hypotheses", Json.str "PR1CorrectedGuardedHyp (O1 has anonymous individuals and declares its named individuals; OOCert has no prp-key arm)")]
  let t2 ← IO.monoMsNow
  let common : List (String × Json) :=
    [("datatype_map", Json.str datatypeMapNote), ("literal_table", Json.str tableNote),
     ("trusted_step", Json.str trustedNote), ("asserted", lenJ A.length),
     ("derivations", lenJ steps.length), ("rdf_o1", lenJ G1.length), ("rdf_o2", lenJ G2.length)]
  let timing : IO Json := do
    let t3 ← IO.monoMsNow
    return Json.mkObj [("parse_ms", lenJ (t1 - t0)), ("structural_and_hypotheses_ms", lenJ (t2 - t1)),
      ("verdict_ms", lenJ (t3 - t2))]
  -- inconsistency
  if let some r := refutation then
    let c1 := o1Check tab O1
    unless c1 || o1CheckGuarded tab O1 do firstFalse (o1Parts tab O1) "o1Check"
    if !r.steps.all armOK then fail "armOK" "a refutation prefix step is cls-int1 over rdf:nil (Finding 10)"
    if !OOCert.checkRefutationFast A r then
      fail "OOCert.checkRefutationFast" "OOCert's refutation checker rejects the refutation"
    if refuteCheck τ G1 A r then
      return common ++ [("verdict", Json.str "certified-inconsistent"),
        ("theorem", Json.str (if c1 then "OwlRlPr1.Bridge.inconsistent_tab"
          else "OwlRlPr1.Bridge.inconsistent_guarded_tab"))] ++
        (if c1 then [("hypotheses", Json.str "O1Hyp")] else [("hypotheses", Json.str "O1GuardedHyp")]) ++ [
        ("refute_rule", Json.str r.final.rule.name), ("timings", ← timing)]
    fail "refuteCheck" "refuteCheck rejects the refutation"
  if !steps.all armOK then fail "armOK" "a step is cls-int1 over rdf:nil (Finding 10)"
  if !OOCert.checkCert A steps then fail "OOCert.checkCert" "OOCert's checker rejects the certificate"
  -- the engine closure: asserted and derived, decoded
  -- the closure: the engine's (asserted and derived, decoded), or one supplied
  let C0 ← match a.closure with
    | none => pure (dedupT (A.map (decT τ) ++ steps.map fun st => decT τ st.conclusion))
    | some p => do
      let ts ← orFail "closure file" (OOCert.Parse.parseTriples (← readText p))
      pure (dedupT (ts.map (decT τ)))
  let inv : Std.HashMap Node String := bijF.fold (fun m k v => m.insert v k) {}
  let termOf (n : Node) : String := match n with
    | .bnode _ => inv.getD n (showNode blanks n)
    | n => showNode blanks n
  let dump (C : Graph) : CM Unit := match a.dump with
    | none => pure ()
    | some p => do
      let body := String.intercalate "\n" (C.map fun t => s!"{termOf t.s}\t{termOf t.p}\t{termOf t.o}")
      match ← (IO.FS.writeFile p (body ++ "\n")).toBaseIO with
      | .ok _ => pure ()
      | .error e => fail "arguments" s!"cannot write {p}: {e}"
  let diagnose (C : Graph) (L : List Literal) : String :=
    let I := Idx.build C
    match firstFailingRule I with
    | some (rn, d) => s!"not closed under {rn}: {d}"
    | none => if !dtCheck tab I.mem L then "fails the datatype rules dt-type2, dt-eq, dt-diff or dt-not-type"
      else "closed"
  let closureJ (completed : Bool) (C : Graph) : List (String × Json) :=
    [("closure", Json.str ((if a.closure.isSome then "supplied closure" else "engine closure") ++
        (if completed then " completed by untrusted saturation" else ""))),
     ("closure_size", lenJ C.length), ("added_by_saturation", lenJ (C.length - C0.length))] ++
    (if completed then [("engine_incomplete", Json.str (diagnose C0 (if O2.isSome then Graph.lits (G1 ++ G2) else Graph.lits G1))),
      ("engine_failing_rules", Json.arr ((failingRules (Idx.build C0)).map Json.str).toArray)] else [])
  match O2 with
  | some O2 =>
    let θ : BNode → Node := fun b => match b with
      | .header => (O1.headerRDF.head?.map (·.s)).getD (.bnode .header)
      | b => .bnode b
    if yesCheck τ θ G1 G2 A steps then
      return common ++ [("verdict", Json.str "certified-entailed"),
        ("theorem", Json.str (if corr then "OwlRlPr1.Bridge.entailed_tab"
          else "OwlRlPr1.Bridge.entailed_guarded_tab"))] ++ route ++ [("timings", ← timing)]
    unless corr do
      firstFalse partsC "hypCheck"
        "decided false; the certificate does not derive RDF(O2), and the no side needs PR1CorrectedHyp: its closure check is against RLTheoryOn, whose completeness half (Complete.pr1Repaired2_complete_on) has no guarded variant"
    let L := Graph.lits (G1 ++ G2)
    let C ← if noCheck tab G1 G2 C0 || !a.complete then pure C0 else
      match saturate tab L 200 C0 with
      | some C => pure C
      | none => fail "saturation" s!"engine closure {diagnose C0 L}; saturation found an rdf:rest cycle or ran out of rounds"
    dump C
    if noCheck tab G1 G2 C then
      return common ++ [("verdict", Json.str "certified-not-entailed"),
        ("theorem", Json.str "OwlRlPr1.Bridge.not_entailed_tab"),
        ("hypotheses", Json.str "PR1CorrectedHyp")] ++ closureJ (C.length != C0.length) C ++
        [("timings", ← timing)]
    let I := Idx.build C
    let fired := firedBot I ((walkBound C).getD 1)
    let why := if !fired.isEmpty then s!"a false-headed rule fires: {fired.map RuleName.label}"
      else if !G2.any (fun t => isGround t && !I.mem t) then
        "the closure contains every ground triple of RDF(O2), but the certificate does not derive RDF(O2)"
      else s!"the closure is {diagnose C L}"
    let g1 := Std.HashSet.ofList G1
    let der := Std.HashSet.ofList (steps.map fun st => decT τ st.conclusion)
    let notDerived := (G2.map (substT θ)).filter fun t => !g1.contains t && !der.contains t
    let cname := if a.closure.isSome then "supplied closure" else "engine closure"
    fail (if a.complete then s!"noCheck ({cname}, completed)" else s!"noCheck ({cname})") why
      [("engine_closure", Json.str (diagnose C0 L)),
       ("engine_failing_rules", Json.arr ((failingRules (Idx.build C0)).map Json.str).toArray),
       ("not_derived", Json.arr ((notDerived.take 5).map (Json.str ∘ showTriple blanks)).toArray)]
  | none =>
    unless corr do
      firstFalse partsC "o1Check"
        "decided false; the consistency side needs O1Hyp: its closure check is against RLTheoryOn, whose completeness half has no guarded variant"
    let L := Graph.lits G1
    let C ← if consCheck tab G1 C0 || !a.complete then pure C0 else
      match saturate tab L 200 C0 with
      | some C => pure C
      | none => fail "saturation" s!"engine closure {diagnose C0 L}; saturation found an rdf:rest cycle or ran out of rounds"
    dump C
    if consCheck tab G1 C then
      return common ++ [("verdict", Json.str "certified-consistent"),
        ("theorem", Json.str "OwlRlPr1.Bridge.consistent_tab"),
        ("hypotheses", Json.str "O1Hyp")] ++ closureJ (C.length != C0.length) C ++
        [("timings", ← timing)]
    let fired := firedBot (Idx.build C) ((walkBound C).getD 1)
    let why := if !fired.isEmpty then s!"a false-headed rule fires: {fired.map RuleName.label}"
      else s!"the closure is {diagnose C L}"
    let cname := if a.closure.isSome then "supplied closure" else "engine closure"
    fail (if a.complete then s!"consCheck ({cname}, completed)" else s!"consCheck ({cname})") why
      [("engine_closure", Json.str (diagnose C0 L)),
       ("engine_failing_rules", Json.arr ((failingRules (Idx.build C0)).map Json.str).toArray)]

def runCheck (a : Args) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let r ← (check a).run
  let t1 ← IO.monoMsNow
  let fields := match r with
    | .ok fs => fs
    | .error rf => [("verdict", Json.str "refused"), ("failed_check", Json.str rf.check),
        ("detail", Json.str rf.detail)] ++ rf.extra
  IO.println (Json.mkObj ([("test", Json.str a.test)] ++ fields ++ [("total_ms", lenJ (t1 - t0))])).compress
  return 0

def readJson (p : String) : IO (Ex Json) := do
  match ← (IO.FS.readFile p).toBaseIO with
  | .ok s => return Json.parse s
  | .error e => return .error s!"cannot read {p}: {e}"

def runGraph (args : List String) : IO UInt32 := do
  match args with
  | o1p :: rest =>
    let O1 ← match (← readJson o1p) >>= jOntology with
      | .ok o => pure o
      | .error e => IO.eprintln e; return 2
    let O2 ← match rest with
      | [o2p] => match (← readJson o2p) >>= jOntology with
        | .ok o => pure (some o)
        | .error e => IO.eprintln e; return 2
      | _ => pure none
    let G1 := RDF O1
    let G2 := (O2.map RDF).getD []
    let b1 := graphBlanks G1
    let lits := Graph.lits (G1 ++ G2) ++ [nnLit 0, nnLit 1]
    IO.println (Json.mkObj [
      ("rdf1", Json.arr ((G1.map (showTriple b1)).map Json.str).toArray),
      ("rdf2", Json.arr ((G2.map (showTriple (graphBlanks G2))).map Json.str).toArray),
      ("lits", Json.arr (lits.map litJson).toArray),
      ("datatypes", Json.arr ((rlDatatypes ++ (O1.datatypes ++ ((O2.map (·.datatypes)).getD []))).map
        (fun d => Json.str (Bridge.IRI.full d))).toArray),
      ("defined", Json.arr ((O1.definedDatatypes.map (fun d => Json.str (Bridge.IRI.full d)))).toArray)]).compress
    return 0
  | _ => IO.eprintln "usage: pr1-cert graph O1.json [O2.json]"; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | "graph" :: rest => runGraph rest
  | "check" :: rest => runCheck (parseArgs rest {})
  | _ =>
    IO.eprintln "usage: pr1-cert graph O1.json [O2.json] | pr1-cert check --o1 O1.json [--o2 O2.json] --cert DIR --bij BIJ.tsv --table TAB.json [--complete] [--test NAME]"
    return 2
