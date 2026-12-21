import OwlRlPr1.Full.FO
import OwlRlPr1.Full.Datatype
import OwlRlPr1.Full.RL

/-!
# The OWL 2 RL/RDF rules, Tables 4-9

OWL 2 Profiles §4.3 (https://www.w3.org/TR/owl2-profiles/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules):
"The rules are given as universally quantified first-order implications over
a ternary predicate T." Each rule below is a `Rule` (body atoms, head atoms
or `false`), and its sentence is the universal closure `Rule.toFormula`.

The cell text of each rule is pinned, byte for byte, in
`Full/Pinned/Rules.lean`, whose fields state that a structure satisfies the
rule; this file gives the rules and the rule set.

Schemas. "The rows of several tables specify rules that need to be
instantiated for each combination of indices given in the right-most
column": a rule with a `LIST[...]` is a family indexed by the list length
`n ≥ 1` (Table 3 always contains `T(h, rdf:first, e1)`, so it is defined for
n ≥ 1), and by `1 ≤ i < j ≤ n` or `1 ≤ i ≤ n` where the table says so.

Datatypes. dt-type1 ranges over "each datatype dt supported in OWL 2 RL"
(`rlDatatypes`); dt-type2, dt-eq, dt-diff and dt-not-type range over every
literal with a data value in the datatype map D (all of `Literal`, so the
rule set is infinite), and over value spaces in D. `RuleName.InstOn D G`
restricts those four to literals that occur in a graph `G`.

`RuleName` has one constructor per rule; `RuleName.all` lists them in table
order and `RuleName.count` proves there are 78, with the labels of the tables.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

namespace Rules

/-! ## Terms -/

/-- `?s` -/
def v (s : String) : Term := .var (.v s)
/-- `?s_k` -/
def vi (s : String) (k : Nat) : Term := .var (.i s k)
/-- An IRI constant. -/
def c (i : IRI) : Term := .const (.iri i)
def owl (s : String) : Term := c (.owl s)
def rdfType : Term := c (.rdf "type")
def rdfFirst : Term := c (.rdf "first")
def rdfRest : Term := c (.rdf "rest")
def rdfNil : Term := c (.rdf "nil")
def sco : Term := c (.rdfs "subClassOf")
def spo : Term := c (.rdfs "subPropertyOf")
def dom : Term := c (.rdfs "domain")
def rng : Term := c (.rdfs "range")
def sameAs : Term := owl "sameAs"
def eqc : Term := owl "equivalentClass"
def eqp : Term := owl "equivalentProperty"
def onProperty : Term := owl "onProperty"
/-- `"n"^^xsd:nonNegativeInteger` as a constant. -/
def nn (n : Nat) : Term := .const (nnInt n)
def lit (lt : Literal) : Term := .const (.lit lt)

def tr (s p o : Term) : Atom := ⟨s, p, o⟩

/-- `?s_1, ..., ?s_n`. -/
def idx (s : String) (n : Nat) : List Term := (List.range n).map fun k => vi s (k + 1)

/-- The expansion of Table 3 from the cell `h`, whose fresh rest variables
are `z_k, z_(k+1), ...` of the `LIST` occurrence `tag`. -/
def listGo (tag : String) : Term → Nat → List Term → List Atom
  | _, _, [] => []
  | h, _, [e] => [tr h rdfFirst e, tr h rdfRest rdfNil]
  | h, k, e :: e' :: es =>
      tr h rdfFirst e :: tr h rdfRest (.var (.cell tag k)) ::
        listGo tag (.var (.cell tag k)) (k + 1) (e' :: es)

/-- `LIST[h, e1, ..., en]`, Table 3:

    T(h, rdf:first, e1)  T(h, rdf:rest, z2)
    T(z2, rdf:first, e2) T(z2, rdf:rest, z3)
    ...                  ...
    T(zn, rdf:first, en) T(zn, rdf:rest, rdf:nil)

"where z2, ..., zn are fresh variables that do not occur anywhere where the
abbreviation is used": they are `cell tag 2, ..., cell tag n`, a constructor
no rule variable uses. -/
def LIST (tag : String) (h : Term) (es : List Term) : List Atom := listGo tag h 2 es

/-- `T(?u, ?p_k, ?z_k)` for k = 1..n. -/
def keyAtoms (s : Term) (n : Nat) : List Atom :=
  (List.range n).map fun k => tr s (vi "p" (k + 1)) (vi "z" (k + 1))

/-! ## Table 4. The Semantics of Equality -/

def eqRef : Rule :=
  ⟨[tr (v "s") (v "p") (v "o")],
   .atoms [tr (v "s") sameAs (v "s"), tr (v "p") sameAs (v "p"), tr (v "o") sameAs (v "o")]⟩
def eqSym : Rule := ⟨[tr (v "x") sameAs (v "y")], .atoms [tr (v "y") sameAs (v "x")]⟩
def eqTrans : Rule :=
  ⟨[tr (v "x") sameAs (v "y"), tr (v "y") sameAs (v "z")], .atoms [tr (v "x") sameAs (v "z")]⟩
def eqRepS : Rule :=
  ⟨[tr (v "s") sameAs (v "s'"), tr (v "s") (v "p") (v "o")], .atoms [tr (v "s'") (v "p") (v "o")]⟩
def eqRepP : Rule :=
  ⟨[tr (v "p") sameAs (v "p'"), tr (v "s") (v "p") (v "o")], .atoms [tr (v "s") (v "p'") (v "o")]⟩
def eqRepO : Rule :=
  ⟨[tr (v "o") sameAs (v "o'"), tr (v "s") (v "p") (v "o")], .atoms [tr (v "s") (v "p") (v "o'")]⟩
def eqDiff1 : Rule := ⟨[tr (v "x") sameAs (v "y"), tr (v "x") (owl "differentFrom") (v "y")], .bot⟩
def eqDiff2 (n i j : Nat) : Rule :=
  ⟨[tr (v "x") rdfType (owl "AllDifferent"), tr (v "x") (owl "members") (v "y")] ++
     LIST "L" (v "y") (idx "z" n) ++ [tr (vi "z" i) sameAs (vi "z" j)], .bot⟩
def eqDiff3 (n i j : Nat) : Rule :=
  ⟨[tr (v "x") rdfType (owl "AllDifferent"), tr (v "x") (owl "distinctMembers") (v "y")] ++
     LIST "L" (v "y") (idx "z" n) ++ [tr (vi "z" i) sameAs (vi "z" j)], .bot⟩

/-! ## Table 5. The Semantics of Axioms about Properties -/

def prpAp (ap : IRI) : Rule := ⟨[], .atoms [tr (c ap) rdfType (owl "AnnotationProperty")]⟩
def prpDom : Rule :=
  ⟨[tr (v "p") dom (v "c"), tr (v "x") (v "p") (v "y")], .atoms [tr (v "x") rdfType (v "c")]⟩
def prpRng : Rule :=
  ⟨[tr (v "p") rng (v "c"), tr (v "x") (v "p") (v "y")], .atoms [tr (v "y") rdfType (v "c")]⟩
def prpFp : Rule :=
  ⟨[tr (v "p") rdfType (owl "FunctionalProperty"), tr (v "x") (v "p") (vi "y" 1),
    tr (v "x") (v "p") (vi "y" 2)], .atoms [tr (vi "y" 1) sameAs (vi "y" 2)]⟩
def prpIfp : Rule :=
  ⟨[tr (v "p") rdfType (owl "InverseFunctionalProperty"), tr (vi "x" 1) (v "p") (v "y"),
    tr (vi "x" 2) (v "p") (v "y")], .atoms [tr (vi "x" 1) sameAs (vi "x" 2)]⟩
def prpIrp : Rule :=
  ⟨[tr (v "p") rdfType (owl "IrreflexiveProperty"), tr (v "x") (v "p") (v "x")], .bot⟩
def prpSymp : Rule :=
  ⟨[tr (v "p") rdfType (owl "SymmetricProperty"), tr (v "x") (v "p") (v "y")],
   .atoms [tr (v "y") (v "p") (v "x")]⟩
def prpAsyp : Rule :=
  ⟨[tr (v "p") rdfType (owl "AsymmetricProperty"), tr (v "x") (v "p") (v "y"),
    tr (v "y") (v "p") (v "x")], .bot⟩
def prpTrp : Rule :=
  ⟨[tr (v "p") rdfType (owl "TransitiveProperty"), tr (v "x") (v "p") (v "y"),
    tr (v "y") (v "p") (v "z")], .atoms [tr (v "x") (v "p") (v "z")]⟩
def prpSpo1 : Rule :=
  ⟨[tr (vi "p" 1) spo (vi "p" 2), tr (v "x") (vi "p" 1) (v "y")],
   .atoms [tr (v "x") (vi "p" 2) (v "y")]⟩
def prpSpo2 (n : Nat) : Rule :=
  ⟨[tr (v "p") (owl "propertyChainAxiom") (v "x")] ++ LIST "L" (v "x") (idx "p" n) ++
     (List.range n).map (fun k => tr (vi "u" (k + 1)) (vi "p" (k + 1)) (vi "u" (k + 2))),
   .atoms [tr (vi "u" 1) (v "p") (vi "u" (n + 1))]⟩
def prpEqp1 : Rule :=
  ⟨[tr (vi "p" 1) eqp (vi "p" 2), tr (v "x") (vi "p" 1) (v "y")],
   .atoms [tr (v "x") (vi "p" 2) (v "y")]⟩
def prpEqp2 : Rule :=
  ⟨[tr (vi "p" 1) eqp (vi "p" 2), tr (v "x") (vi "p" 2) (v "y")],
   .atoms [tr (v "x") (vi "p" 1) (v "y")]⟩
def prpPdw : Rule :=
  ⟨[tr (vi "p" 1) (owl "propertyDisjointWith") (vi "p" 2), tr (v "x") (vi "p" 1) (v "y"),
    tr (v "x") (vi "p" 2) (v "y")], .bot⟩
def prpAdp (n i j : Nat) : Rule :=
  ⟨[tr (v "x") rdfType (owl "AllDisjointProperties"), tr (v "x") (owl "members") (v "y")] ++
     LIST "L" (v "y") (idx "p" n) ++
     [tr (v "u") (vi "p" i) (v "v"), tr (v "u") (vi "p" j) (v "v")], .bot⟩
def prpInv1 : Rule :=
  ⟨[tr (vi "p" 1) (owl "inverseOf") (vi "p" 2), tr (v "x") (vi "p" 1) (v "y")],
   .atoms [tr (v "y") (vi "p" 2) (v "x")]⟩
def prpInv2 : Rule :=
  ⟨[tr (vi "p" 1) (owl "inverseOf") (vi "p" 2), tr (v "x") (vi "p" 2) (v "y")],
   .atoms [tr (v "y") (vi "p" 1) (v "x")]⟩
def prpKey (n : Nat) : Rule :=
  ⟨[tr (v "c") (owl "hasKey") (v "u")] ++ LIST "L" (v "u") (idx "p" n) ++
     tr (v "x") rdfType (v "c") :: keyAtoms (v "x") n ++
     tr (v "y") rdfType (v "c") :: keyAtoms (v "y") n,
   .atoms [tr (v "x") sameAs (v "y")]⟩
def prpNpa1 : Rule :=
  ⟨[tr (v "x") (owl "sourceIndividual") (vi "i" 1), tr (v "x") (owl "assertionProperty") (v "p"),
    tr (v "x") (owl "targetIndividual") (vi "i" 2), tr (vi "i" 1) (v "p") (vi "i" 2)], .bot⟩
def prpNpa2 : Rule :=
  ⟨[tr (v "x") (owl "sourceIndividual") (v "i"), tr (v "x") (owl "assertionProperty") (v "p"),
    tr (v "x") (owl "targetValue") (v "lt"), tr (v "i") (v "p") (v "lt")], .bot⟩

/-! ## Table 6. The Semantics of Classes -/

def clsThing : Rule := ⟨[], .atoms [tr (c V.owlThing) rdfType (owl "Class")]⟩
def clsNothing1 : Rule := ⟨[], .atoms [tr (c V.owlNothing) rdfType (owl "Class")]⟩
def clsNothing2 : Rule := ⟨[tr (v "x") rdfType (c V.owlNothing)], .bot⟩
def clsInt1 (n : Nat) : Rule :=
  ⟨[tr (v "c") (owl "intersectionOf") (v "x")] ++ LIST "L" (v "x") (idx "c" n) ++
     (idx "c" n).map (fun ck => tr (v "y") rdfType ck),
   .atoms [tr (v "y") rdfType (v "c")]⟩
def clsInt2 (n : Nat) : Rule :=
  ⟨[tr (v "c") (owl "intersectionOf") (v "x")] ++ LIST "L" (v "x") (idx "c" n) ++
     [tr (v "y") rdfType (v "c")],
   .atoms ((idx "c" n).map fun ck => tr (v "y") rdfType ck)⟩
def clsUni (n i : Nat) : Rule :=
  ⟨[tr (v "c") (owl "unionOf") (v "x")] ++ LIST "L" (v "x") (idx "c" n) ++
     [tr (v "y") rdfType (vi "c" i)],
   .atoms [tr (v "y") rdfType (v "c")]⟩
def clsCom : Rule :=
  ⟨[tr (vi "c" 1) (owl "complementOf") (vi "c" 2), tr (v "x") rdfType (vi "c" 1),
    tr (v "x") rdfType (vi "c" 2)], .bot⟩
def clsSvf1 : Rule :=
  ⟨[tr (v "x") (owl "someValuesFrom") (v "y"), tr (v "x") onProperty (v "p"),
    tr (v "u") (v "p") (v "v"), tr (v "v") rdfType (v "y")], .atoms [tr (v "u") rdfType (v "x")]⟩
def clsSvf2 : Rule :=
  ⟨[tr (v "x") (owl "someValuesFrom") (c V.owlThing), tr (v "x") onProperty (v "p"),
    tr (v "u") (v "p") (v "v")], .atoms [tr (v "u") rdfType (v "x")]⟩
def clsAvf : Rule :=
  ⟨[tr (v "x") (owl "allValuesFrom") (v "y"), tr (v "x") onProperty (v "p"),
    tr (v "u") rdfType (v "x"), tr (v "u") (v "p") (v "v")], .atoms [tr (v "v") rdfType (v "y")]⟩
def clsHv1 : Rule :=
  ⟨[tr (v "x") (owl "hasValue") (v "y"), tr (v "x") onProperty (v "p"),
    tr (v "u") rdfType (v "x")], .atoms [tr (v "u") (v "p") (v "y")]⟩
def clsHv2 : Rule :=
  ⟨[tr (v "x") (owl "hasValue") (v "y"), tr (v "x") onProperty (v "p"),
    tr (v "u") (v "p") (v "y")], .atoms [tr (v "u") rdfType (v "x")]⟩
def clsMaxc1 : Rule :=
  ⟨[tr (v "x") (owl "maxCardinality") (nn 0), tr (v "x") onProperty (v "p"),
    tr (v "u") rdfType (v "x"), tr (v "u") (v "p") (v "y")], .bot⟩
def clsMaxc2 : Rule :=
  ⟨[tr (v "x") (owl "maxCardinality") (nn 1), tr (v "x") onProperty (v "p"),
    tr (v "u") rdfType (v "x"), tr (v "u") (v "p") (vi "y" 1), tr (v "u") (v "p") (vi "y" 2)],
   .atoms [tr (vi "y" 1) sameAs (vi "y" 2)]⟩
def clsMaxqc1 : Rule :=
  ⟨[tr (v "x") (owl "maxQualifiedCardinality") (nn 0), tr (v "x") onProperty (v "p"),
    tr (v "x") (owl "onClass") (v "c"), tr (v "u") rdfType (v "x"), tr (v "u") (v "p") (v "y"),
    tr (v "y") rdfType (v "c")], .bot⟩
def clsMaxqc2 : Rule :=
  ⟨[tr (v "x") (owl "maxQualifiedCardinality") (nn 0), tr (v "x") onProperty (v "p"),
    tr (v "x") (owl "onClass") (c V.owlThing), tr (v "u") rdfType (v "x"),
    tr (v "u") (v "p") (v "y")], .bot⟩
def clsMaxqc3 : Rule :=
  ⟨[tr (v "x") (owl "maxQualifiedCardinality") (nn 1), tr (v "x") onProperty (v "p"),
    tr (v "x") (owl "onClass") (v "c"), tr (v "u") rdfType (v "x"),
    tr (v "u") (v "p") (vi "y" 1), tr (vi "y" 1) rdfType (v "c"),
    tr (v "u") (v "p") (vi "y" 2), tr (vi "y" 2) rdfType (v "c")],
   .atoms [tr (vi "y" 1) sameAs (vi "y" 2)]⟩
def clsMaxqc4 : Rule :=
  ⟨[tr (v "x") (owl "maxQualifiedCardinality") (nn 1), tr (v "x") onProperty (v "p"),
    tr (v "x") (owl "onClass") (c V.owlThing), tr (v "u") rdfType (v "x"),
    tr (v "u") (v "p") (vi "y" 1), tr (v "u") (v "p") (vi "y" 2)],
   .atoms [tr (vi "y" 1) sameAs (vi "y" 2)]⟩
def clsOo (n : Nat) : Rule :=
  ⟨[tr (v "c") (owl "oneOf") (v "x")] ++ LIST "L" (v "x") (idx "y" n),
   .atoms ((idx "y" n).map fun yk => tr yk rdfType (v "c"))⟩

/-! ## Table 7. The Semantics of Class Axioms -/

def caxSco : Rule :=
  ⟨[tr (vi "c" 1) sco (vi "c" 2), tr (v "x") rdfType (vi "c" 1)],
   .atoms [tr (v "x") rdfType (vi "c" 2)]⟩
def caxEqc1 : Rule :=
  ⟨[tr (vi "c" 1) eqc (vi "c" 2), tr (v "x") rdfType (vi "c" 1)],
   .atoms [tr (v "x") rdfType (vi "c" 2)]⟩
def caxEqc2 : Rule :=
  ⟨[tr (vi "c" 1) eqc (vi "c" 2), tr (v "x") rdfType (vi "c" 2)],
   .atoms [tr (v "x") rdfType (vi "c" 1)]⟩
def caxDw : Rule :=
  ⟨[tr (vi "c" 1) (owl "disjointWith") (vi "c" 2), tr (v "x") rdfType (vi "c" 1),
    tr (v "x") rdfType (vi "c" 2)], .bot⟩
def caxAdc (n i j : Nat) : Rule :=
  ⟨[tr (v "x") rdfType (owl "AllDisjointClasses"), tr (v "x") (owl "members") (v "y")] ++
     LIST "L" (v "y") (idx "c" n) ++
     [tr (v "z") rdfType (vi "c" i), tr (v "z") rdfType (vi "c" j)], .bot⟩

/-! ## Table 8. The Semantics of Datatypes -/

def dtType1 (dt : IRI) : Rule := ⟨[], .atoms [tr (c dt) rdfType (c (.rdfs "Datatype"))]⟩
def dtType2 (lt : Literal) (dt : IRI) : Rule := ⟨[], .atoms [tr (lit lt) rdfType (c dt)]⟩
def dtEq (lt₁ lt₂ : Literal) : Rule := ⟨[], .atoms [tr (lit lt₁) sameAs (lit lt₂)]⟩
def dtDiff (lt₁ lt₂ : Literal) : Rule :=
  ⟨[], .atoms [tr (lit lt₁) (owl "differentFrom") (lit lt₂)]⟩
def dtNotType (lt : Literal) (dt : IRI) : Rule := ⟨[tr (lit lt) rdfType (c dt)], .bot⟩

/-! ## Table 9. The Semantics of Schema Vocabulary -/

def scmCls : Rule :=
  ⟨[tr (v "c") rdfType (owl "Class")],
   .atoms [tr (v "c") sco (v "c"), tr (v "c") eqc (v "c"), tr (v "c") sco (c V.owlThing),
           tr (c V.owlNothing) sco (v "c")]⟩
def scmSco : Rule :=
  ⟨[tr (vi "c" 1) sco (vi "c" 2), tr (vi "c" 2) sco (vi "c" 3)], .atoms [tr (vi "c" 1) sco (vi "c" 3)]⟩
def scmEqc1 : Rule :=
  ⟨[tr (vi "c" 1) eqc (vi "c" 2)], .atoms [tr (vi "c" 1) sco (vi "c" 2), tr (vi "c" 2) sco (vi "c" 1)]⟩
def scmEqc2 : Rule :=
  ⟨[tr (vi "c" 1) sco (vi "c" 2), tr (vi "c" 2) sco (vi "c" 1)], .atoms [tr (vi "c" 1) eqc (vi "c" 2)]⟩
def scmOp : Rule :=
  ⟨[tr (v "p") rdfType (owl "ObjectProperty")], .atoms [tr (v "p") spo (v "p"), tr (v "p") eqp (v "p")]⟩
def scmDp : Rule :=
  ⟨[tr (v "p") rdfType (owl "DatatypeProperty")], .atoms [tr (v "p") spo (v "p"), tr (v "p") eqp (v "p")]⟩
def scmSpo : Rule :=
  ⟨[tr (vi "p" 1) spo (vi "p" 2), tr (vi "p" 2) spo (vi "p" 3)], .atoms [tr (vi "p" 1) spo (vi "p" 3)]⟩
def scmEqp1 : Rule :=
  ⟨[tr (vi "p" 1) eqp (vi "p" 2)], .atoms [tr (vi "p" 1) spo (vi "p" 2), tr (vi "p" 2) spo (vi "p" 1)]⟩
def scmEqp2 : Rule :=
  ⟨[tr (vi "p" 1) spo (vi "p" 2), tr (vi "p" 2) spo (vi "p" 1)], .atoms [tr (vi "p" 1) eqp (vi "p" 2)]⟩
def scmDom1 : Rule :=
  ⟨[tr (v "p") dom (vi "c" 1), tr (vi "c" 1) sco (vi "c" 2)], .atoms [tr (v "p") dom (vi "c" 2)]⟩
def scmDom2 : Rule :=
  ⟨[tr (vi "p" 2) dom (v "c"), tr (vi "p" 1) spo (vi "p" 2)], .atoms [tr (vi "p" 1) dom (v "c")]⟩
def scmRng1 : Rule :=
  ⟨[tr (v "p") rng (vi "c" 1), tr (vi "c" 1) sco (vi "c" 2)], .atoms [tr (v "p") rng (vi "c" 2)]⟩
def scmRng2 : Rule :=
  ⟨[tr (vi "p" 2) rng (v "c"), tr (vi "p" 1) spo (vi "p" 2)], .atoms [tr (vi "p" 1) rng (v "c")]⟩
def scmHv : Rule :=
  ⟨[tr (vi "c" 1) (owl "hasValue") (v "i"), tr (vi "c" 1) onProperty (vi "p" 1),
    tr (vi "c" 2) (owl "hasValue") (v "i"), tr (vi "c" 2) onProperty (vi "p" 2),
    tr (vi "p" 1) spo (vi "p" 2)], .atoms [tr (vi "c" 1) sco (vi "c" 2)]⟩
def scmSvf1 : Rule :=
  ⟨[tr (vi "c" 1) (owl "someValuesFrom") (vi "y" 1), tr (vi "c" 1) onProperty (v "p"),
    tr (vi "c" 2) (owl "someValuesFrom") (vi "y" 2), tr (vi "c" 2) onProperty (v "p"),
    tr (vi "y" 1) sco (vi "y" 2)], .atoms [tr (vi "c" 1) sco (vi "c" 2)]⟩
def scmSvf2 : Rule :=
  ⟨[tr (vi "c" 1) (owl "someValuesFrom") (v "y"), tr (vi "c" 1) onProperty (vi "p" 1),
    tr (vi "c" 2) (owl "someValuesFrom") (v "y"), tr (vi "c" 2) onProperty (vi "p" 2),
    tr (vi "p" 1) spo (vi "p" 2)], .atoms [tr (vi "c" 1) sco (vi "c" 2)]⟩
def scmAvf1 : Rule :=
  ⟨[tr (vi "c" 1) (owl "allValuesFrom") (vi "y" 1), tr (vi "c" 1) onProperty (v "p"),
    tr (vi "c" 2) (owl "allValuesFrom") (vi "y" 2), tr (vi "c" 2) onProperty (v "p"),
    tr (vi "y" 1) sco (vi "y" 2)], .atoms [tr (vi "c" 1) sco (vi "c" 2)]⟩
def scmAvf2 : Rule :=
  ⟨[tr (vi "c" 1) (owl "allValuesFrom") (v "y"), tr (vi "c" 1) onProperty (vi "p" 1),
    tr (vi "c" 2) (owl "allValuesFrom") (v "y"), tr (vi "c" 2) onProperty (vi "p" 2),
    tr (vi "p" 1) spo (vi "p" 2)], .atoms [tr (vi "c" 2) sco (vi "c" 1)]⟩
def scmInt (n : Nat) : Rule :=
  ⟨[tr (v "c") (owl "intersectionOf") (v "x")] ++ LIST "L" (v "x") (idx "c" n),
   .atoms ((idx "c" n).map fun ck => tr (v "c") sco ck)⟩
def scmUni (n : Nat) : Rule :=
  ⟨[tr (v "c") (owl "unionOf") (v "x")] ++ LIST "L" (v "x") (idx "c" n),
   .atoms ((idx "c" n).map fun ck => tr ck sco (v "c"))⟩

end Rules

/-! ## The 78 named rules -/

/-- One constructor per row of Tables 4-9. -/
inductive RuleName where
  -- Table 4
  | eqRef | eqSym | eqTrans | eqRepS | eqRepP | eqRepO | eqDiff1 | eqDiff2 | eqDiff3
  -- Table 5
  | prpAp | prpDom | prpRng | prpFp | prpIfp | prpIrp | prpSymp | prpAsyp | prpTrp | prpSpo1
  | prpSpo2 | prpEqp1 | prpEqp2 | prpPdw | prpAdp | prpInv1 | prpInv2 | prpKey | prpNpa1 | prpNpa2
  -- Table 6
  | clsThing | clsNothing1 | clsNothing2 | clsInt1 | clsInt2 | clsUni | clsCom | clsSvf1 | clsSvf2
  | clsAvf | clsHv1 | clsHv2 | clsMaxc1 | clsMaxc2 | clsMaxqc1 | clsMaxqc2 | clsMaxqc3 | clsMaxqc4
  | clsOo
  -- Table 7
  | caxSco | caxEqc1 | caxEqc2 | caxDw | caxAdc
  -- Table 8
  | dtType1 | dtType2 | dtEq | dtDiff | dtNotType
  -- Table 9
  | scmCls | scmSco | scmEqc1 | scmEqc2 | scmOp | scmDp | scmSpo | scmEqp1 | scmEqp2 | scmDom1
  | scmDom2 | scmRng1 | scmRng2 | scmHv | scmSvf1 | scmSvf2 | scmAvf1 | scmAvf2 | scmInt | scmUni
  deriving DecidableEq, Repr

namespace RuleName

/-- The rules in table order. -/
def all : List RuleName :=
  [ eqRef, eqSym, eqTrans, eqRepS, eqRepP, eqRepO, eqDiff1, eqDiff2, eqDiff3,
    prpAp, prpDom, prpRng, prpFp, prpIfp, prpIrp, prpSymp, prpAsyp, prpTrp, prpSpo1,
    prpSpo2, prpEqp1, prpEqp2, prpPdw, prpAdp, prpInv1, prpInv2, prpKey, prpNpa1, prpNpa2,
    clsThing, clsNothing1, clsNothing2, clsInt1, clsInt2, clsUni, clsCom, clsSvf1, clsSvf2,
    clsAvf, clsHv1, clsHv2, clsMaxc1, clsMaxc2, clsMaxqc1, clsMaxqc2, clsMaxqc3, clsMaxqc4,
    clsOo,
    caxSco, caxEqc1, caxEqc2, caxDw, caxAdc,
    dtType1, dtType2, dtEq, dtDiff, dtNotType,
    scmCls, scmSco, scmEqc1, scmEqc2, scmOp, scmDp, scmSpo, scmEqp1, scmEqp2, scmDom1,
    scmDom2, scmRng1, scmRng2, scmHv, scmSvf1, scmSvf2, scmAvf1, scmAvf2, scmInt, scmUni ]

/-- The rule's name in the tables. -/
def label : RuleName → String
  | eqRef => "eq-ref" | eqSym => "eq-sym" | eqTrans => "eq-trans" | eqRepS => "eq-rep-s"
  | eqRepP => "eq-rep-p" | eqRepO => "eq-rep-o" | eqDiff1 => "eq-diff1" | eqDiff2 => "eq-diff2"
  | eqDiff3 => "eq-diff3"
  | prpAp => "prp-ap" | prpDom => "prp-dom" | prpRng => "prp-rng" | prpFp => "prp-fp"
  | prpIfp => "prp-ifp" | prpIrp => "prp-irp" | prpSymp => "prp-symp" | prpAsyp => "prp-asyp"
  | prpTrp => "prp-trp" | prpSpo1 => "prp-spo1" | prpSpo2 => "prp-spo2" | prpEqp1 => "prp-eqp1"
  | prpEqp2 => "prp-eqp2" | prpPdw => "prp-pdw" | prpAdp => "prp-adp" | prpInv1 => "prp-inv1"
  | prpInv2 => "prp-inv2" | prpKey => "prp-key" | prpNpa1 => "prp-npa1" | prpNpa2 => "prp-npa2"
  | clsThing => "cls-thing" | clsNothing1 => "cls-nothing1" | clsNothing2 => "cls-nothing2"
  | clsInt1 => "cls-int1" | clsInt2 => "cls-int2" | clsUni => "cls-uni" | clsCom => "cls-com"
  | clsSvf1 => "cls-svf1" | clsSvf2 => "cls-svf2" | clsAvf => "cls-avf" | clsHv1 => "cls-hv1"
  | clsHv2 => "cls-hv2" | clsMaxc1 => "cls-maxc1" | clsMaxc2 => "cls-maxc2"
  | clsMaxqc1 => "cls-maxqc1" | clsMaxqc2 => "cls-maxqc2" | clsMaxqc3 => "cls-maxqc3"
  | clsMaxqc4 => "cls-maxqc4" | clsOo => "cls-oo"
  | caxSco => "cax-sco" | caxEqc1 => "cax-eqc1" | caxEqc2 => "cax-eqc2" | caxDw => "cax-dw"
  | caxAdc => "cax-adc"
  | dtType1 => "dt-type1" | dtType2 => "dt-type2" | dtEq => "dt-eq" | dtDiff => "dt-diff"
  | dtNotType => "dt-not-type"
  | scmCls => "scm-cls" | scmSco => "scm-sco" | scmEqc1 => "scm-eqc1" | scmEqc2 => "scm-eqc2"
  | scmOp => "scm-op" | scmDp => "scm-dp" | scmSpo => "scm-spo" | scmEqp1 => "scm-eqp1"
  | scmEqp2 => "scm-eqp2" | scmDom1 => "scm-dom1" | scmDom2 => "scm-dom2" | scmRng1 => "scm-rng1"
  | scmRng2 => "scm-rng2" | scmHv => "scm-hv" | scmSvf1 => "scm-svf1" | scmSvf2 => "scm-svf2"
  | scmAvf1 => "scm-avf1" | scmAvf2 => "scm-avf2" | scmInt => "scm-int" | scmUni => "scm-uni"

/-- The table a rule is in. -/
def table : RuleName → Nat
  | eqRef | eqSym | eqTrans | eqRepS | eqRepP | eqRepO | eqDiff1 | eqDiff2 | eqDiff3 => 4
  | prpAp | prpDom | prpRng | prpFp | prpIfp | prpIrp | prpSymp | prpAsyp | prpTrp | prpSpo1
  | prpSpo2 | prpEqp1 | prpEqp2 | prpPdw | prpAdp | prpInv1 | prpInv2 | prpKey | prpNpa1
  | prpNpa2 => 5
  | clsThing | clsNothing1 | clsNothing2 | clsInt1 | clsInt2 | clsUni | clsCom | clsSvf1
  | clsSvf2 | clsAvf | clsHv1 | clsHv2 | clsMaxc1 | clsMaxc2 | clsMaxqc1 | clsMaxqc2
  | clsMaxqc3 | clsMaxqc4 | clsOo => 6
  | caxSco | caxEqc1 | caxEqc2 | caxDw | caxAdc => 7
  | dtType1 | dtType2 | dtEq | dtDiff | dtNotType => 8
  | _ => 9

/-- The rule check: exactly 78 named rules, all distinct, every constructor
listed, distinct labels, and the labels in table order are those of Tables
4-9 (9, 20, 19, 5, 5 and 20 rules). The labels are matched against the
pinned cells by `PinGate.lean`. -/
theorem count :
    all.length = 78 ∧ all.Nodup ∧ (∀ r : RuleName, r ∈ all) ∧ (all.map label).Nodup ∧
    (all.filter (·.table = 4)).length = 9 ∧ (all.filter (·.table = 5)).length = 20 ∧
    (all.filter (·.table = 6)).length = 19 ∧ (all.filter (·.table = 7)).length = 5 ∧
    (all.filter (·.table = 8)).length = 5 ∧ (all.filter (·.table = 9)).length = 20 := by
  refine ⟨by decide, by decide, fun r => by cases r <;> decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- The labels, as the tables print them. -/
theorem labels : all.map label =
    [ "eq-ref", "eq-sym", "eq-trans", "eq-rep-s", "eq-rep-p", "eq-rep-o", "eq-diff1",
      "eq-diff2", "eq-diff3",
      "prp-ap", "prp-dom", "prp-rng", "prp-fp", "prp-ifp", "prp-irp", "prp-symp", "prp-asyp",
      "prp-trp", "prp-spo1", "prp-spo2", "prp-eqp1", "prp-eqp2", "prp-pdw", "prp-adp",
      "prp-inv1", "prp-inv2", "prp-key", "prp-npa1", "prp-npa2",
      "cls-thing", "cls-nothing1", "cls-nothing2", "cls-int1", "cls-int2", "cls-uni", "cls-com",
      "cls-svf1", "cls-svf2", "cls-avf", "cls-hv1", "cls-hv2", "cls-maxc1", "cls-maxc2",
      "cls-maxqc1", "cls-maxqc2", "cls-maxqc3", "cls-maxqc4", "cls-oo",
      "cax-sco", "cax-eqc1", "cax-eqc2", "cax-dw", "cax-adc",
      "dt-type1", "dt-type2", "dt-eq", "dt-diff", "dt-not-type",
      "scm-cls", "scm-sco", "scm-eqc1", "scm-eqc2", "scm-op", "scm-dp", "scm-spo", "scm-eqp1",
      "scm-eqp2", "scm-dom1", "scm-dom2", "scm-rng1", "scm-rng2", "scm-hv", "scm-svf1",
      "scm-svf2", "scm-avf1", "scm-avf2", "scm-int", "scm-uni" ] := by decide

open Rules

/-- The instances of a named rule, for the datatype map D. A rule without a
schema has one instance; a `LIST` rule has one per list length `n ≥ 1` and,
where the table says so, per index `1 ≤ i ≤ n` or `1 ≤ i < j ≤ n`. -/
def Inst (D : DatatypeMap) : RuleName → Rule → Prop
  | eqRef, r => r = Rules.eqRef
  | eqSym, r => r = Rules.eqSym
  | eqTrans, r => r = Rules.eqTrans
  | eqRepS, r => r = Rules.eqRepS
  | eqRepP, r => r = Rules.eqRepP
  | eqRepO, r => r = Rules.eqRepO
  | eqDiff1, r => r = Rules.eqDiff1
  | eqDiff2, r => ∃ n i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ r = Rules.eqDiff2 n i j
  | eqDiff3, r => ∃ n i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ r = Rules.eqDiff3 n i j
  | prpAp, r => ∃ ap ∈ builtinAnnotationProperties, r = Rules.prpAp ap
  | prpDom, r => r = Rules.prpDom
  | prpRng, r => r = Rules.prpRng
  | prpFp, r => r = Rules.prpFp
  | prpIfp, r => r = Rules.prpIfp
  | prpIrp, r => r = Rules.prpIrp
  | prpSymp, r => r = Rules.prpSymp
  | prpAsyp, r => r = Rules.prpAsyp
  | prpTrp, r => r = Rules.prpTrp
  | prpSpo1, r => r = Rules.prpSpo1
  | prpSpo2, r => ∃ n, 1 ≤ n ∧ r = Rules.prpSpo2 n
  | prpEqp1, r => r = Rules.prpEqp1
  | prpEqp2, r => r = Rules.prpEqp2
  | prpPdw, r => r = Rules.prpPdw
  | prpAdp, r => ∃ n i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ r = Rules.prpAdp n i j
  | prpInv1, r => r = Rules.prpInv1
  | prpInv2, r => r = Rules.prpInv2
  | prpKey, r => ∃ n, 1 ≤ n ∧ r = Rules.prpKey n
  | prpNpa1, r => r = Rules.prpNpa1
  | prpNpa2, r => r = Rules.prpNpa2
  | clsThing, r => r = Rules.clsThing
  | clsNothing1, r => r = Rules.clsNothing1
  | clsNothing2, r => r = Rules.clsNothing2
  | clsInt1, r => ∃ n, 1 ≤ n ∧ r = Rules.clsInt1 n
  | clsInt2, r => ∃ n, 1 ≤ n ∧ r = Rules.clsInt2 n
  | clsUni, r => ∃ n i, 1 ≤ i ∧ i ≤ n ∧ r = Rules.clsUni n i
  | clsCom, r => r = Rules.clsCom
  | clsSvf1, r => r = Rules.clsSvf1
  | clsSvf2, r => r = Rules.clsSvf2
  | clsAvf, r => r = Rules.clsAvf
  | clsHv1, r => r = Rules.clsHv1
  | clsHv2, r => r = Rules.clsHv2
  | clsMaxc1, r => r = Rules.clsMaxc1
  | clsMaxc2, r => r = Rules.clsMaxc2
  | clsMaxqc1, r => r = Rules.clsMaxqc1
  | clsMaxqc2, r => r = Rules.clsMaxqc2
  | clsMaxqc3, r => r = Rules.clsMaxqc3
  | clsMaxqc4, r => r = Rules.clsMaxqc4
  | clsOo, r => ∃ n, 1 ≤ n ∧ r = Rules.clsOo n
  | caxSco, r => r = Rules.caxSco
  | caxEqc1, r => r = Rules.caxEqc1
  | caxEqc2, r => r = Rules.caxEqc2
  | caxDw, r => r = Rules.caxDw
  | caxAdc, r => ∃ n i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ r = Rules.caxAdc n i j
  | dtType1, r => ∃ dt ∈ rlDatatypes, r = Rules.dtType1 dt
  | dtType2, r => ∃ lt dt v, dt ∈ rlDatatypes ∧ D.value lt = some v ∧ D.InValueSpace dt v ∧
      r = Rules.dtType2 lt dt
  | dtEq, r => ∃ lt₁ lt₂ v, D.value lt₁ = some v ∧ D.value lt₂ = some v ∧ r = Rules.dtEq lt₁ lt₂
  | dtDiff, r => ∃ lt₁ lt₂ v₁ v₂, D.value lt₁ = some v₁ ∧ D.value lt₂ = some v₂ ∧ v₁ ≠ v₂ ∧
      r = Rules.dtDiff lt₁ lt₂
  | dtNotType, r => ∃ lt dt v, dt ∈ rlDatatypes ∧ D.value lt = some v ∧
      D.NotInValueSpace dt v ∧ r = Rules.dtNotType lt dt
  | scmCls, r => r = Rules.scmCls
  | scmSco, r => r = Rules.scmSco
  | scmEqc1, r => r = Rules.scmEqc1
  | scmEqc2, r => r = Rules.scmEqc2
  | scmOp, r => r = Rules.scmOp
  | scmDp, r => r = Rules.scmDp
  | scmSpo, r => r = Rules.scmSpo
  | scmEqp1, r => r = Rules.scmEqp1
  | scmEqp2, r => r = Rules.scmEqp2
  | scmDom1, r => r = Rules.scmDom1
  | scmDom2, r => r = Rules.scmDom2
  | scmRng1, r => r = Rules.scmRng1
  | scmRng2, r => r = Rules.scmRng2
  | scmHv, r => r = Rules.scmHv
  | scmSvf1, r => r = Rules.scmSvf1
  | scmSvf2, r => r = Rules.scmSvf2
  | scmAvf1, r => r = Rules.scmAvf1
  | scmAvf2, r => r = Rules.scmAvf2
  | scmInt, r => ∃ n, 1 ≤ n ∧ r = Rules.scmInt n
  | scmUni, r => ∃ n, 1 ≤ n ∧ r = Rules.scmUni n

/-- The literals that occur in a graph. -/
def _root_.OwlRlPr1.Full.Graph.lits (G : Graph) : List Literal :=
  G.flatMap fun t => [t.s, t.p, t.o].filterMap fun
    | .lit lt => some lt
    | _ => none

/-- The instances with dt-type2, dt-eq, dt-diff and dt-not-type restricted to
literals occurring in `G`; every other rule is unchanged. -/
def InstOn (D : DatatypeMap) (G : Graph) : RuleName → Rule → Prop
  | dtType2, r => ∃ lt dt v, lt ∈ G.lits ∧ dt ∈ rlDatatypes ∧ D.value lt = some v ∧
      D.InValueSpace dt v ∧ r = Rules.dtType2 lt dt
  | dtEq, r => ∃ lt₁ lt₂ v, lt₁ ∈ G.lits ∧ lt₂ ∈ G.lits ∧ D.value lt₁ = some v ∧
      D.value lt₂ = some v ∧ r = Rules.dtEq lt₁ lt₂
  | dtDiff, r => ∃ lt₁ lt₂ v₁ v₂, lt₁ ∈ G.lits ∧ lt₂ ∈ G.lits ∧ D.value lt₁ = some v₁ ∧
      D.value lt₂ = some v₂ ∧ v₁ ≠ v₂ ∧ r = Rules.dtDiff lt₁ lt₂
  | dtNotType, r => ∃ lt dt v, lt ∈ G.lits ∧ dt ∈ rlDatatypes ∧ D.value lt = some v ∧
      D.NotInValueSpace dt v ∧ r = Rules.dtNotType lt dt
  | nm, r => nm.Inst D r

theorem instOn_inst {D : DatatypeMap} {G : Graph} {nm : RuleName} {r : Rule}
    (h : nm.InstOn D G r) : nm.Inst D r := by
  cases nm <;> first
    | exact h
    | (obtain ⟨lt, dt, v, -, h⟩ := h; exact ⟨lt, dt, v, h⟩)
    | (obtain ⟨lt₁, lt₂, v, -, -, h⟩ := h; exact ⟨lt₁, lt₂, v, h⟩)
    | (obtain ⟨lt₁, lt₂, v₁, v₂, -, -, h⟩ := h; exact ⟨lt₁, lt₂, v₁, v₂, h⟩)

end RuleName

/-- R, the OWL 2 RL/RDF rules, for the datatype map D: the sentences of all
instances of all 78 rules. -/
def RLTheory (D : DatatypeMap) : Theory :=
  fun φ => ∃ (nm : RuleName) (r : Rule), nm.Inst D r ∧ φ = r.toFormula

/-- The rules with the four literal-ranging datatype rules restricted to the
literals of `G`. -/
def RLTheoryOn (D : DatatypeMap) (G : Graph) : Theory :=
  fun φ => ∃ (nm : RuleName) (r : Rule), nm.InstOn D G r ∧ φ = r.toFormula

theorem RLTheoryOn_sub (D : DatatypeMap) (G : Graph) : ∀ φ, RLTheoryOn D G φ → RLTheory D φ :=
  fun _ ⟨nm, r, h, he⟩ => ⟨nm, r, RuleName.instOn_inst h, he⟩

/-- A rule set contains a rule instance. -/
theorem RLTheory.mem {D : DatatypeMap} {nm : RuleName} {r : Rule} (h : nm.Inst D r) :
    RLTheory D r.toFormula := ⟨nm, r, h, rfl⟩

end Full
end OwlRlPr1
