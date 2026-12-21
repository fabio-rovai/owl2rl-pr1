import OwlRlPr1.Full.Complete.Apply
import OOCert.Rules
import OOCert.Refute

/-!
# The arms of OOCert, one pinned rule each

OOCert (Open Ontologies v2.2.0, `lean/OOCert/Rules.lean` and `Refute.lean`)
checks a derivation step by pattern on N-Triples strings. Here each arm of
`OOCert.checkStep` and of `OOCert.checkRefuteStep` is read in a structure `M`
of `Full/FO.lean` through a map `ι` from terms to elements of `M` that sends
the vocabulary terms to the constants of their IRIs (`Voc`). Each `arm_*`
lemma derives the conclusion of one arm from its premises with exactly one
pinned rule of Tables 4 to 9 (`Pinned/Rules.lean`), named in the lemma's
docstring. The arm table:

| OOCert arm | pinned rule | table field |
|---|---|---|
| rdfs2 | prp-dom | t5_r3 |
| rdfs3 | prp-rng | t5_r4 |
| rdfs5 | scm-spo | t9_r8 |
| rdfs7 | prp-spo1 | t5_r11 |
| rdfs9 | cax-sco | t7_r2 |
| rdfs11 | scm-sco | t9_r3 |
| prp-trp | prp-trp | t5_r10 |
| prp-symp | prp-symp | t5_r8 |
| prp-inv1, prp-inv2 | prp-inv1, prp-inv2 | t5_r17, t5_r18 |
| eq-sym, eq-trans | eq-sym, eq-trans | t4_r3, t4_r4 |
| eq-rep-s, eq-rep-p, eq-rep-o | eq-rep-s, eq-rep-p, eq-rep-o | t4_r5, t4_r6, t4_r7 |
| scm-eqc1, scm-eqp1 | scm-eqc1, scm-eqp1 (either head atom) | t9_r4, t9_r9 |
| cls-svf1, cls-avf, cls-hv1, cls-hv2 | same names | t6_r9, t6_r11, t6_r12, t6_r13 |
| cls-int1 (list of length n ≥ 1) | cls-int1 | t6_r5 |
| cls-int1 (`rdf:nil`) | none: refused (`armOK`, Finding 10) | |
| cls-int2, cls-uni, cls-oo | same names | t6_r6, t6_r7, t6_r20 |
| scm-svf1, scm-svf2, scm-avf1, scm-avf2 | same names | t9_r16 to t9_r19 |
| scm-dom1, scm-dom2, scm-rng1, scm-rng2 | same names | t9_r11 to t9_r14 |
| refute cax-dw, cls-com, cls-nothing2 | same names | t7_r5, t6_r8, t6_r4 |
| refute prp-irp, prp-asyp, prp-pdw | same names | t5_r7, t5_r9, t5_r15 |
| refute eq-diff1, prp-npa1, prp-npa2 | same names | t4_r8, t5_r20, t5_r21 |
| refute cls-maxc1, cls-maxqc1, cls-maxqc2 | same names | t6_r14, t6_r16, t6_r17 |

`step_sound` and `refute_sound` combine the arms; `cert_sound` and
`refutation_sound` lift them to OOCert's own checkers `checkCert` and
`checkRefutationFast`, the functions its CLI runs.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge

open Full Complete Rules

variable {M : Structure}

/-! ## Rule applications the completeness proof did not need -/

section T4
variable (h : Pinned.Rules.T4 M)
include h

theorem eqRepP_ap {p p' s o : M.D} (h1 : M.T p (cI M (.owl "sameAs")) p') (h2 : M.T s p o) :
    M.T s p' o :=
  h.t4_r6 (fun | .v "p" => p | .v "p'" => p' | .v "s" => s | .v "o" => o | _ => s)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

end T4

section T9
variable (h : Pinned.Rules.T9 M)
include h

theorem scmSco_ap {c₁ c₂ c₃ : M.D} (h1 : M.T c₁ (cI M (.rdfs "subClassOf")) c₂)
    (h2 : M.T c₂ (cI M (.rdfs "subClassOf")) c₃) : M.T c₁ (cI M (.rdfs "subClassOf")) c₃ :=
  h.t9_r3 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .i "c" 3 => c₃ | _ => c₁)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem scmEqc1_ap {c₁ c₂ : M.D} (h1 : M.T c₁ (cI M (.owl "equivalentClass")) c₂) :
    M.T c₁ (cI M (.rdfs "subClassOf")) c₂ ∧ M.T c₂ (cI M (.rdfs "subClassOf")) c₁ := by
  have hh := h.t9_r4 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | _ => c₁)
    (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩)
  exact ⟨hh (tr (vi "c" 1) sco (vi "c" 2)) (by simp),
    hh (tr (vi "c" 2) sco (vi "c" 1)) (by simp)⟩

theorem scmSpo_ap {p₁ p₂ p₃ : M.D} (h1 : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂)
    (h2 : M.T p₂ (cI M (.rdfs "subPropertyOf")) p₃) : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₃ :=
  h.t9_r8 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .i "p" 3 => p₃ | _ => p₁)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem scmEqp1_ap {p₁ p₂ : M.D} (h1 : M.T p₁ (cI M (.owl "equivalentProperty")) p₂) :
    M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂ ∧ M.T p₂ (cI M (.rdfs "subPropertyOf")) p₁ := by
  have hh := h.t9_r9 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | _ => p₁)
    (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩)
  exact ⟨hh (tr (vi "p" 1) spo (vi "p" 2)) (by simp),
    hh (tr (vi "p" 2) spo (vi "p" 1)) (by simp)⟩

theorem scmDom1_ap {p c₁ c₂ : M.D} (h1 : M.T p (cI M (.rdfs "domain")) c₁)
    (h2 : M.T c₁ (cI M (.rdfs "subClassOf")) c₂) : M.T p (cI M (.rdfs "domain")) c₂ :=
  h.t9_r11 (fun | .v "p" => p | .i "c" 1 => c₁ | .i "c" 2 => c₂ | _ => p)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem scmDom2_ap {p₁ p₂ c : M.D} (h1 : M.T p₂ (cI M (.rdfs "domain")) c)
    (h2 : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂) : M.T p₁ (cI M (.rdfs "domain")) c :=
  h.t9_r12 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "c" => c | _ => c)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem scmRng1_ap {p c₁ c₂ : M.D} (h1 : M.T p (cI M (.rdfs "range")) c₁)
    (h2 : M.T c₁ (cI M (.rdfs "subClassOf")) c₂) : M.T p (cI M (.rdfs "range")) c₂ :=
  h.t9_r13 (fun | .v "p" => p | .i "c" 1 => c₁ | .i "c" 2 => c₂ | _ => p)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem scmRng2_ap {p₁ p₂ c : M.D} (h1 : M.T p₂ (cI M (.rdfs "range")) c)
    (h2 : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂) : M.T p₁ (cI M (.rdfs "range")) c :=
  h.t9_r14 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "c" => c | _ => c)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem scmSvf1_ap {c₁ c₂ y₁ y₂ p : M.D} (h1 : M.T c₁ (cI M (.owl "someValuesFrom")) y₁)
    (h2 : M.T c₁ (cI M (.owl "onProperty")) p) (h3 : M.T c₂ (cI M (.owl "someValuesFrom")) y₂)
    (h4 : M.T c₂ (cI M (.owl "onProperty")) p) (h5 : M.T y₁ (cI M (.rdfs "subClassOf")) y₂) :
    M.T c₁ (cI M (.rdfs "subClassOf")) c₂ :=
  h.t9_r16 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .i "y" 1 => y₁ | .i "y" 2 => y₂
                | .v "p" => p | _ => p)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, fun _ h => nomatch h⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem scmSvf2_ap {c₁ c₂ y p₁ p₂ : M.D} (h1 : M.T c₁ (cI M (.owl "someValuesFrom")) y)
    (h2 : M.T c₁ (cI M (.owl "onProperty")) p₁) (h3 : M.T c₂ (cI M (.owl "someValuesFrom")) y)
    (h4 : M.T c₂ (cI M (.owl "onProperty")) p₂) (h5 : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂) :
    M.T c₁ (cI M (.rdfs "subClassOf")) c₂ :=
  h.t9_r17 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "y" => y | .i "p" 1 => p₁
                | .i "p" 2 => p₂ | _ => y)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, fun _ h => nomatch h⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem scmAvf1_ap {c₁ c₂ y₁ y₂ p : M.D} (h1 : M.T c₁ (cI M (.owl "allValuesFrom")) y₁)
    (h2 : M.T c₁ (cI M (.owl "onProperty")) p) (h3 : M.T c₂ (cI M (.owl "allValuesFrom")) y₂)
    (h4 : M.T c₂ (cI M (.owl "onProperty")) p) (h5 : M.T y₁ (cI M (.rdfs "subClassOf")) y₂) :
    M.T c₁ (cI M (.rdfs "subClassOf")) c₂ :=
  h.t9_r18 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .i "y" 1 => y₁ | .i "y" 2 => y₂
                | .v "p" => p | _ => p)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, fun _ h => nomatch h⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem scmAvf2_ap {c₁ c₂ y p₁ p₂ : M.D} (h1 : M.T c₁ (cI M (.owl "allValuesFrom")) y)
    (h2 : M.T c₁ (cI M (.owl "onProperty")) p₁) (h3 : M.T c₂ (cI M (.owl "allValuesFrom")) y)
    (h4 : M.T c₂ (cI M (.owl "onProperty")) p₂) (h5 : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂) :
    M.T c₂ (cI M (.rdfs "subClassOf")) c₁ :=
  h.t9_r19 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "y" => y | .i "p" 1 => p₁
                | .i "p" 2 => p₂ | _ => y)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, fun _ h => nomatch h⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

end T9

/-! ## Reading OOCert terms in a structure -/

/-- `ι` sends each vocabulary term OOCert's checkers compare against to the
constant of its IRI (and the cardinality zero to the constant of
`"0"^^xsd:nonNegativeInteger`). -/
structure Voc (M : Structure) (ι : OOCert.Term → M.D) : Prop where
  type : ι OOCert.V.type = cI M (.rdf "type")
  first : ι OOCert.V.first = cI M (.rdf "first")
  rest : ι OOCert.V.rest = cI M (.rdf "rest")
  nil : ι OOCert.V.nil = cI M (.rdf "nil")
  subClassOf : ι OOCert.V.subClassOf = cI M (.rdfs "subClassOf")
  subPropertyOf : ι OOCert.V.subPropertyOf = cI M (.rdfs "subPropertyOf")
  domain : ι OOCert.V.domain = cI M (.rdfs "domain")
  range : ι OOCert.V.range = cI M (.rdfs "range")
  transitiveProperty : ι OOCert.V.transitiveProperty = cI M (.owl "TransitiveProperty")
  symmetricProperty : ι OOCert.V.symmetricProperty = cI M (.owl "SymmetricProperty")
  inverseOf : ι OOCert.V.inverseOf = cI M (.owl "inverseOf")
  sameAs : ι OOCert.V.sameAs = cI M (.owl "sameAs")
  equivalentClass : ι OOCert.V.equivalentClass = cI M (.owl "equivalentClass")
  equivalentProperty : ι OOCert.V.equivalentProperty = cI M (.owl "equivalentProperty")
  onProperty : ι OOCert.V.onProperty = cI M (.owl "onProperty")
  someValuesFrom : ι OOCert.V.someValuesFrom = cI M (.owl "someValuesFrom")
  allValuesFrom : ι OOCert.V.allValuesFrom = cI M (.owl "allValuesFrom")
  hasValue : ι OOCert.V.hasValue = cI M (.owl "hasValue")
  intersectionOf : ι OOCert.V.intersectionOf = cI M (.owl "intersectionOf")
  unionOf : ι OOCert.V.unionOf = cI M (.owl "unionOf")
  oneOf : ι OOCert.V.oneOf = cI M (.owl "oneOf")
  disjointWith : ι OOCert.RV.disjointWith = cI M (.owl "disjointWith")
  complementOf : ι OOCert.RV.complementOf = cI M (.owl "complementOf")
  nothing : ι OOCert.RV.nothing = cI M V.owlNothing
  irreflexiveProperty : ι OOCert.RV.irreflexiveProperty = cI M (.owl "IrreflexiveProperty")
  asymmetricProperty : ι OOCert.RV.asymmetricProperty = cI M (.owl "AsymmetricProperty")
  propertyDisjointWith : ι OOCert.RV.propertyDisjointWith = cI M (.owl "propertyDisjointWith")
  differentFrom : ι OOCert.RV.differentFrom = cI M (.owl "differentFrom")
  sourceIndividual : ι OOCert.RV.sourceIndividual = cI M (.owl "sourceIndividual")
  assertionProperty : ι OOCert.RV.assertionProperty = cI M (.owl "assertionProperty")
  targetIndividual : ι OOCert.RV.targetIndividual = cI M (.owl "targetIndividual")
  targetValue : ι OOCert.RV.targetValue = cI M (.owl "targetValue")
  maxCardinality : ι OOCert.RV.maxCardinality = cI M (.owl "maxCardinality")
  maxQualifiedCardinality : ι OOCert.RV.maxQualifiedCardinality =
    cI M (.owl "maxQualifiedCardinality")
  onClass : ι OOCert.RV.onClass = cI M (.owl "onClass")
  thing : ι OOCert.RV.thing = cI M V.owlThing
  zero : ι OOCert.RV.zero = M.const (nnInt 0)

/-- An OOCert triple holds in `M` under `ι`. -/
def HoldsT (M : Structure) (ι : OOCert.Term → M.D) (t : OOCert.Triple) : Prop :=
  M.T (ι t.s) (ι t.p) (ι t.o)

variable {ι : OOCert.Term → M.D}

/-! ## One lemma per arm of `checkStep` -/

section Arms
variable (hv : Voc M ι)
include hv

/-- rdfs2 is prp-dom (t5_r3). -/
theorem arm_rdfs2 (h : Pinned.Rules.T5 M) {s p o c : OOCert.Term}
    (h1 : HoldsT M ι ⟨s, p, o⟩) (h2 : HoldsT M ι ⟨p, OOCert.V.domain, c⟩) :
    HoldsT M ι ⟨s, OOCert.V.type, c⟩ := by
  simp only [HoldsT, hv.type, hv.domain] at *; exact prpDom_ap (T5K.of_T5 h) h2 h1

/-- rdfs3 is prp-rng (t5_r4). -/
theorem arm_rdfs3 (h : Pinned.Rules.T5 M) {s p o c : OOCert.Term}
    (h1 : HoldsT M ι ⟨s, p, o⟩) (h2 : HoldsT M ι ⟨p, OOCert.V.range, c⟩) :
    HoldsT M ι ⟨o, OOCert.V.type, c⟩ := by
  simp only [HoldsT, hv.type, hv.range] at *; exact prpRng_ap (T5K.of_T5 h) h2 h1

/-- rdfs5 is scm-spo (t9_r8). -/
theorem arm_rdfs5 (h : Pinned.Rules.T9 M) {a b c : OOCert.Term}
    (h1 : HoldsT M ι ⟨a, OOCert.V.subPropertyOf, b⟩)
    (h2 : HoldsT M ι ⟨b, OOCert.V.subPropertyOf, c⟩) :
    HoldsT M ι ⟨a, OOCert.V.subPropertyOf, c⟩ := by
  simp only [HoldsT, hv.subPropertyOf] at *; exact scmSpo_ap h h1 h2

/-- rdfs7 is prp-spo1 (t5_r11). -/
theorem arm_rdfs7 (h : Pinned.Rules.T5 M) {s p o q : OOCert.Term}
    (h1 : HoldsT M ι ⟨s, p, o⟩) (h2 : HoldsT M ι ⟨p, OOCert.V.subPropertyOf, q⟩) :
    HoldsT M ι ⟨s, q, o⟩ := by
  simp only [HoldsT, hv.subPropertyOf] at *; exact prpSpo1_ap (T5K.of_T5 h) h2 h1

/-- rdfs9 is cax-sco (t7_r2). -/
theorem arm_rdfs9 (h : Pinned.Rules.T7 M) {x a b : OOCert.Term}
    (h1 : HoldsT M ι ⟨x, OOCert.V.type, a⟩) (h2 : HoldsT M ι ⟨a, OOCert.V.subClassOf, b⟩) :
    HoldsT M ι ⟨x, OOCert.V.type, b⟩ := by
  simp only [HoldsT, hv.type, hv.subClassOf] at *; exact caxSco_ap h h2 h1

/-- rdfs11 is scm-sco (t9_r3). -/
theorem arm_rdfs11 (h : Pinned.Rules.T9 M) {a b c : OOCert.Term}
    (h1 : HoldsT M ι ⟨a, OOCert.V.subClassOf, b⟩) (h2 : HoldsT M ι ⟨b, OOCert.V.subClassOf, c⟩) :
    HoldsT M ι ⟨a, OOCert.V.subClassOf, c⟩ := by
  simp only [HoldsT, hv.subClassOf] at *; exact scmSco_ap h h1 h2

/-- prp-trp is prp-trp (t5_r10). -/
theorem arm_prpTrp (h : Pinned.Rules.T5 M) {p x y z : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.type, OOCert.V.transitiveProperty⟩)
    (h2 : HoldsT M ι ⟨x, p, y⟩) (h3 : HoldsT M ι ⟨y, p, z⟩) : HoldsT M ι ⟨x, p, z⟩ := by
  simp only [HoldsT, hv.type, hv.transitiveProperty] at *; exact prpTrp_ap (T5K.of_T5 h) h1 h2 h3

/-- prp-symp is prp-symp (t5_r8). -/
theorem arm_prpSymp (h : Pinned.Rules.T5 M) {p x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.type, OOCert.V.symmetricProperty⟩)
    (h2 : HoldsT M ι ⟨x, p, y⟩) : HoldsT M ι ⟨y, p, x⟩ := by
  simp only [HoldsT, hv.type, hv.symmetricProperty] at *; exact prpSymp_ap (T5K.of_T5 h) h1 h2

/-- prp-inv1 is prp-inv1 (t5_r17). -/
theorem arm_prpInv1 (h : Pinned.Rules.T5 M) {p q x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.inverseOf, q⟩) (h2 : HoldsT M ι ⟨x, p, y⟩) :
    HoldsT M ι ⟨y, q, x⟩ := by
  simp only [HoldsT, hv.inverseOf] at *; exact prpInv1_ap (T5K.of_T5 h) h1 h2

/-- prp-inv2 is prp-inv2 (t5_r18). -/
theorem arm_prpInv2 (h : Pinned.Rules.T5 M) {p q x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.inverseOf, q⟩) (h2 : HoldsT M ι ⟨x, q, y⟩) :
    HoldsT M ι ⟨y, p, x⟩ := by
  simp only [HoldsT, hv.inverseOf] at *; exact prpInv2_ap (T5K.of_T5 h) h1 h2

/-- eq-sym is eq-sym (t4_r3). -/
theorem arm_eqSym (h : Pinned.Rules.T4 M) {a b : OOCert.Term}
    (h1 : HoldsT M ι ⟨a, OOCert.V.sameAs, b⟩) : HoldsT M ι ⟨b, OOCert.V.sameAs, a⟩ := by
  simp only [HoldsT, hv.sameAs] at *; exact eqSym_ap h h1

/-- eq-trans is eq-trans (t4_r4). -/
theorem arm_eqTrans (h : Pinned.Rules.T4 M) {x y z : OOCert.Term}
    (h1 : HoldsT M ι ⟨x, OOCert.V.sameAs, y⟩) (h2 : HoldsT M ι ⟨y, OOCert.V.sameAs, z⟩) :
    HoldsT M ι ⟨x, OOCert.V.sameAs, z⟩ := by
  simp only [HoldsT, hv.sameAs] at *; exact eqTrans_ap h h1 h2

/-- eq-rep-s is eq-rep-s (t4_r5). -/
theorem arm_eqRepS (h : Pinned.Rules.T4 M) {s s2 p o : OOCert.Term}
    (h1 : HoldsT M ι ⟨s, OOCert.V.sameAs, s2⟩) (h2 : HoldsT M ι ⟨s, p, o⟩) :
    HoldsT M ι ⟨s2, p, o⟩ := by
  simp only [HoldsT, hv.sameAs] at *; exact eqRepS_ap h h1 h2

/-- eq-rep-p is eq-rep-p (t4_r6). -/
theorem arm_eqRepP (h : Pinned.Rules.T4 M) {p p2 s o : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.sameAs, p2⟩) (h2 : HoldsT M ι ⟨s, p, o⟩) :
    HoldsT M ι ⟨s, p2, o⟩ := by
  simp only [HoldsT, hv.sameAs] at *; exact eqRepP_ap h h1 h2

/-- eq-rep-o is eq-rep-o (t4_r7). -/
theorem arm_eqRepO (h : Pinned.Rules.T4 M) {o o2 s p : OOCert.Term}
    (h1 : HoldsT M ι ⟨o, OOCert.V.sameAs, o2⟩) (h2 : HoldsT M ι ⟨s, p, o⟩) :
    HoldsT M ι ⟨s, p, o2⟩ := by
  simp only [HoldsT, hv.sameAs] at *; exact eqRepO_ap h h1 h2

/-- scm-eqc1 is scm-eqc1 (t9_r4), either head atom. -/
theorem arm_scmEqc1 (h : Pinned.Rules.T9 M) {a b : OOCert.Term}
    (h1 : HoldsT M ι ⟨a, OOCert.V.equivalentClass, b⟩) :
    HoldsT M ι ⟨a, OOCert.V.subClassOf, b⟩ ∧ HoldsT M ι ⟨b, OOCert.V.subClassOf, a⟩ := by
  simp only [HoldsT, hv.equivalentClass, hv.subClassOf] at *; exact scmEqc1_ap h h1

/-- scm-eqp1 is scm-eqp1 (t9_r9), either head atom. -/
theorem arm_scmEqp1 (h : Pinned.Rules.T9 M) {a b : OOCert.Term}
    (h1 : HoldsT M ι ⟨a, OOCert.V.equivalentProperty, b⟩) :
    HoldsT M ι ⟨a, OOCert.V.subPropertyOf, b⟩ ∧ HoldsT M ι ⟨b, OOCert.V.subPropertyOf, a⟩ := by
  simp only [HoldsT, hv.equivalentProperty, hv.subPropertyOf] at *; exact scmEqp1_ap h h1

/-- cls-svf1 is cls-svf1 (t6_r9). -/
theorem arm_clsSvf1 (h : Pinned.Rules.T6 M) {r p c x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨r, OOCert.V.onProperty, p⟩) (h2 : HoldsT M ι ⟨r, OOCert.V.someValuesFrom, c⟩)
    (h3 : HoldsT M ι ⟨x, p, y⟩) (h4 : HoldsT M ι ⟨y, OOCert.V.type, c⟩) :
    HoldsT M ι ⟨x, OOCert.V.type, r⟩ := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.someValuesFrom] at *
  exact clsSvf1_ap h h2 h1 h3 h4

/-- cls-avf is cls-avf (t6_r11). -/
theorem arm_clsAvf (h : Pinned.Rules.T6 M) {r p c x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨r, OOCert.V.onProperty, p⟩) (h2 : HoldsT M ι ⟨r, OOCert.V.allValuesFrom, c⟩)
    (h3 : HoldsT M ι ⟨x, OOCert.V.type, r⟩) (h4 : HoldsT M ι ⟨x, p, y⟩) :
    HoldsT M ι ⟨y, OOCert.V.type, c⟩ := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.allValuesFrom] at *
  exact clsAvf_ap h h2 h1 h3 h4

/-- cls-hv1 is cls-hv1 (t6_r12). -/
theorem arm_clsHv1 (h : Pinned.Rules.T6 M) {r p v x : OOCert.Term}
    (h1 : HoldsT M ι ⟨r, OOCert.V.onProperty, p⟩) (h2 : HoldsT M ι ⟨r, OOCert.V.hasValue, v⟩)
    (h3 : HoldsT M ι ⟨x, OOCert.V.type, r⟩) : HoldsT M ι ⟨x, p, v⟩ := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.hasValue] at *
  exact clsHv1_ap h h2 h1 h3

/-- cls-hv2 is cls-hv2 (t6_r13). -/
theorem arm_clsHv2 (h : Pinned.Rules.T6 M) {r p v x : OOCert.Term}
    (h1 : HoldsT M ι ⟨r, OOCert.V.onProperty, p⟩) (h2 : HoldsT M ι ⟨r, OOCert.V.hasValue, v⟩)
    (h3 : HoldsT M ι ⟨x, p, v⟩) : HoldsT M ι ⟨x, OOCert.V.type, r⟩ := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.hasValue] at *
  exact clsHv2_ap h h2 h1 h3

/-- cls-int1 is cls-int1 (t6_r5), for a list of n ≥ 1 members. -/
theorem arm_clsInt1 (h : Pinned.Rules.T6 M) {c l x : OOCert.Term} {ms : List OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.V.intersectionOf, l⟩) (hL : ListSem M (ι l) (ms.map ι))
    (hx : ∀ m ∈ ms, HoldsT M ι ⟨x, OOCert.V.type, m⟩) : HoldsT M ι ⟨x, OOCert.V.type, c⟩ := by
  simp only [HoldsT, hv.type, hv.intersectionOf] at *
  exact clsInt1_ap h h1 hL (fun ck hck => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hck; exact hx m hm)

/-- cls-int2 is cls-int2 (t6_r6). -/
theorem arm_clsInt2 (h : Pinned.Rules.T6 M) {c l x m : OOCert.Term} {ms : List OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.V.intersectionOf, l⟩) (hL : ListSem M (ι l) (ms.map ι))
    (hx : HoldsT M ι ⟨x, OOCert.V.type, c⟩) (hm : m ∈ ms) : HoldsT M ι ⟨x, OOCert.V.type, m⟩ := by
  simp only [HoldsT, hv.type, hv.intersectionOf] at *
  exact clsInt2_ap h h1 hL hx _ (List.mem_map_of_mem hm)

/-- cls-uni is cls-uni (t6_r7). -/
theorem arm_clsUni (h : Pinned.Rules.T6 M) {c l x m : OOCert.Term} {ms : List OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.V.unionOf, l⟩) (hL : ListSem M (ι l) (ms.map ι))
    (hm : m ∈ ms) (hx : HoldsT M ι ⟨x, OOCert.V.type, m⟩) : HoldsT M ι ⟨x, OOCert.V.type, c⟩ := by
  simp only [HoldsT, hv.type, hv.unionOf] at *
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := ι) hm)
  exact clsUni_ap h hi h1 hL (by rw [he]; exact hx)

/-- cls-oo is cls-oo (t6_r20). -/
theorem arm_clsOo (h : Pinned.Rules.T6 M) {c l m : OOCert.Term} {ms : List OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.V.oneOf, l⟩) (hL : ListSem M (ι l) (ms.map ι)) (hm : m ∈ ms) :
    HoldsT M ι ⟨m, OOCert.V.type, c⟩ := by
  simp only [HoldsT, hv.type, hv.oneOf] at *
  exact clsOo_ap h h1 hL _ (List.mem_map_of_mem hm)

/-- scm-svf1 is scm-svf1 (t9_r16). -/
theorem arm_scmSvf1 (h : Pinned.Rules.T9 M) {c1 c2 y1 y2 p : OOCert.Term}
    (h1 : HoldsT M ι ⟨c1, OOCert.V.someValuesFrom, y1⟩) (h2 : HoldsT M ι ⟨c1, OOCert.V.onProperty, p⟩)
    (h3 : HoldsT M ι ⟨c2, OOCert.V.someValuesFrom, y2⟩) (h4 : HoldsT M ι ⟨c2, OOCert.V.onProperty, p⟩)
    (h5 : HoldsT M ι ⟨y1, OOCert.V.subClassOf, y2⟩) : HoldsT M ι ⟨c1, OOCert.V.subClassOf, c2⟩ := by
  simp only [HoldsT, hv.someValuesFrom, hv.onProperty, hv.subClassOf] at *
  exact scmSvf1_ap h h1 h2 h3 h4 h5

/-- scm-svf2 is scm-svf2 (t9_r17). -/
theorem arm_scmSvf2 (h : Pinned.Rules.T9 M) {c1 c2 y p1 p2 : OOCert.Term}
    (h1 : HoldsT M ι ⟨c1, OOCert.V.someValuesFrom, y⟩) (h2 : HoldsT M ι ⟨c1, OOCert.V.onProperty, p1⟩)
    (h3 : HoldsT M ι ⟨c2, OOCert.V.someValuesFrom, y⟩) (h4 : HoldsT M ι ⟨c2, OOCert.V.onProperty, p2⟩)
    (h5 : HoldsT M ι ⟨p1, OOCert.V.subPropertyOf, p2⟩) :
    HoldsT M ι ⟨c1, OOCert.V.subClassOf, c2⟩ := by
  simp only [HoldsT, hv.someValuesFrom, hv.onProperty, hv.subClassOf, hv.subPropertyOf] at *
  exact scmSvf2_ap h h1 h2 h3 h4 h5

/-- scm-avf1 is scm-avf1 (t9_r18). -/
theorem arm_scmAvf1 (h : Pinned.Rules.T9 M) {c1 c2 y1 y2 p : OOCert.Term}
    (h1 : HoldsT M ι ⟨c1, OOCert.V.allValuesFrom, y1⟩) (h2 : HoldsT M ι ⟨c1, OOCert.V.onProperty, p⟩)
    (h3 : HoldsT M ι ⟨c2, OOCert.V.allValuesFrom, y2⟩) (h4 : HoldsT M ι ⟨c2, OOCert.V.onProperty, p⟩)
    (h5 : HoldsT M ι ⟨y1, OOCert.V.subClassOf, y2⟩) : HoldsT M ι ⟨c1, OOCert.V.subClassOf, c2⟩ := by
  simp only [HoldsT, hv.allValuesFrom, hv.onProperty, hv.subClassOf] at *
  exact scmAvf1_ap h h1 h2 h3 h4 h5

/-- scm-avf2 is scm-avf2 (t9_r19); its head is `c2 rdfs:subClassOf c1`. -/
theorem arm_scmAvf2 (h : Pinned.Rules.T9 M) {c1 c2 y p1 p2 : OOCert.Term}
    (h1 : HoldsT M ι ⟨c1, OOCert.V.allValuesFrom, y⟩) (h2 : HoldsT M ι ⟨c1, OOCert.V.onProperty, p1⟩)
    (h3 : HoldsT M ι ⟨c2, OOCert.V.allValuesFrom, y⟩) (h4 : HoldsT M ι ⟨c2, OOCert.V.onProperty, p2⟩)
    (h5 : HoldsT M ι ⟨p1, OOCert.V.subPropertyOf, p2⟩) :
    HoldsT M ι ⟨c2, OOCert.V.subClassOf, c1⟩ := by
  simp only [HoldsT, hv.allValuesFrom, hv.onProperty, hv.subClassOf, hv.subPropertyOf] at *
  exact scmAvf2_ap h h1 h2 h3 h4 h5

/-- scm-dom1 is scm-dom1 (t9_r11). -/
theorem arm_scmDom1 (h : Pinned.Rules.T9 M) {p c1 c2 : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.domain, c1⟩) (h2 : HoldsT M ι ⟨c1, OOCert.V.subClassOf, c2⟩) :
    HoldsT M ι ⟨p, OOCert.V.domain, c2⟩ := by
  simp only [HoldsT, hv.domain, hv.subClassOf] at *; exact scmDom1_ap h h1 h2

/-- scm-dom2 is scm-dom2 (t9_r12). -/
theorem arm_scmDom2 (h : Pinned.Rules.T9 M) {p1 p2 c : OOCert.Term}
    (h1 : HoldsT M ι ⟨p2, OOCert.V.domain, c⟩) (h2 : HoldsT M ι ⟨p1, OOCert.V.subPropertyOf, p2⟩) :
    HoldsT M ι ⟨p1, OOCert.V.domain, c⟩ := by
  simp only [HoldsT, hv.domain, hv.subPropertyOf] at *; exact scmDom2_ap h h1 h2

/-- scm-rng1 is scm-rng1 (t9_r13). -/
theorem arm_scmRng1 (h : Pinned.Rules.T9 M) {p c1 c2 : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.range, c1⟩) (h2 : HoldsT M ι ⟨c1, OOCert.V.subClassOf, c2⟩) :
    HoldsT M ι ⟨p, OOCert.V.range, c2⟩ := by
  simp only [HoldsT, hv.range, hv.subClassOf] at *; exact scmRng1_ap h h1 h2

/-- scm-rng2 is scm-rng2 (t9_r14). -/
theorem arm_scmRng2 (h : Pinned.Rules.T9 M) {p1 p2 c : OOCert.Term}
    (h1 : HoldsT M ι ⟨p2, OOCert.V.range, c⟩) (h2 : HoldsT M ι ⟨p1, OOCert.V.subPropertyOf, p2⟩) :
    HoldsT M ι ⟨p1, OOCert.V.range, c⟩ := by
  simp only [HoldsT, hv.range, hv.subPropertyOf] at *; exact scmRng2_ap h h1 h2

end Arms

end Bridge
end OwlRlPr1
