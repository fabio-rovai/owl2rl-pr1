# The bridge: certified verdicts from OO's answers

The bridge is a tool that takes an answer from the open-ontologies (OO) reasoner, version 2.2.0, and converts it into a verdict that names the Lean theorem behind it. The bridge takes the following inputs: O1 and O2 in functional syntax, the reasoner's certificate or closure, a blank-node bijection, and a literal table. The bridge produces one JSON verdict: `certified-entailed`, `certified-not-entailed`, `certified-inconsistent`, `certified-consistent`, or `refused` with the name of the failing check.

## Running it

```sh
lake build pr1-cert
python3 scripts/bridge/fs2json.py premise.ofn o1.json
python3 scripts/bridge/fs2json.py conclusion.ofn o2.json        # only for an entailment question
printf 'load premise.ofn\nreason --profile owl-rl --certificate cert\n' > cmds.txt
open-ontologies --data-dir oo-data batch cmds.txt               # writes cert/asserted.tsv, derivations.tsv, refutation.tsv
.lake/build/bin/pr1-cert graph o1.json o2.json > graph.json
python3 scripts/bridge/littable.py graph.json table.json
python3 scripts/bridge/bij.py cert/asserted.tsv graph.json bij.tsv
.lake/build/bin/pr1-cert check --o1 o1.json --o2 o2.json --cert cert --bij bij.tsv --table table.json --complete
```

| `pr1-cert check` option | Effect |
|---|---|
| `--o2 O2.json` | ask whether O1 entails O2; without it, ask whether O1 is consistent |
| `--complete` | saturate OO's closure (untrusted) before the no or consistency check |
| `--closure C.tsv` | replace OO's closure on the no and consistency sides |
| `--dump-closure C.tsv` | write the closure that was checked |
| `--test NAME` | label the JSON verdict |

| Script | Role |
|---|---|
| `scripts/bridge/run_corpus.py` | the corpus run, writes `evidence/bridge/` |
| `w3c/owl2-tests/` | the 40 RL tests the corpus runs, `extract_rl.py` and `PROVENANCE.json` (source URLs and sha256) |
| `scripts/bridge/oo-fixture/` | OO 2.2.0's `tests/fixtures/ofn/all_constructs.ofn` |
| `scripts/bridge/selftest.py` | the gate self-test, run by `scripts/gates.sh` |

| Verdict | Theorem | Hypotheses decided |
|---|---|---|
| `certified-entailed` | `OwlRlPr1.Bridge.entailed_tab` | `hypCheck` gives `PR1CorrectedHyp` |
| `certified-entailed` (O1 with anonymous individuals) | `OwlRlPr1.Bridge.entailed_guarded_tab` | `hypCheckGuarded` gives `PR1CorrectedGuardedHyp` |
| `certified-not-entailed` | `OwlRlPr1.Bridge.not_entailed_tab` | `hypCheck` gives `PR1CorrectedHyp` |
| `certified-inconsistent` | `OwlRlPr1.Bridge.inconsistent_tab` | `o1Check` gives `O1Hyp` |
| `certified-inconsistent` (O1 with anonymous individuals) | `OwlRlPr1.Bridge.inconsistent_guarded_tab` | `o1CheckGuarded` gives `O1GuardedHyp` |
| `certified-consistent` | `OwlRlPr1.Bridge.consistent_tab` | `o1Check` gives `O1Hyp` |

## The headline theorems

```lean
theorem entailed_tab (tab : LitTable) (O1 O2 : Ontology) (hh : hypCheck tab O1 O2 = true)
    (lk : String → Option Node) {θ : BNode → Node} {A : List OOCert.Triple}
    {steps : List OOCert.Step} (h : yesCheck (decode lk) θ (RDF O1) (RDF O2) A steps = true) :
    ∀ D : DatatypeMap, tab.Agrees D → DEntails D O1 O2

theorem not_entailed_tab (tab : LitTable) (O1 O2 : Ontology) (hh : hypCheck tab O1 O2 = true)
    {C : Graph} (h : noCheck tab (RDF O1) (RDF O2) C = true) :
    ∀ D : DatatypeMap, tab.Agrees D → ¬ DEntails D O1 O2

theorem inconsistent_tab (tab : LitTable) (O1 : Ontology) (hh : o1Check tab O1 = true)
    (lk : String → Option Node) {A : List OOCert.Triple} {r : OOCert.Refutation}
    (h : refuteCheck (decode lk) (RDF O1) A r = true) :
    ∀ D : DatatypeMap, tab.Agrees D → ¬ Consistent D O1

theorem consistent_tab (tab : LitTable) (O1 : Ontology) (hh : o1Check tab O1 = true)
    {C : Graph} (h : consCheck tab (RDF O1) C = true) :
    ∀ D : DatatypeMap, tab.Agrees D → Consistent D O1

theorem entailed_guarded_tab (tab : LitTable) (O1 O2 : Ontology)
    (hh : hypCheckGuarded tab O1 O2 = true) (lk : String → Option Node) {θ : BNode → Node}
    {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck (decode lk) θ (RDF O1) (RDF O2) A steps = true) :
    ∀ D : DatatypeMap, tab.Agrees D → DEntails D O1 O2

theorem inconsistent_guarded_tab (tab : LitTable) (O1 : Ontology)
    (hh : o1CheckGuarded tab O1 = true) (lk : String → Option Node) {A : List OOCert.Triple}
    {r : OOCert.Refutation} (h : refuteCheck (decode lk) (RDF O1) A r = true) :
    ∀ D : DatatypeMap, tab.Agrees D → ¬ Consistent D O1
```

These rest on first-order statements, each proved for both blank-node readings rd.

```lean
theorem yes_fo (D : DatatypeMap) (rd : Reading) {τ : OOCert.Term → Node} (hτ : VocOK τ)
    {θ : BNode → Node} {G1 G2 : Graph} {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck τ θ G1 G2 A steps = true) :
    FOEntails ((RLTheory D).add (rd.FO G1)) (FOex G2)

theorem yes_fo_guarded (D : DatatypeMap) (rd : Reading) {τ : OOCert.Term → Node} (hτ : VocOK τ)
    {θ : BNode → Node} {G1 G2 : Graph} {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck τ θ G1 G2 A steps = true) :
    FOEntails ((RLTheoryGuarded D).add (rd.FO G1)) (FOex G2)

theorem noCheck_sound (D : DatatypeMap) (rd : Reading) {tab : LitTable} (hag : tab.Agrees D)
    {G1 G2 C : Graph} (h : noCheck tab G1 G2 C = true) :
    ¬ FOEntails ((RLTheoryOn D (G1 ++ G2)).add (rd.FO G1)) (FOex G2)
```

The verdicts go through the halves of the corrected PR1 on main: Sound.pr1_sound for yes, Complete.pr1Repaired2_complete_on for no, Complete.inconsistent_complete for consistency, and Sound.pr1Guarded_sound, the soundness half of pr1CorrectedGuarded, for the guarded yes. Every stated theorem is pinned and audited.

| Decider | Soundness theorem | Decides |
|---|---|---|
| `hypCheck` | `hypCheck_sound` | `PR1CorrectedHyp D O1 O2` |
| `hypCheckGuarded` | `hypCheckGuarded_sound` | `PR1CorrectedGuardedHyp D O1 O2` |
| `o1Check` | `o1Check_sound` | `O1Hyp D O1` |
| `o1CheckGuarded` | `o1CheckGuarded_sound` | `O1GuardedHyp D O1` |

Pins: `OwlRlPr1/Bridge/Pins.lean`.

## What is trusted

The trusted step is the compiled execution of the checker functions by the Lean compiler and runtime. The theorems are about these checker functions. No proof uses native_decide.

The parsing, bijection search, literal table and saturation are untrusted. They are untrusted because they produce inputs to the checker functions and the checker functions decide them.

The checker functions are as follows: `hypCheck`, `o1Check`, `hypCheckGuarded`, `o1CheckGuarded`, `yesCheck`, `noCheck`, `refuteCheck`, `consCheck`, `OOCert.checkCert`, `OOCert.checkRefutationFast`.

## The yes side

Each of OOCert's 33 derivation arms and 12 refutation arms is read as one pinned W3C rule, one lemma per arm. One case is refused: cls-int1 over rdf:nil, which OOCert accepts and no W3C rule licenses (Finding 10). The yes theorem holds under both blank-node readings.

| OOCert arm | Pinned rule | Field |
|---|---|---|
| rdfs2 | prp-dom | `t5_r3` |
| rdfs3 | prp-rng | `t5_r4` |
| rdfs5 | scm-spo | `t9_r8` |
| rdfs7 | prp-spo1 | `t5_r11` |
| rdfs9 | cax-sco | `t7_r2` |
| rdfs11 | scm-sco | `t9_r3` |
| prp-trp | prp-trp | `t5_r10` |
| prp-symp | prp-symp | `t5_r8` |
| prp-inv1, prp-inv2 | prp-inv1, prp-inv2 | `t5_r17`, `t5_r18` |
| eq-sym, eq-trans | eq-sym, eq-trans | `t4_r3`, `t4_r4` |
| eq-rep-s, eq-rep-p, eq-rep-o | eq-rep-s, eq-rep-p, eq-rep-o | `t4_r5`, `t4_r6`, `t4_r7` |
| scm-eqc1, scm-eqp1 | scm-eqc1, scm-eqp1 | `t9_r4`, `t9_r9` |
| cls-svf1, cls-avf, cls-hv1, cls-hv2 | same | `t6_r9`, `t6_r11`, `t6_r12`, `t6_r13` |
| cls-int1, list of length n ≥ 1 | cls-int1 | `t6_r5` |
| cls-int1, list `rdf:nil` | refused by `armOK` (Finding 10) | none |
| cls-int2, cls-uni, cls-oo | same | `t6_r6`, `t6_r7`, `t6_r20` |
| scm-svf1, scm-svf2, scm-avf1, scm-avf2 | same | `t9_r16` to `t9_r19` |
| scm-dom1, scm-dom2, scm-rng1, scm-rng2 | same | `t9_r11` to `t9_r14` |

| OOCert refutation arm | Pinned rule | Field |
|---|---|---|
| cax-dw | cax-dw | `t7_r5` |
| cls-com | cls-com | `t6_r8` |
| cls-nothing2 | cls-nothing2 | `t6_r4` |
| prp-irp | prp-irp | `t5_r7` |
| prp-asyp | prp-asyp | `t5_r9` |
| prp-pdw | prp-pdw | `t5_r15` |
| eq-diff1 | eq-diff1 | `t4_r8` |
| prp-npa1, prp-npa2 | prp-npa1, prp-npa2 | `t5_r20`, `t5_r21` |
| cls-maxc1 | cls-maxc1 | `t6_r14` |
| cls-maxqc1, cls-maxqc2 | cls-maxqc1, cls-maxqc2 | `t6_r16`, `t6_r17` |

## Anonymous individuals

OOCert does not have a prp-key arm. Therefore, every step it accepts is also an instance of the guarded rule set. A certificate therefore covers an O1 with anonymous individuals through the soundness half of pr1CorrectedGuarded, when O1 declares its named individuals.

The no and consistency sides still need O1 without anonymous individuals, and a refusal names O1.AnonFree.

## The no side

The no side checks a closure. The closure must contain RDF(O1), be closed under every instance of a rule in RLTheoryOn, have no rule with a false head firing, and miss some ground triple of RDF(O2).

OO's closure does not pass this check on its own in any corpus run, because OO does not run eq-ref, cls-thing, cls-nothing1, prp-ap, or dt-type1. With the --complete option, the closure is saturated first, and then the checker decides the result.

## The structural check

pr1-cert computes RDF(O1) from the parsed O1 and checks that OO's asserted graph, decoded through the supplied bijection, is the same set of triples. The bijection must be injective and onto the blank nodes of RDF(O1). The hypotheses are decided one at a time, and a refusal names the first one that fails.

The theorems need each asserted triple to decode into RDF(O1), and yesCheck and refuteCheck check exactly that. The set equality is another check that OO read the same ontology as the one the verdict is about.

The checks in `pr1-cert check` run in the following order:

1. parse O1, O2, the certificate and the table;
2. the bijection (lines `OO-label TAB _:nK`, injective, in range, onto);
3. the decoded asserted graph equals RDF(O1) as a set;
4. the hypotheses: `hypCheck` or `o1Check`, else `hypCheckGuarded` or `o1CheckGuarded` (yes and inconsistent sides only);
5. a refutation, if OO wrote one: `refuteCheck`;
6. `OOCert.checkCert` and `armOK` on the derivations;
7. with O2: `yesCheck`, else `noCheck` on OO's closure, else (with `--complete`) `noCheck` on the saturated closure;
8. without O2: `consCheck`, in the same way.

## The datatype map

Every verdict holds for every datatype map that agrees with the supplied literal table. The table contains information about each literal's value class, the datatypes in NDT, and value space membership. SeparatesCards, OverMap and FreshDatatypes are decided from the table.

littable.py generates the table from the XSD lexical rules. Nothing checks the table against XSD. Trusting a verdict for the OWL 2 datatype map assumes the classification of the listed literals is correct, or that the XSD value spaces have been formalised for the listed literals.

```lean
def Agrees (D : DatatypeMap) : Prop :=
  (∀ e ∈ tab.lits, (D.value e.1).isSome = e.2.isSome) ∧
  (∀ e₁ ∈ tab.lits, ∀ e₂ ∈ tab.lits, ∀ k₁ k₂, e₁.2 = some k₁ → e₂.2 = some k₂ →
    (D.value e₁.1 = D.value e₂.1 ↔ k₁ = k₂)) ∧
  (∀ e ∈ tab.ndt, D.ndt e.1 = e.2) ∧
  (∀ e ∈ tab.lits, ∀ d ∈ tab.ndt, d.2 = true → ∀ v, D.value e.1 = some v →
    (D.vs d.1 v ↔ (e.1, d.1) ∈ tab.vs))
```

## Gates and negative tests

The scripts/gates.sh script builds from lake clean, runs the axiom pins and the audit, and then runs the bridge self-test. There are 6 positive controls that must be certified and 6 negative tests that must be refused with the named check. If BRIDGE_SELFTEST_SABOTAGE is set, the self-test skips one mutation and the gate fails.

| Test | Input | Expected |
|---|---|---|
| P1 | entailment, OO certificate | `certified-entailed`, `entailed_tab` |
| P2 | non-entailment, OO closure completed | `certified-not-entailed`, `not_entailed_tab` |
| P3 | non-entailment, supplied closure | `certified-not-entailed`, `not_entailed_tab` |
| P4 | consistent O1 | `certified-consistent`, `consistent_tab` |
| P5 | inconsistent O1, OO refutation | `certified-inconsistent`, `inconsistent_tab` |
| P6 | entailment, O1 with a declared anonymous individual | `certified-entailed`, `entailed_guarded_tab` |
| N1 | a mutated derivation step | refused by `OOCert.checkCert` |
| N2 | a closure missing one cax-sco instance | refused by `noCheck (supplied closure)` |
| N3 | a wrong bijection (two blank nodes swapped) | refused by `structural: asserted graph = RDF(O1)` |
| N4 | an O1 with an undeclared anonymous individual (repair (a)) | refused by `hypothesis O1.AnonFree`; the guarded variant fails at `O1.DeclaresIndividuals` |
| N5 | a mutated refutation step | refused by `OOCert.checkRefutationFast` |
| N6 | the no side with an anonymous individual | refused by `hypothesis O1.AnonFree` |

We ran two negatives through gates.sh. Deleting the pin of entailed_tab results in the axiom audit failing with one problem. A new theorem that we proved using native_decide results in the axiom audit failing with three problems: a new axiom, a theorem that depends on the axiom, and a theorem that has no pin.

| Gate negative, one run each through `scripts/gates.sh` | gates.sh exit | Failing check |
|---|---|---|
| G1: delete the pin of `entailed_tab` | 1 | axiom audit: `theorem 'OwlRlPr1.Bridge.entailed_tab' has no pin` |
| G2: add `theorem gate_probe : (2 : Nat) + 2 = 4 := by native_decide` | 1 | axiom audit: 3 problems (the `native_decide` axiom, the theorem that depends on it, no pin) |
| N1 to N6: `BRIDGE_SELFTEST_SABOTAGE=Nk` | 1 each | bridge self-test: the skipped mutation is certified, so the expectation fails |

## The corpus

We ran OO 2.2.0 over the 40 W3C OWL 2 RL tests. These tests have both a functional syntax and an RDF/XML premise. We ran OO once on each premise, and also ran OO's all_constructs fixture.

Of the 100 checks with a W3C label, 74 were certified and all 74 agreed with the label. We did not have any checks that contradicted the label. There were 27 checks that were refused, the fixture included.

The numbers are in the summary files in the evidence/bridge directory. The per-run records are in the same directory as the summary files. The numbers were generated by run_corpus.py. OO's two rule tables give the same verdicts.

| | `--profile owl-rl` | `--profile owl-rl-ext` |
|---|---|---|
| tests (40 W3C, 1 OO fixture) | 41 | 41 |
| OO runs | 81 | 81 |
| checks | 101 | 101 |
| certified-consistent | 60 | 60 |
| certified-inconsistent | 12 | 12 |
| certified-not-entailed | 2 | 2 |
| certified-entailed | 0 | 0 |
| refused | 27 | 27 |
| agree with the W3C label / contradict it | 74 / 0 | 74 / 0 |
| closures completed by saturation | 62 | 62 |
| pr1-cert check, total / slowest (ms) | 3292.9 / 65.3 | 3365.8 / 65.0 |
| OO, total over all runs (ms) | 1248.2 | 1223.3 |

| Refused at | Checks | Tests (each on both premises) |
|---|---|---|
| `hypothesis O2.RepairedO2 (repairs (c) and (d))` | 12 | DisjointClasses-001, DisjointClasses-003, ObjectQCR-002 (complement class in O2); DisjointDataProperties-002, DisjointObjectProperties-001, DisjointObjectProperties-002 (DifferentIndividuals in O2) |
| `hypothesis O1.InRL: RLGrammar` | 4 | ReflexiveProperty-001 (consistency and entailment) |
| `hypothesis O1.InRL: Typing` | 4 | FS2RDF-domain-range-simple-ar, FS2RDF-equivalent-classes-3-annotation-ar |
| `noCheck (engine closure, completed)` | 4 | Keys-003 (prp-key), ObjectPropertyChain-001 (prp-spo2): the closure contains RDF(O2), OO did not derive it |
| `consCheck (engine closure, completed)` | 2 | Keys-006: eq-diff1 fires in the closure, OO answered consistent |
| `structural: asserted graph = RDF(O1)` | 1 | OO's all_constructs.ofn: OO's reader lowercases the language tag `en-GB` |

No W3C positive entailment test was certified. Six of them have conclusions that are outside of the assertion forms in PR1. One premise is not in OWL 2 RL. In the other two, the conclusion is not derived by OO.

To exercise the yes side, we asked questions in PR1's assertion forms about each consistent W3C premise. OO derived 18 of these assertions, and pr1-cert certified all 18 as entailed. OO did not derive the other 71, and pr1-cert certified 67 of them as not entailed.

| PR1-form questions (RDF/XML premises of the consistency tests, up to 12 per side per test) | Checks | Verdicts |
|---|---|---|
| OO derived the assertion | 18 | 18 certified-entailed |
| OO did not derive it | 71 | 67 certified-not-entailed; 3 refused at `noCheck` (Keys-003 `SameIndividual`, Keys-004 `SameIndividual(:Peter :Peter_Griffin)`, ObjectPropertyChain-001 `hasAunt`); 1 refused at `O1.InRL: RLGrammar` |

## OO's missing rules

OO's source lists 33 of the 78 OWL 2 RL rules as evaluated, and its documentation names prp-key and prp-spo2 as missing. Our runs confirm 4 gaps that change an answer. Each of these gaps has a smallest repro in the scripts/bridge/repros directory.

For each of these gaps, pr1-cert refuses and gives the triple that OO did not derive or the false-headed rule that fires. The details are in [bridge-findings.md](bridge-findings.md).
