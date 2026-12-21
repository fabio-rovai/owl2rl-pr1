import OwlRlPr1.Full.Rules

/-!
# The rule Tables 4-9, pinned

Each structure below is one table of OWL 2 Profiles (Second Edition) §4.3,
https://www.w3.org/TR/owl2-profiles/, and each field is one rule: its
docstring is the content-pinned cell text of `~/projects/w3c-pinned`
(`cells/profiles.json`, normalisation `w3c-pinned/1`, HEAD db9b6a3), byte for
byte, and its type says that a first-order structure `M` satisfies the rule
of `Full/Rules.lean` (every instance of it, for a schema). `python3
~/projects/w3c-pinned/check.py --doc profiles --lean --module
OwlRlPr1.Full.Pinned.Rules --project .` checks that each of the 78 pins has
exactly one field with its exact text; `PinGate.lean` checks that each
field's docstring carries the label of the rule its type uses.

`models_RLTheory_iff` proves that `M` satisfies the rule set `RLTheory D`
exactly when it satisfies the six tables.

This module holds only the pinned structures and statements about them:
check.py requires every structure of a checked module to be a pinned table.
-/

namespace OwlRlPr1.Full.Pinned.Rules

open OwlRlPr1.Full

/--
OWL 2 Web Ontology Language Profiles (Second Edition), Table 4. The Semantics of Equality
source: https://www.w3.org/TR/owl2-profiles/
section: 4.3 Reasoning in OWL 2 RL and RDF Graphs using Rules
informative: no
table-html-sha256: 3b180c8f7721c170c8d2c5c6afa11b3fed5d2f18514ce976b3e1af669fb48065
pins: 9
-/
structure T4 (M : Structure) : Prop where
  /--
  pin: profiles t4_r2
  source: https://www.w3.org/TR/owl2-profiles/#eq-ref
  table: Table 4. The Semantics of Equality
  row: 2
  c1: eq-ref
  c2 [If]: T(?s, ?p, ?o)
  c3 [then]: T(?s, owl:sameAs, ?s)
  | T(?p, owl:sameAs, ?p)
  | T(?o, owl:sameAs, ?o)
  sha256: 51f77cc66b32690fe3d340fd9306300364d87e99f12832fff750bdfdcfcda27f
  -/
  t4_r2 : Rules.eqRef.Holds M
  /--
  pin: profiles t4_r3
  source: https://www.w3.org/TR/owl2-profiles/#eq-sym
  table: Table 4. The Semantics of Equality
  row: 3
  c1: eq-sym
  c2 [If]: T(?x, owl:sameAs, ?y)
  c3 [then]: T(?y, owl:sameAs, ?x)
  sha256: 830b874e09aaea2b098074c66cb842020d011b973470e975256bcef9d3be733a
  -/
  t4_r3 : Rules.eqSym.Holds M
  /--
  pin: profiles t4_r4
  source: https://www.w3.org/TR/owl2-profiles/#eq-trans
  table: Table 4. The Semantics of Equality
  row: 4
  c1: eq-trans
  c2 [If]: T(?x, owl:sameAs, ?y)
  | T(?y, owl:sameAs, ?z)
  c3 [then]: T(?x, owl:sameAs, ?z)
  sha256: 04f68c7aaf290a7987c149c9f4a8cb1133f738f62d57ad955ac9cbb41b3c0823
  -/
  t4_r4 : Rules.eqTrans.Holds M
  /--
  pin: profiles t4_r5
  source: https://www.w3.org/TR/owl2-profiles/#eq-rep-s
  table: Table 4. The Semantics of Equality
  row: 5
  c1: eq-rep-s
  c2 [If]: T(?s, owl:sameAs, ?s')
  | T(?s, ?p, ?o)
  c3 [then]: T(?s', ?p, ?o)
  sha256: 215d904414f95984c3fddf7866d67758bbb4deb1c865ccb385d5f491ed47ae48
  -/
  t4_r5 : Rules.eqRepS.Holds M
  /--
  pin: profiles t4_r6
  source: https://www.w3.org/TR/owl2-profiles/#eq-rep-p
  table: Table 4. The Semantics of Equality
  row: 6
  c1: eq-rep-p
  c2 [If]: T(?p, owl:sameAs, ?p')
  | T(?s, ?p, ?o)
  c3 [then]: T(?s, ?p', ?o)
  sha256: 7a568f095da992f00ca23e64a31bf2bcfa8893bc574d6193debc4ccce943300a
  -/
  t4_r6 : Rules.eqRepP.Holds M
  /--
  pin: profiles t4_r7
  source: https://www.w3.org/TR/owl2-profiles/#eq-rep-o
  table: Table 4. The Semantics of Equality
  row: 7
  c1: eq-rep-o
  c2 [If]: T(?o, owl:sameAs, ?o')
  | T(?s, ?p, ?o)
  c3 [then]: T(?s, ?p, ?o')
  sha256: c5b2441070c58881a7f13c09ff2eb910619fdb4921f65de9a406b2683243502e
  -/
  t4_r7 : Rules.eqRepO.Holds M
  /--
  pin: profiles t4_r8
  source: https://www.w3.org/TR/owl2-profiles/#eq-diff1
  table: Table 4. The Semantics of Equality
  row: 8
  c1: eq-diff1
  c2 [If]: T(?x, owl:sameAs, ?y)
  | T(?x, owl:differentFrom, ?y)
  c3 [then]: false
  sha256: d1db334949be385c8f16d93cd1daa77e0b10405f31547bcd9ac3a3481c05fce0
  -/
  t4_r8 : Rules.eqDiff1.Holds M
  /--
  pin: profiles t4_r9
  source: https://www.w3.org/TR/owl2-profiles/#eq-diff2
  table: Table 4. The Semantics of Equality
  row: 9
  c1: eq-diff2
  c2 [If]: T(?x, rdf:type, owl:AllDifferent)
  | T(?x, owl:members, ?y)
  | LIST[?y, ?z_{1}, ..., ?z_{n}]
  | T(?z_{i}, owl:sameAs, ?z_{j})
  c3 [then]: false
  c4: for each 1 ≤ i < j ≤ n
  sha256: ec652d8332663c8619aa5e0a63b8b13e3342803bbd198d5120ec0cfce35d3c3e
  -/
  t4_r9 : ∀ n i j, 1 ≤ i → i < j → j ≤ n → (Rules.eqDiff2 n i j).Holds M
  /--
  pin: profiles t4_r10
  source: https://www.w3.org/TR/owl2-profiles/#eq-diff3
  table: Table 4. The Semantics of Equality
  row: 10
  c1: eq-diff3
  c2 [If]: T(?x, rdf:type, owl:AllDifferent)
  | T(?x, owl:distinctMembers, ?y)
  | LIST[?y, ?z_{1}, ..., ?z_{n}]
  | T(?z_{i}, owl:sameAs, ?z_{j})
  c3 [then]: false
  c4: for each 1 ≤ i < j ≤ n
  sha256: 32f6df0d7a5ef8e3dc07a49d8a7c93182dda57652d6f0762ebd8edb489324800
  -/
  t4_r10 : ∀ n i j, 1 ≤ i → i < j → j ≤ n → (Rules.eqDiff3 n i j).Holds M

/--
OWL 2 Web Ontology Language Profiles (Second Edition), Table 5. The Semantics of Axioms about Properties
source: https://www.w3.org/TR/owl2-profiles/
section: 4.3 Reasoning in OWL 2 RL and RDF Graphs using Rules
informative: no
table-html-sha256: 6726bb1d665afd187edb9c98d159272b783bbd1926a6d78e5a83074bb7582fce
pins: 20
-/
structure T5 (M : Structure) : Prop where
  /--
  pin: profiles t5_r2
  source: https://www.w3.org/TR/owl2-profiles/#prp-ap
  table: Table 5. The Semantics of Axioms about Properties
  row: 2
  c1: prp-ap
  c2 [If]:
  c3 [then]: T(ap, rdf:type, owl:AnnotationProperty)
  c4: for each built-in annotation property of OWL 2 RL
  sha256: c7c3e27942456fc09827afe75dabf869de8b21de56fc0911f4dc999033d30404
  -/
  t5_r2 : ∀ ap ∈ builtinAnnotationProperties, (Rules.prpAp ap).Holds M
  /--
  pin: profiles t5_r3
  source: https://www.w3.org/TR/owl2-profiles/#prp-dom
  table: Table 5. The Semantics of Axioms about Properties
  row: 3
  c1: prp-dom
  c2 [If]: T(?p, rdfs:domain, ?c)
  | T(?x, ?p, ?y)
  c3 [then]: T(?x, rdf:type, ?c)
  sha256: 6aacc9acf0c72faadf78acafbda44bd448a44855fae73d06215a10fd8ab34026
  -/
  t5_r3 : Rules.prpDom.Holds M
  /--
  pin: profiles t5_r4
  source: https://www.w3.org/TR/owl2-profiles/#prp-rng
  table: Table 5. The Semantics of Axioms about Properties
  row: 4
  c1: prp-rng
  c2 [If]: T(?p, rdfs:range, ?c)
  | T(?x, ?p, ?y)
  c3 [then]: T(?y, rdf:type, ?c)
  sha256: 5d810c75f782aaf2a5e5287c2ff6d60ba8244d8caa5a5f59a225669d270fa356
  -/
  t5_r4 : Rules.prpRng.Holds M
  /--
  pin: profiles t5_r5
  source: https://www.w3.org/TR/owl2-profiles/#prp-fp
  table: Table 5. The Semantics of Axioms about Properties
  row: 5
  c1: prp-fp
  c2 [If]: T(?p, rdf:type, owl:FunctionalProperty)
  | T(?x, ?p, ?y_{1})
  | T(?x, ?p, ?y_{2})
  c3 [then]: T(?y_{1}, owl:sameAs, ?y_{2})
  sha256: abc38fc20c0408cc7cb93f0ec3707eff1deb2ec281cb0809b4e50e438d0c24ac
  -/
  t5_r5 : Rules.prpFp.Holds M
  /--
  pin: profiles t5_r6
  source: https://www.w3.org/TR/owl2-profiles/#prp-ifp
  table: Table 5. The Semantics of Axioms about Properties
  row: 6
  c1: prp-ifp
  c2 [If]: T(?p, rdf:type, owl:InverseFunctionalProperty)
  | T(?x_{1}, ?p, ?y)
  | T(?x_{2}, ?p, ?y)
  c3 [then]: T(?x_{1}, owl:sameAs, ?x_{2})
  sha256: 304bcddd8f9152679f8f80018f5a26a6e75463c4a1fced10a4231d7c608fdef3
  -/
  t5_r6 : Rules.prpIfp.Holds M
  /--
  pin: profiles t5_r7
  source: https://www.w3.org/TR/owl2-profiles/#prp-irp
  table: Table 5. The Semantics of Axioms about Properties
  row: 7
  c1: prp-irp
  c2 [If]: T(?p, rdf:type, owl:IrreflexiveProperty)
  | T(?x, ?p, ?x)
  c3 [then]: false
  sha256: 24ebee407ef99e1bd6af9e1d4c04f904a9b42fe33a7b747f5d6e4f182a04121b
  -/
  t5_r7 : Rules.prpIrp.Holds M
  /--
  pin: profiles t5_r8
  source: https://www.w3.org/TR/owl2-profiles/#prp-symp
  table: Table 5. The Semantics of Axioms about Properties
  row: 8
  c1: prp-symp
  c2 [If]: T(?p, rdf:type, owl:SymmetricProperty)
  | T(?x, ?p, ?y)
  c3 [then]: T(?y, ?p, ?x)
  sha256: 3f2385f9b4ec97cf540a802c52f44c96ae98f40d6720e66b8e35ca0bbbd02209
  -/
  t5_r8 : Rules.prpSymp.Holds M
  /--
  pin: profiles t5_r9
  source: https://www.w3.org/TR/owl2-profiles/#prp-asyp
  table: Table 5. The Semantics of Axioms about Properties
  row: 9
  c1: prp-asyp
  c2 [If]: T(?p, rdf:type, owl:AsymmetricProperty)
  | T(?x, ?p, ?y)
  | T(?y, ?p, ?x)
  c3 [then]: false
  sha256: dad7af7faf8d2d4a4fbc7706021b5a2f168241ab139139374e974ae70b9a27f8
  -/
  t5_r9 : Rules.prpAsyp.Holds M
  /--
  pin: profiles t5_r10
  source: https://www.w3.org/TR/owl2-profiles/#prp-trp
  table: Table 5. The Semantics of Axioms about Properties
  row: 10
  c1: prp-trp
  c2 [If]: T(?p, rdf:type, owl:TransitiveProperty)
  | T(?x, ?p, ?y)
  | T(?y, ?p, ?z)
  c3 [then]: T(?x, ?p, ?z)
  sha256: 83506b1f0790d93ef75e609d3c5c225291d2040c510d9337737f390821ceaba7
  -/
  t5_r10 : Rules.prpTrp.Holds M
  /--
  pin: profiles t5_r11
  source: https://www.w3.org/TR/owl2-profiles/#prp-spo1
  table: Table 5. The Semantics of Axioms about Properties
  row: 11
  c1: prp-spo1
  c2 [If]: T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  | T(?x, ?p_{1}, ?y)
  c3 [then]: T(?x, ?p_{2}, ?y)
  sha256: 18c1232015881879b2e71598e8fedb2b85d5926f41712514bdcad4b393907def
  -/
  t5_r11 : Rules.prpSpo1.Holds M
  /--
  pin: profiles t5_r12
  source: https://www.w3.org/TR/owl2-profiles/#prp-spo2
  table: Table 5. The Semantics of Axioms about Properties
  row: 12
  c1: prp-spo2
  c2 [If]: T(?p, owl:propertyChainAxiom, ?x)
  | LIST[?x, ?p_{1}, ..., ?p_{n}]
  | T(?u_{1}, ?p_{1}, ?u_{2})
  | T(?u_{2}, ?p_{2}, ?u_{3})
  | ...
  | T(?u_{n}, ?p_{n}, ?u_{n+1})
  c3 [then]: T(?u_{1}, ?p, ?u_{n+1})
  sha256: cf69808e59488df708f7f4d1b0599fb9ad37d907956ad73a8cc47e99ff075704
  -/
  t5_r12 : ∀ n, 1 ≤ n → (Rules.prpSpo2 n).Holds M
  /--
  pin: profiles t5_r13
  source: https://www.w3.org/TR/owl2-profiles/#prp-eqp1
  table: Table 5. The Semantics of Axioms about Properties
  row: 13
  c1: prp-eqp1
  c2 [If]: T(?p_{1}, owl:equivalentProperty, ?p_{2})
  | T(?x, ?p_{1}, ?y)
  c3 [then]: T(?x, ?p_{2}, ?y)
  sha256: b85ee17ff220e580282cbc2012b1832855ec7b82eedd44c3037f3146b22714ed
  -/
  t5_r13 : Rules.prpEqp1.Holds M
  /--
  pin: profiles t5_r14
  source: https://www.w3.org/TR/owl2-profiles/#prp-eqp2
  table: Table 5. The Semantics of Axioms about Properties
  row: 14
  c1: prp-eqp2
  c2 [If]: T(?p_{1}, owl:equivalentProperty, ?p_{2})
  | T(?x, ?p_{2}, ?y)
  c3 [then]: T(?x, ?p_{1}, ?y)
  sha256: 4608c790790fc99803464df046c8030039181e48e9f439be6227f63ad9e33bef
  -/
  t5_r14 : Rules.prpEqp2.Holds M
  /--
  pin: profiles t5_r15
  source: https://www.w3.org/TR/owl2-profiles/#prp-pdw
  table: Table 5. The Semantics of Axioms about Properties
  row: 15
  c1: prp-pdw
  c2 [If]: T(?p_{1}, owl:propertyDisjointWith, ?p_{2})
  | T(?x, ?p_{1}, ?y)
  | T(?x, ?p_{2}, ?y)
  c3 [then]: false
  sha256: 598fd4ca6138985adccf42e5b7f8b066271ae48c88271c103449561de904a721
  -/
  t5_r15 : Rules.prpPdw.Holds M
  /--
  pin: profiles t5_r16
  source: https://www.w3.org/TR/owl2-profiles/#prp-adp
  table: Table 5. The Semantics of Axioms about Properties
  row: 16
  c1: prp-adp
  c2 [If]: T(?x, rdf:type, owl:AllDisjointProperties)
  | T(?x, owl:members, ?y)
  | LIST[?y, ?p_{1}, ..., ?p_{n}]
  | T(?u, ?p_{i}, ?v)
  | T(?u, ?p_{j}, ?v)
  c3 [then]: false
  c4: for each 1 ≤ i < j ≤ n
  sha256: d74429c16c5cfcce4bb6ecad486a438dc00b3991a13dcb4b4409a71d18e933b0
  -/
  t5_r16 : ∀ n i j, 1 ≤ i → i < j → j ≤ n → (Rules.prpAdp n i j).Holds M
  /--
  pin: profiles t5_r17
  source: https://www.w3.org/TR/owl2-profiles/#prp-inv1
  table: Table 5. The Semantics of Axioms about Properties
  row: 17
  c1: prp-inv1
  c2 [If]: T(?p_{1}, owl:inverseOf, ?p_{2})
  | T(?x, ?p_{1}, ?y)
  c3 [then]: T(?y, ?p_{2}, ?x)
  sha256: f917538a2b97e990c1373b3a81dd9a693bb9e07ba583d0407893e0fe1101f084
  -/
  t5_r17 : Rules.prpInv1.Holds M
  /--
  pin: profiles t5_r18
  source: https://www.w3.org/TR/owl2-profiles/#prp-inv2
  table: Table 5. The Semantics of Axioms about Properties
  row: 18
  c1: prp-inv2
  c2 [If]: T(?p_{1}, owl:inverseOf, ?p_{2})
  | T(?x, ?p_{2}, ?y)
  c3 [then]: T(?y, ?p_{1}, ?x)
  sha256: e55e1e88087424498590e2c3c71deaad5f38416df9d70fa9cdbb46e617714f20
  -/
  t5_r18 : Rules.prpInv2.Holds M
  /--
  pin: profiles t5_r19
  source: https://www.w3.org/TR/owl2-profiles/#prp-key
  table: Table 5. The Semantics of Axioms about Properties
  row: 19
  c1: prp-key
  c2 [If]: T(?c, owl:hasKey, ?u)
  | LIST[?u, ?p_{1}, ..., ?p_{n}]
  | T(?x, rdf:type, ?c)
  | T(?x, ?p_{1}, ?z_{1})
  | ...
  | T(?x, ?p_{n}, ?z_{n})
  | T(?y, rdf:type, ?c)
  | T(?y, ?p_{1}, ?z_{1})
  | ...
  | T(?y, ?p_{n}, ?z_{n})
  c3 [then]: T(?x, owl:sameAs, ?y)
  sha256: 8e9edbe4fc798453ab560c80a2029bdd9cc63077d7f46cb2aae775e6a1c8598a
  -/
  t5_r19 : ∀ n, 1 ≤ n → (Rules.prpKey n).Holds M
  /--
  pin: profiles t5_r20
  source: https://www.w3.org/TR/owl2-profiles/#prp-npa1
  table: Table 5. The Semantics of Axioms about Properties
  row: 20
  c1: prp-npa1
  c2 [If]: T(?x, owl:sourceIndividual, ?i_{1})
  | T(?x, owl:assertionProperty, ?p)
  | T(?x, owl:targetIndividual, ?i_{2})
  | T(?i_{1}, ?p, ?i_{2})
  c3 [then]: false
  sha256: 8db87a1cba7f7f05859e22333995f49dcd4f7fe23ac50807842706a8c69131a5
  -/
  t5_r20 : Rules.prpNpa1.Holds M
  /--
  pin: profiles t5_r21
  source: https://www.w3.org/TR/owl2-profiles/#prp-npa2
  table: Table 5. The Semantics of Axioms about Properties
  row: 21
  c1: prp-npa2
  c2 [If]: T(?x, owl:sourceIndividual, ?i)
  | T(?x, owl:assertionProperty, ?p)
  | T(?x, owl:targetValue, ?lt)
  | T(?i, ?p, ?lt)
  c3 [then]: false
  sha256: 309f8a6235d95f49d99110239f231475c8c9d574f7c7855139b59d674b95b8af
  -/
  t5_r21 : Rules.prpNpa2.Holds M

/--
OWL 2 Web Ontology Language Profiles (Second Edition), Table 6. The Semantics of Classes
source: https://www.w3.org/TR/owl2-profiles/
section: 4.3 Reasoning in OWL 2 RL and RDF Graphs using Rules
informative: no
table-html-sha256: 8319e1106a15c182569ab5138a85c23082796af37a75c3576b7dc8f1dabf63b2
pins: 19
-/
structure T6 (M : Structure) : Prop where
  /--
  pin: profiles t6_r2
  source: https://www.w3.org/TR/owl2-profiles/#cls-thing
  table: Table 6. The Semantics of Classes
  row: 2
  c1: cls-thing
  c2 [If]:
  c3 [then]: T(owl:Thing, rdf:type, owl:Class)
  sha256: f24ed613e7ed6e00b8770268a7ae62f1a6ee7ac306546fc2064a9f4d19c1492e
  -/
  t6_r2 : Rules.clsThing.Holds M
  /--
  pin: profiles t6_r3
  source: https://www.w3.org/TR/owl2-profiles/#cls-nothing1
  table: Table 6. The Semantics of Classes
  row: 3
  c1: cls-nothing1
  c2 [If]:
  c3 [then]: T(owl:Nothing, rdf:type, owl:Class)
  sha256: 9302af416679d97a71562f002f8a89968a59e1d53fb8c0167908996415aabc11
  -/
  t6_r3 : Rules.clsNothing1.Holds M
  /--
  pin: profiles t6_r4
  source: https://www.w3.org/TR/owl2-profiles/#cls-nothing2
  table: Table 6. The Semantics of Classes
  row: 4
  c1: cls-nothing2
  c2 [If]: T(?x, rdf:type, owl:Nothing)
  c3 [then]: false
  sha256: d14f3a67f0d9278bbd9c5b2762f9a0f4b9c357abb3f6ee4fc5b002f00b9e42a3
  -/
  t6_r4 : Rules.clsNothing2.Holds M
  /--
  pin: profiles t6_r5
  source: https://www.w3.org/TR/owl2-profiles/#cls-int1
  table: Table 6. The Semantics of Classes
  row: 5
  c1: cls-int1
  c2 [If]: T(?c, owl:intersectionOf, ?x)
  | LIST[?x, ?c_{1}, ..., ?c_{n}]
  | T(?y, rdf:type, ?c_{1})
  | T(?y, rdf:type, ?c_{2})
  | ...
  | T(?y, rdf:type, ?c_{n})
  c3 [then]: T(?y, rdf:type, ?c)
  sha256: 23fb7c34ecc01f4b23eae56b0979eb906d741de409f14a621fa4379797fd4f31
  -/
  t6_r5 : ∀ n, 1 ≤ n → (Rules.clsInt1 n).Holds M
  /--
  pin: profiles t6_r6
  source: https://www.w3.org/TR/owl2-profiles/#cls-int2
  table: Table 6. The Semantics of Classes
  row: 6
  c1: cls-int2
  c2 [If]: T(?c, owl:intersectionOf, ?x)
  | LIST[?x, ?c_{1}, ..., ?c_{n}]
  | T(?y, rdf:type, ?c)
  c3 [then]: T(?y, rdf:type, ?c_{1})
  | T(?y, rdf:type, ?c_{2})
  | ...
  | T(?y, rdf:type, ?c_{n})
  sha256: 1c0f3431a080d7dc0674b57bf3422b5892a7850f15ade20495ccbfbbdafa9024
  -/
  t6_r6 : ∀ n, 1 ≤ n → (Rules.clsInt2 n).Holds M
  /--
  pin: profiles t6_r7
  source: https://www.w3.org/TR/owl2-profiles/#cls-uni
  table: Table 6. The Semantics of Classes
  row: 7
  c1: cls-uni
  c2 [If]: T(?c, owl:unionOf, ?x)
  | LIST[?x, ?c_{1}, ..., ?c_{n}]
  | T(?y, rdf:type, ?c_{i})
  c3 [then]: T(?y, rdf:type, ?c)
  c4: for each 1 ≤ i ≤ n
  sha256: 52cd9672d226dff27c317fd8b9ead7a4d9035477b613edaf393694f4a9d0bee7
  -/
  t6_r7 : ∀ n i, 1 ≤ i → i ≤ n → (Rules.clsUni n i).Holds M
  /--
  pin: profiles t6_r8
  source: https://www.w3.org/TR/owl2-profiles/#cls-com
  table: Table 6. The Semantics of Classes
  row: 8
  c1: cls-com
  c2 [If]: T(?c_{1}, owl:complementOf, ?c_{2})
  | T(?x, rdf:type, ?c_{1})
  | T(?x, rdf:type, ?c_{2})
  c3 [then]: false
  sha256: 8e6f08575540c1bc642bd2deb7aa8ecd6ad94d70de0ca46ff99c1a557897f7d7
  -/
  t6_r8 : Rules.clsCom.Holds M
  /--
  pin: profiles t6_r9
  source: https://www.w3.org/TR/owl2-profiles/#cls-svf1
  table: Table 6. The Semantics of Classes
  row: 9
  c1: cls-svf1
  c2 [If]: T(?x, owl:someValuesFrom, ?y)
  | T(?x, owl:onProperty, ?p)
  | T(?u, ?p, ?v)
  | T(?v, rdf:type, ?y)
  c3 [then]: T(?u, rdf:type, ?x)
  sha256: a135843ec3e2b9af271fa8d894d1ae99c9c162448be78b79b8a55094d24e085f
  -/
  t6_r9 : Rules.clsSvf1.Holds M
  /--
  pin: profiles t6_r10
  source: https://www.w3.org/TR/owl2-profiles/#cls-svf2
  table: Table 6. The Semantics of Classes
  row: 10
  c1: cls-svf2
  c2 [If]: T(?x, owl:someValuesFrom, owl:Thing)
  | T(?x, owl:onProperty, ?p)
  | T(?u, ?p, ?v)
  c3 [then]: T(?u, rdf:type, ?x)
  sha256: 71c449bb78091087ddce7eb10fbb8848ae0495a248a0de91e93fe3aec95e2b5f
  -/
  t6_r10 : Rules.clsSvf2.Holds M
  /--
  pin: profiles t6_r11
  source: https://www.w3.org/TR/owl2-profiles/#cls-avf
  table: Table 6. The Semantics of Classes
  row: 11
  c1: cls-avf
  c2 [If]: T(?x, owl:allValuesFrom, ?y)
  | T(?x, owl:onProperty, ?p)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?v)
  c3 [then]: T(?v, rdf:type, ?y)
  sha256: 05c74dbc70931bca93b1f246b525145c6a78b50426485c316a4df49689e1b986
  -/
  t6_r11 : Rules.clsAvf.Holds M
  /--
  pin: profiles t6_r12
  source: https://www.w3.org/TR/owl2-profiles/#cls-hv1
  table: Table 6. The Semantics of Classes
  row: 12
  c1: cls-hv1
  c2 [If]: T(?x, owl:hasValue, ?y)
  | T(?x, owl:onProperty, ?p)
  | T(?u, rdf:type, ?x)
  c3 [then]: T(?u, ?p, ?y)
  sha256: 88d21bf96adb0e8a85caffeb3ae9a751f9c7a2d7b93d174a2822b3219db78ab4
  -/
  t6_r12 : Rules.clsHv1.Holds M
  /--
  pin: profiles t6_r13
  source: https://www.w3.org/TR/owl2-profiles/#cls-hv2
  table: Table 6. The Semantics of Classes
  row: 13
  c1: cls-hv2
  c2 [If]: T(?x, owl:hasValue, ?y)
  | T(?x, owl:onProperty, ?p)
  | T(?u, ?p, ?y)
  c3 [then]: T(?u, rdf:type, ?x)
  sha256: a3e2c49a7645483632de24b25e30068fbf2899b1fe59ca4b479cc95a56ed80e8
  -/
  t6_r13 : Rules.clsHv2.Holds M
  /--
  pin: profiles t6_r14
  source: https://www.w3.org/TR/owl2-profiles/#cls-maxc1
  table: Table 6. The Semantics of Classes
  row: 14
  c1: cls-maxc1
  c2 [If]: T(?x, owl:maxCardinality, "0"^^xsd:nonNegativeInteger)
  | T(?x, owl:onProperty, ?p)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?y)
  c3 [then]: false
  sha256: c85bcfbf330d175035443f86410fa59fb47a5e6ed54d8ba88e27b05b672c4501
  -/
  t6_r14 : Rules.clsMaxc1.Holds M
  /--
  pin: profiles t6_r15
  source: https://www.w3.org/TR/owl2-profiles/#cls-maxc2
  table: Table 6. The Semantics of Classes
  row: 15
  c1: cls-maxc2
  c2 [If]: T(?x, owl:maxCardinality, "1"^^xsd:nonNegativeInteger)
  | T(?x, owl:onProperty, ?p)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?y_{1})
  | T(?u, ?p, ?y_{2})
  c3 [then]: T(?y_{1}, owl:sameAs, ?y_{2})
  sha256: c9aaa43a8ebaf05ae378059d3110181d8ea654e82bac6568127eefb45f2dbe29
  -/
  t6_r15 : Rules.clsMaxc2.Holds M
  /--
  pin: profiles t6_r16
  source: https://www.w3.org/TR/owl2-profiles/#cls-maxqc1
  table: Table 6. The Semantics of Classes
  row: 16
  c1: cls-maxqc1
  c2 [If]: T(?x, owl:maxQualifiedCardinality, "0"^^xsd:nonNegativeInteger)
  | T(?x, owl:onProperty, ?p)
  | T(?x, owl:onClass, ?c)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?y)
  | T(?y, rdf:type, ?c)
  c3 [then]: false
  sha256: b91ef931fb1dbee73999ba04507daeda31e9889286f283ffdb70c42536d90aa5
  -/
  t6_r16 : Rules.clsMaxqc1.Holds M
  /--
  pin: profiles t6_r17
  source: https://www.w3.org/TR/owl2-profiles/#cls-maxqc2
  table: Table 6. The Semantics of Classes
  row: 17
  c1: cls-maxqc2
  c2 [If]: T(?x, owl:maxQualifiedCardinality, "0"^^xsd:nonNegativeInteger)
  | T(?x, owl:onProperty, ?p)
  | T(?x, owl:onClass, owl:Thing)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?y)
  c3 [then]: false
  sha256: b806d0ae7446a9a1173b18878d8a88e1f4055744865405d01e823276325a4dc1
  -/
  t6_r17 : Rules.clsMaxqc2.Holds M
  /--
  pin: profiles t6_r18
  source: https://www.w3.org/TR/owl2-profiles/#cls-maxqc3
  table: Table 6. The Semantics of Classes
  row: 18
  c1: cls-maxqc3
  c2 [If]: T(?x, owl:maxQualifiedCardinality, "1"^^xsd:nonNegativeInteger)
  | T(?x, owl:onProperty, ?p)
  | T(?x, owl:onClass, ?c)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?y_{1})
  | T(?y_{1}, rdf:type, ?c)
  | T(?u, ?p, ?y_{2})
  | T(?y_{2}, rdf:type, ?c)
  c3 [then]: T(?y_{1}, owl:sameAs, ?y_{2})
  sha256: e7d924c7df22961c6bdbf9c86b613665a20b36be342dd008491778a3d700ff1f
  -/
  t6_r18 : Rules.clsMaxqc3.Holds M
  /--
  pin: profiles t6_r19
  source: https://www.w3.org/TR/owl2-profiles/#cls-maxqc4
  table: Table 6. The Semantics of Classes
  row: 19
  c1: cls-maxqc4
  c2 [If]: T(?x, owl:maxQualifiedCardinality, "1"^^xsd:nonNegativeInteger)
  | T(?x, owl:onProperty, ?p)
  | T(?x, owl:onClass, owl:Thing)
  | T(?u, rdf:type, ?x)
  | T(?u, ?p, ?y_{1})
  | T(?u, ?p, ?y_{2})
  c3 [then]: T(?y_{1}, owl:sameAs, ?y_{2})
  sha256: a14234d9e6728608889164bc22b0ecaa875ab066a697179f4fc58c525068ce70
  -/
  t6_r19 : Rules.clsMaxqc4.Holds M
  /--
  pin: profiles t6_r20
  source: https://www.w3.org/TR/owl2-profiles/#cls-oo
  table: Table 6. The Semantics of Classes
  row: 20
  c1: cls-oo
  c2 [If]: T(?c, owl:oneOf, ?x)
  | LIST[?x, ?y_{1}, ..., ?y_{n}]
  c3 [then]: T(?y_{1}, rdf:type, ?c)
  | ...
  | T(?y_{n}, rdf:type, ?c)
  sha256: 9b07b6d0f2c44920e8213943bd2cab7331e20117ecf8007f2cde512b981c724f
  -/
  t6_r20 : ∀ n, 1 ≤ n → (Rules.clsOo n).Holds M

/--
OWL 2 Web Ontology Language Profiles (Second Edition), Table 7. The Semantics of Class Axioms
source: https://www.w3.org/TR/owl2-profiles/
section: 4.3 Reasoning in OWL 2 RL and RDF Graphs using Rules
informative: no
table-html-sha256: a26e458f5d4c8ee5bc797105046f21fb7813a4b3caa94e29b515ae8233c8a475
pins: 5
-/
structure T7 (M : Structure) : Prop where
  /--
  pin: profiles t7_r2
  source: https://www.w3.org/TR/owl2-profiles/#cax-sco
  table: Table 7. The Semantics of Class Axioms
  row: 2
  c1: cax-sco
  c2 [If]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  | T(?x, rdf:type, ?c_{1})
  c3 [then]: T(?x, rdf:type, ?c_{2})
  sha256: 4f3392adcb617f809f7f8fec650e1debb739c75941cb6708675cec0d7603d44b
  -/
  t7_r2 : Rules.caxSco.Holds M
  /--
  pin: profiles t7_r3
  source: https://www.w3.org/TR/owl2-profiles/#cax-eqc1
  table: Table 7. The Semantics of Class Axioms
  row: 3
  c1: cax-eqc1
  c2 [If]: T(?c_{1}, owl:equivalentClass, ?c_{2})
  | T(?x, rdf:type, ?c_{1})
  c3 [then]: T(?x, rdf:type, ?c_{2})
  sha256: 803a04bbf59b24438c23c204942217bf0ca9965cfd06e99a45e8115af5cab3bf
  -/
  t7_r3 : Rules.caxEqc1.Holds M
  /--
  pin: profiles t7_r4
  source: https://www.w3.org/TR/owl2-profiles/#cax-eqc2
  table: Table 7. The Semantics of Class Axioms
  row: 4
  c1: cax-eqc2
  c2 [If]: T(?c_{1}, owl:equivalentClass, ?c_{2})
  | T(?x, rdf:type, ?c_{2})
  c3 [then]: T(?x, rdf:type, ?c_{1})
  sha256: e6787b9658e98d10e9a58e8597a943428b76f567fc201b47daef2e256ded908f
  -/
  t7_r4 : Rules.caxEqc2.Holds M
  /--
  pin: profiles t7_r5
  source: https://www.w3.org/TR/owl2-profiles/#cax-dw
  table: Table 7. The Semantics of Class Axioms
  row: 5
  c1: cax-dw
  c2 [If]: T(?c_{1}, owl:disjointWith, ?c_{2})
  | T(?x, rdf:type, ?c_{1})
  | T(?x, rdf:type, ?c_{2})
  c3 [then]: false
  sha256: 5fa869ca2d012d58ec1c89ad343fcfcdc2fd7e7f3ca2f25df8241d6b380c06ec
  -/
  t7_r5 : Rules.caxDw.Holds M
  /--
  pin: profiles t7_r6
  source: https://www.w3.org/TR/owl2-profiles/#cax-adc
  table: Table 7. The Semantics of Class Axioms
  row: 6
  c1: cax-adc
  c2 [If]: T(?x, rdf:type, owl:AllDisjointClasses)
  | T(?x, owl:members, ?y)
  | LIST[?y, ?c_{1}, ..., ?c_{n}]
  | T(?z, rdf:type, ?c_{i})
  | T(?z, rdf:type, ?c_{j})
  c3 [then]: false
  c4: for each 1 ≤ i < j ≤ n
  sha256: 28af4826bd609b96a596ee960d045bab4d04691e9df8a49426685964d6bf9f98
  -/
  t7_r6 : ∀ n i j, 1 ≤ i → i < j → j ≤ n → (Rules.caxAdc n i j).Holds M

/--
OWL 2 Web Ontology Language Profiles (Second Edition), Table 8. The Semantics of Datatypes
source: https://www.w3.org/TR/owl2-profiles/
section: 4.3 Reasoning in OWL 2 RL and RDF Graphs using Rules
informative: no
table-html-sha256: 2432f4e23f886b9960ea8183590a00502a67821f736bfcb40699b54db581ff03
pins: 5
-/
structure T8 (D : DatatypeMap) (M : Structure) : Prop where
  /--
  pin: profiles t8_r2
  source: https://www.w3.org/TR/owl2-profiles/#dt-type1
  table: Table 8. The Semantics of Datatypes
  row: 2
  c1: dt-type1
  c2 [If]:
  c3 [then]: T(dt, rdf:type, rdfs:Datatype)
  c4: for each datatype dt supported in OWL 2 RL
  sha256: ebb73d1cac6312343570d77f539162caf6e507b7f0874d00cdb5191bf1a2a5b5
  -/
  t8_r2 : ∀ dt ∈ rlDatatypes, (Rules.dtType1 dt).Holds M
  /--
  pin: profiles t8_r3
  source: https://www.w3.org/TR/owl2-profiles/#dt-type2
  table: Table 8. The Semantics of Datatypes
  row: 3
  c1: dt-type2
  c2 [If]:
  c3 [then]: T(lt, rdf:type, dt)
  c4: for each literal lt and each datatype dt supported in OWL 2 RL
  | such that the data value of lt is contained in the value space of dt
  sha256: 718f87e0f33badfcac38790c2eab70fdd7c170371b6b828429d9639d99cda8b4
  -/
  t8_r3 : ∀ lt dt v, dt ∈ rlDatatypes → D.value lt = some v → D.InValueSpace dt v →
    (Rules.dtType2 lt dt).Holds M
  /--
  pin: profiles t8_r4
  source: https://www.w3.org/TR/owl2-profiles/#dt-eq
  table: Table 8. The Semantics of Datatypes
  row: 4
  c1: dt-eq
  c2 [If]:
  c3 [then]: T(lt_{1}, owl:sameAs, lt_{2})
  c4: for all literals lt_{1} and lt_{2} with the same data value
  sha256: 8a01bec97e286bf7c900adc45db5198f7f8df066ab54b839af70df96810df075
  -/
  t8_r4 : ∀ lt₁ lt₂ v, D.value lt₁ = some v → D.value lt₂ = some v → (Rules.dtEq lt₁ lt₂).Holds M
  /--
  pin: profiles t8_r5
  source: https://www.w3.org/TR/owl2-profiles/#dt-diff
  table: Table 8. The Semantics of Datatypes
  row: 5
  c1: dt-diff
  c2 [If]:
  c3 [then]: T(lt_{1}, owl:differentFrom, lt_{2})
  c4: for all literals lt_{1} and lt_{2} with different data values
  sha256: c79ef80e9812bd30a0639bb634cc4e09480bdc59e92f3ee754da623aca92d859
  -/
  t8_r5 : ∀ lt₁ lt₂ v₁ v₂, D.value lt₁ = some v₁ → D.value lt₂ = some v₂ → v₁ ≠ v₂ →
    (Rules.dtDiff lt₁ lt₂).Holds M
  /--
  pin: profiles t8_r6
  source: https://www.w3.org/TR/owl2-profiles/#dt-not-type
  table: Table 8. The Semantics of Datatypes
  row: 6
  c1: dt-not-type
  c2 [If]: T(lt, rdf:type, dt)
  c3 [then]: false
  c4: for each literal lt and each datatype dt supported in OWL 2 RL
  | such that the data value of lt is not contained in the value space of dt
  sha256: 874b5dad3633030cb9d0fb4b980f52cd62a44a5bf3dc0c07aeb71bf6080713b2
  -/
  t8_r6 : ∀ lt dt v, dt ∈ rlDatatypes → D.value lt = some v → D.NotInValueSpace dt v →
    (Rules.dtNotType lt dt).Holds M

/--
OWL 2 Web Ontology Language Profiles (Second Edition), Table 9. The Semantics of Schema Vocabulary
source: https://www.w3.org/TR/owl2-profiles/
section: 4.3 Reasoning in OWL 2 RL and RDF Graphs using Rules
informative: no
table-html-sha256: e1aeedcaa43bce69c1d2f42ba7734129013a01c12ae670ba2609c5c39b223e04
pins: 20
-/
structure T9 (M : Structure) : Prop where
  /--
  pin: profiles t9_r2
  source: https://www.w3.org/TR/owl2-profiles/#scm-cls
  table: Table 9. The Semantics of Schema Vocabulary
  row: 2
  c1: scm-cls
  c2 [If]: T(?c, rdf:type, owl:Class)
  c3 [then]: T(?c, rdfs:subClassOf, ?c)
  | T(?c, owl:equivalentClass, ?c)
  | T(?c, rdfs:subClassOf, owl:Thing)
  | T(owl:Nothing, rdfs:subClassOf, ?c)
  sha256: addb9c789630a38d050b236fd8bf2c92674ff76ebfc40a852f1c15c28bd79399
  -/
  t9_r2 : Rules.scmCls.Holds M
  /--
  pin: profiles t9_r3
  source: https://www.w3.org/TR/owl2-profiles/#scm-sco
  table: Table 9. The Semantics of Schema Vocabulary
  row: 3
  c1: scm-sco
  c2 [If]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  | T(?c_{2}, rdfs:subClassOf, ?c_{3})
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c_{3})
  sha256: c0724eac54834966605d0aaa687fce20d1ff875d81988f3cef33f8c26248ba97
  -/
  t9_r3 : Rules.scmSco.Holds M
  /--
  pin: profiles t9_r4
  source: https://www.w3.org/TR/owl2-profiles/#scm-eqc1
  table: Table 9. The Semantics of Schema Vocabulary
  row: 4
  c1: scm-eqc1
  c2 [If]: T(?c_{1}, owl:equivalentClass, ?c_{2})
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  | T(?c_{2}, rdfs:subClassOf, ?c_{1})
  sha256: 0465a90d78c2725d8cefb425225491ef3a785ac9c3df4d713e60335246cc0c5f
  -/
  t9_r4 : Rules.scmEqc1.Holds M
  /--
  pin: profiles t9_r5
  source: https://www.w3.org/TR/owl2-profiles/#scm-eqc2
  table: Table 9. The Semantics of Schema Vocabulary
  row: 5
  c1: scm-eqc2
  c2 [If]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  | T(?c_{2}, rdfs:subClassOf, ?c_{1})
  c3 [then]: T(?c_{1}, owl:equivalentClass, ?c_{2})
  sha256: 1a53518ee71cd4e0c9f2dbd63fd300f8dc82aca60bd144ff284ab156b39f1214
  -/
  t9_r5 : Rules.scmEqc2.Holds M
  /--
  pin: profiles t9_r6
  source: https://www.w3.org/TR/owl2-profiles/#scm-op
  table: Table 9. The Semantics of Schema Vocabulary
  row: 6
  c1: scm-op
  c2 [If]: T(?p, rdf:type, owl:ObjectProperty)
  c3 [then]: T(?p, rdfs:subPropertyOf, ?p)
  | T(?p, owl:equivalentProperty, ?p)
  sha256: 9c5fc31d141464fb016a0ed76af45332bc8871b1e795828ac2cf8bd6a2e851e9
  -/
  t9_r6 : Rules.scmOp.Holds M
  /--
  pin: profiles t9_r7
  source: https://www.w3.org/TR/owl2-profiles/#scm-dp
  table: Table 9. The Semantics of Schema Vocabulary
  row: 7
  c1: scm-dp
  c2 [If]: T(?p, rdf:type, owl:DatatypeProperty)
  c3 [then]: T(?p, rdfs:subPropertyOf, ?p)
  | T(?p, owl:equivalentProperty, ?p)
  sha256: c384eb7335eba9da56df42bfdf394e4d24a2f0920ab2f3923353719223a0219a
  -/
  t9_r7 : Rules.scmDp.Holds M
  /--
  pin: profiles t9_r8
  source: https://www.w3.org/TR/owl2-profiles/#scm-spo
  table: Table 9. The Semantics of Schema Vocabulary
  row: 8
  c1: scm-spo
  c2 [If]: T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  | T(?p_{2}, rdfs:subPropertyOf, ?p_{3})
  c3 [then]: T(?p_{1}, rdfs:subPropertyOf, ?p_{3})
  sha256: 6debd256fb7ce4f5d55d9139660a8077f932d8b4452d99608475f37373bbc21a
  -/
  t9_r8 : Rules.scmSpo.Holds M
  /--
  pin: profiles t9_r9
  source: https://www.w3.org/TR/owl2-profiles/#scm-eqp1
  table: Table 9. The Semantics of Schema Vocabulary
  row: 9
  c1: scm-eqp1
  c2 [If]: T(?p_{1}, owl:equivalentProperty, ?p_{2})
  c3 [then]: T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  | T(?p_{2}, rdfs:subPropertyOf, ?p_{1})
  sha256: 1ddecde9871123b704d0e19c390caa0b9c2a67b5c1d2a22b69c2b0bfd244d852
  -/
  t9_r9 : Rules.scmEqp1.Holds M
  /--
  pin: profiles t9_r10
  source: https://www.w3.org/TR/owl2-profiles/#scm-eqp2
  table: Table 9. The Semantics of Schema Vocabulary
  row: 10
  c1: scm-eqp2
  c2 [If]: T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  | T(?p_{2}, rdfs:subPropertyOf, ?p_{1})
  c3 [then]: T(?p_{1}, owl:equivalentProperty, ?p_{2})
  sha256: 1ea93732bedcca293573e6ee7daa7ea00cf727b68612ed737046df709f245153
  -/
  t9_r10 : Rules.scmEqp2.Holds M
  /--
  pin: profiles t9_r11
  source: https://www.w3.org/TR/owl2-profiles/#scm-dom1
  table: Table 9. The Semantics of Schema Vocabulary
  row: 11
  c1: scm-dom1
  c2 [If]: T(?p, rdfs:domain, ?c_{1})
  | T(?c_{1}, rdfs:subClassOf, ?c_{2})
  c3 [then]: T(?p, rdfs:domain, ?c_{2})
  sha256: bcb9b10b38ae7c21749f660c96576e375546871717602c9821de455af655afa4
  -/
  t9_r11 : Rules.scmDom1.Holds M
  /--
  pin: profiles t9_r12
  source: https://www.w3.org/TR/owl2-profiles/#scm-dom2
  table: Table 9. The Semantics of Schema Vocabulary
  row: 12
  c1: scm-dom2
  c2 [If]: T(?p_{2}, rdfs:domain, ?c)
  | T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  c3 [then]: T(?p_{1}, rdfs:domain, ?c)
  sha256: 45daee4b3e2b399e0b02aa5336bdf899383e04a5869bdabc750b91456ef4f609
  -/
  t9_r12 : Rules.scmDom2.Holds M
  /--
  pin: profiles t9_r13
  source: https://www.w3.org/TR/owl2-profiles/#scm-rng1
  table: Table 9. The Semantics of Schema Vocabulary
  row: 13
  c1: scm-rng1
  c2 [If]: T(?p, rdfs:range, ?c_{1})
  | T(?c_{1}, rdfs:subClassOf, ?c_{2})
  c3 [then]: T(?p, rdfs:range, ?c_{2})
  sha256: a528bbeef86543419f437ceeba3fdd2ebb16afe53e382afc297436f53b39dcb4
  -/
  t9_r13 : Rules.scmRng1.Holds M
  /--
  pin: profiles t9_r14
  source: https://www.w3.org/TR/owl2-profiles/#scm-rng2
  table: Table 9. The Semantics of Schema Vocabulary
  row: 14
  c1: scm-rng2
  c2 [If]: T(?p_{2}, rdfs:range, ?c)
  | T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  c3 [then]: T(?p_{1}, rdfs:range, ?c)
  sha256: 9c4656b45f5b8496ce4a2477842a0c3a79e03722241d6a028683913f1565f5f8
  -/
  t9_r14 : Rules.scmRng2.Holds M
  /--
  pin: profiles t9_r15
  source: https://www.w3.org/TR/owl2-profiles/#scm-hv
  table: Table 9. The Semantics of Schema Vocabulary
  row: 15
  c1: scm-hv
  c2 [If]: T(?c_{1}, owl:hasValue, ?i)
  | T(?c_{1}, owl:onProperty, ?p_{1})
  | T(?c_{2}, owl:hasValue, ?i)
  | T(?c_{2}, owl:onProperty, ?p_{2})
  | T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  sha256: f1c3b54b4bc78da494aa7eb999051aecf00ec7f20f3f512e6d1b376fdec6b833
  -/
  t9_r15 : Rules.scmHv.Holds M
  /--
  pin: profiles t9_r16
  source: https://www.w3.org/TR/owl2-profiles/#scm-svf1
  table: Table 9. The Semantics of Schema Vocabulary
  row: 16
  c1: scm-svf1
  c2 [If]: T(?c_{1}, owl:someValuesFrom, ?y_{1})
  | T(?c_{1}, owl:onProperty, ?p)
  | T(?c_{2}, owl:someValuesFrom, ?y_{2})
  | T(?c_{2}, owl:onProperty, ?p)
  | T(?y_{1}, rdfs:subClassOf, ?y_{2})
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  sha256: 4461948782b8820b8cb3d0d1462cef7d4a7014c70e9aace531cb19245ebf3567
  -/
  t9_r16 : Rules.scmSvf1.Holds M
  /--
  pin: profiles t9_r17
  source: https://www.w3.org/TR/owl2-profiles/#scm-svf2
  table: Table 9. The Semantics of Schema Vocabulary
  row: 17
  c1: scm-svf2
  c2 [If]: T(?c_{1}, owl:someValuesFrom, ?y)
  | T(?c_{1}, owl:onProperty, ?p_{1})
  | T(?c_{2}, owl:someValuesFrom, ?y)
  | T(?c_{2}, owl:onProperty, ?p_{2})
  | T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  sha256: 8b0e9a2d358687f0ec2830a4a794f6ec48d7eda2b3c7ba0949db5d68f6cf39be
  -/
  t9_r17 : Rules.scmSvf2.Holds M
  /--
  pin: profiles t9_r18
  source: https://www.w3.org/TR/owl2-profiles/#scm-avf1
  table: Table 9. The Semantics of Schema Vocabulary
  row: 18
  c1: scm-avf1
  c2 [If]: T(?c_{1}, owl:allValuesFrom, ?y_{1})
  | T(?c_{1}, owl:onProperty, ?p)
  | T(?c_{2}, owl:allValuesFrom, ?y_{2})
  | T(?c_{2}, owl:onProperty, ?p)
  | T(?y_{1}, rdfs:subClassOf, ?y_{2})
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c_{2})
  sha256: a94a9191f1cceaca903eac6ec0deaca78fb5105c367e65f2e517197cfa67102a
  -/
  t9_r18 : Rules.scmAvf1.Holds M
  /--
  pin: profiles t9_r19
  source: https://www.w3.org/TR/owl2-profiles/#scm-avf2
  table: Table 9. The Semantics of Schema Vocabulary
  row: 19
  c1: scm-avf2
  c2 [If]: T(?c_{1}, owl:allValuesFrom, ?y)
  | T(?c_{1}, owl:onProperty, ?p_{1})
  | T(?c_{2}, owl:allValuesFrom, ?y)
  | T(?c_{2}, owl:onProperty, ?p_{2})
  | T(?p_{1}, rdfs:subPropertyOf, ?p_{2})
  c3 [then]: T(?c_{2}, rdfs:subClassOf, ?c_{1})
  sha256: 342ca5ed004ebb7db1ccae90a13d8d00f9919178b9ca46233efa57d811a53c54
  -/
  t9_r19 : Rules.scmAvf2.Holds M
  /--
  pin: profiles t9_r20
  source: https://www.w3.org/TR/owl2-profiles/#scm-int
  table: Table 9. The Semantics of Schema Vocabulary
  row: 20
  c1: scm-int
  c2 [If]: T(?c, owl:intersectionOf, ?x)
  | LIST[?x, ?c_{1}, ..., ?c_{n}]
  c3 [then]: T(?c, rdfs:subClassOf, ?c_{1})
  | T(?c, rdfs:subClassOf, ?c_{2})
  | ...
  | T(?c, rdfs:subClassOf, ?c_{n})
  sha256: 420571f578c223880763dce38c7775eef384c7f725c468f36c62fb42b03245c6
  -/
  t9_r20 : ∀ n, 1 ≤ n → (Rules.scmInt n).Holds M
  /--
  pin: profiles t9_r21
  source: https://www.w3.org/TR/owl2-profiles/#scm-uni
  table: Table 9. The Semantics of Schema Vocabulary
  row: 21
  c1: scm-uni
  c2 [If]: T(?c, owl:unionOf, ?x)
  | LIST[?x, ?c_{1}, ..., ?c_{n}]
  c3 [then]: T(?c_{1}, rdfs:subClassOf, ?c)
  | T(?c_{2}, rdfs:subClassOf, ?c)
  | ...
  | T(?c_{n}, rdfs:subClassOf, ?c)
  sha256: f199765bf3defd8e1703464c47b080142f59468f5f091737e688c996e0bbb9ba
  -/
  t9_r21 : ∀ n, 1 ≤ n → (Rules.scmUni n).Holds M


/-! ## The tables are the rule set -/

/-- A structure satisfies Tables 4-9. -/
def Tables (D : DatatypeMap) (M : Structure) : Prop :=
  T4 M ∧ T5 M ∧ T6 M ∧ T7 M ∧ T8 D M ∧ T9 M

/-- Each pin with the rule its field states, for `PinGate.lean`. -/
def pinRules : List (String × RuleName) :=
  [ ("t4_r2", .eqRef),
    ("t4_r3", .eqSym),
    ("t4_r4", .eqTrans),
    ("t4_r5", .eqRepS),
    ("t4_r6", .eqRepP),
    ("t4_r7", .eqRepO),
    ("t4_r8", .eqDiff1),
    ("t4_r9", .eqDiff2),
    ("t4_r10", .eqDiff3),
    ("t5_r2", .prpAp),
    ("t5_r3", .prpDom),
    ("t5_r4", .prpRng),
    ("t5_r5", .prpFp),
    ("t5_r6", .prpIfp),
    ("t5_r7", .prpIrp),
    ("t5_r8", .prpSymp),
    ("t5_r9", .prpAsyp),
    ("t5_r10", .prpTrp),
    ("t5_r11", .prpSpo1),
    ("t5_r12", .prpSpo2),
    ("t5_r13", .prpEqp1),
    ("t5_r14", .prpEqp2),
    ("t5_r15", .prpPdw),
    ("t5_r16", .prpAdp),
    ("t5_r17", .prpInv1),
    ("t5_r18", .prpInv2),
    ("t5_r19", .prpKey),
    ("t5_r20", .prpNpa1),
    ("t5_r21", .prpNpa2),
    ("t6_r2", .clsThing),
    ("t6_r3", .clsNothing1),
    ("t6_r4", .clsNothing2),
    ("t6_r5", .clsInt1),
    ("t6_r6", .clsInt2),
    ("t6_r7", .clsUni),
    ("t6_r8", .clsCom),
    ("t6_r9", .clsSvf1),
    ("t6_r10", .clsSvf2),
    ("t6_r11", .clsAvf),
    ("t6_r12", .clsHv1),
    ("t6_r13", .clsHv2),
    ("t6_r14", .clsMaxc1),
    ("t6_r15", .clsMaxc2),
    ("t6_r16", .clsMaxqc1),
    ("t6_r17", .clsMaxqc2),
    ("t6_r18", .clsMaxqc3),
    ("t6_r19", .clsMaxqc4),
    ("t6_r20", .clsOo),
    ("t7_r2", .caxSco),
    ("t7_r3", .caxEqc1),
    ("t7_r4", .caxEqc2),
    ("t7_r5", .caxDw),
    ("t7_r6", .caxAdc),
    ("t8_r2", .dtType1),
    ("t8_r3", .dtType2),
    ("t8_r4", .dtEq),
    ("t8_r5", .dtDiff),
    ("t8_r6", .dtNotType),
    ("t9_r2", .scmCls),
    ("t9_r3", .scmSco),
    ("t9_r4", .scmEqc1),
    ("t9_r5", .scmEqc2),
    ("t9_r6", .scmOp),
    ("t9_r7", .scmDp),
    ("t9_r8", .scmSpo),
    ("t9_r9", .scmEqp1),
    ("t9_r10", .scmEqp2),
    ("t9_r11", .scmDom1),
    ("t9_r12", .scmDom2),
    ("t9_r13", .scmRng1),
    ("t9_r14", .scmRng2),
    ("t9_r15", .scmHv),
    ("t9_r16", .scmSvf1),
    ("t9_r17", .scmSvf2),
    ("t9_r18", .scmAvf1),
    ("t9_r19", .scmAvf2),
    ("t9_r20", .scmInt),
    ("t9_r21", .scmUni) ]

theorem pinRules_length : pinRules.length = 78 := by decide

theorem pinRules_names : pinRules.map Prod.snd = RuleName.all := by decide

theorem holds_of_tables {D : DatatypeMap} {M : Structure} (h : Tables D M) :
    ∀ (nm : RuleName) (r : Rule), nm.Inst D r → r.Holds M := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  intro nm r hr
  cases nm
  case eqRef => subst hr; exact h4.t4_r2
  case eqSym => subst hr; exact h4.t4_r3
  case eqTrans => subst hr; exact h4.t4_r4
  case eqRepS => subst hr; exact h4.t4_r5
  case eqRepP => subst hr; exact h4.t4_r6
  case eqRepO => subst hr; exact h4.t4_r7
  case eqDiff1 => subst hr; exact h4.t4_r8
  case eqDiff2 => obtain ⟨n, i, j, hi, hij, hjn, rfl⟩ := hr; exact h4.t4_r9 n i j hi hij hjn
  case eqDiff3 => obtain ⟨n, i, j, hi, hij, hjn, rfl⟩ := hr; exact h4.t4_r10 n i j hi hij hjn
  case prpAp => obtain ⟨ap, hap, rfl⟩ := hr; exact h5.t5_r2 ap hap
  case prpDom => subst hr; exact h5.t5_r3
  case prpRng => subst hr; exact h5.t5_r4
  case prpFp => subst hr; exact h5.t5_r5
  case prpIfp => subst hr; exact h5.t5_r6
  case prpIrp => subst hr; exact h5.t5_r7
  case prpSymp => subst hr; exact h5.t5_r8
  case prpAsyp => subst hr; exact h5.t5_r9
  case prpTrp => subst hr; exact h5.t5_r10
  case prpSpo1 => subst hr; exact h5.t5_r11
  case prpSpo2 => obtain ⟨n, hn, rfl⟩ := hr; exact h5.t5_r12 n hn
  case prpEqp1 => subst hr; exact h5.t5_r13
  case prpEqp2 => subst hr; exact h5.t5_r14
  case prpPdw => subst hr; exact h5.t5_r15
  case prpAdp => obtain ⟨n, i, j, hi, hij, hjn, rfl⟩ := hr; exact h5.t5_r16 n i j hi hij hjn
  case prpInv1 => subst hr; exact h5.t5_r17
  case prpInv2 => subst hr; exact h5.t5_r18
  case prpKey => obtain ⟨n, hn, rfl⟩ := hr; exact h5.t5_r19 n hn
  case prpNpa1 => subst hr; exact h5.t5_r20
  case prpNpa2 => subst hr; exact h5.t5_r21
  case clsThing => subst hr; exact h6.t6_r2
  case clsNothing1 => subst hr; exact h6.t6_r3
  case clsNothing2 => subst hr; exact h6.t6_r4
  case clsInt1 => obtain ⟨n, hn, rfl⟩ := hr; exact h6.t6_r5 n hn
  case clsInt2 => obtain ⟨n, hn, rfl⟩ := hr; exact h6.t6_r6 n hn
  case clsUni => obtain ⟨n, i, hi, hin, rfl⟩ := hr; exact h6.t6_r7 n i hi hin
  case clsCom => subst hr; exact h6.t6_r8
  case clsSvf1 => subst hr; exact h6.t6_r9
  case clsSvf2 => subst hr; exact h6.t6_r10
  case clsAvf => subst hr; exact h6.t6_r11
  case clsHv1 => subst hr; exact h6.t6_r12
  case clsHv2 => subst hr; exact h6.t6_r13
  case clsMaxc1 => subst hr; exact h6.t6_r14
  case clsMaxc2 => subst hr; exact h6.t6_r15
  case clsMaxqc1 => subst hr; exact h6.t6_r16
  case clsMaxqc2 => subst hr; exact h6.t6_r17
  case clsMaxqc3 => subst hr; exact h6.t6_r18
  case clsMaxqc4 => subst hr; exact h6.t6_r19
  case clsOo => obtain ⟨n, hn, rfl⟩ := hr; exact h6.t6_r20 n hn
  case caxSco => subst hr; exact h7.t7_r2
  case caxEqc1 => subst hr; exact h7.t7_r3
  case caxEqc2 => subst hr; exact h7.t7_r4
  case caxDw => subst hr; exact h7.t7_r5
  case caxAdc => obtain ⟨n, i, j, hi, hij, hjn, rfl⟩ := hr; exact h7.t7_r6 n i j hi hij hjn
  case dtType1 => obtain ⟨dt, hdt, rfl⟩ := hr; exact h8.t8_r2 dt hdt
  case dtType2 => obtain ⟨lt, dt, v, h1, h2, h3, rfl⟩ := hr; exact h8.t8_r3 lt dt v h1 h2 h3
  case dtEq => obtain ⟨lt₁, lt₂, v, h1, h2, rfl⟩ := hr; exact h8.t8_r4 lt₁ lt₂ v h1 h2
  case dtDiff => obtain ⟨lt₁, lt₂, v₁, v₂, h1, h2, h3, rfl⟩ := hr; exact h8.t8_r5 lt₁ lt₂ v₁ v₂ h1 h2 h3
  case dtNotType => obtain ⟨lt, dt, v, h1, h2, h3, rfl⟩ := hr; exact h8.t8_r6 lt dt v h1 h2 h3
  case scmCls => subst hr; exact h9.t9_r2
  case scmSco => subst hr; exact h9.t9_r3
  case scmEqc1 => subst hr; exact h9.t9_r4
  case scmEqc2 => subst hr; exact h9.t9_r5
  case scmOp => subst hr; exact h9.t9_r6
  case scmDp => subst hr; exact h9.t9_r7
  case scmSpo => subst hr; exact h9.t9_r8
  case scmEqp1 => subst hr; exact h9.t9_r9
  case scmEqp2 => subst hr; exact h9.t9_r10
  case scmDom1 => subst hr; exact h9.t9_r11
  case scmDom2 => subst hr; exact h9.t9_r12
  case scmRng1 => subst hr; exact h9.t9_r13
  case scmRng2 => subst hr; exact h9.t9_r14
  case scmHv => subst hr; exact h9.t9_r15
  case scmSvf1 => subst hr; exact h9.t9_r16
  case scmSvf2 => subst hr; exact h9.t9_r17
  case scmAvf1 => subst hr; exact h9.t9_r18
  case scmAvf2 => subst hr; exact h9.t9_r19
  case scmInt => obtain ⟨n, hn, rfl⟩ := hr; exact h9.t9_r20 n hn
  case scmUni => obtain ⟨n, hn, rfl⟩ := hr; exact h9.t9_r21 n hn

theorem tables_of_holds {D : DatatypeMap} {M : Structure}
    (h : ∀ (nm : RuleName) (r : Rule), nm.Inst D r → r.Holds M) : Tables D M :=
  ⟨
    ⟨h .eqRef _ rfl,
     h .eqSym _ rfl,
     h .eqTrans _ rfl,
     h .eqRepS _ rfl,
     h .eqRepP _ rfl,
     h .eqRepO _ rfl,
     h .eqDiff1 _ rfl,
     fun n i j hi hij hjn => h .eqDiff2 _ ⟨n, i, j, hi, hij, hjn, rfl⟩,
     fun n i j hi hij hjn => h .eqDiff3 _ ⟨n, i, j, hi, hij, hjn, rfl⟩⟩, 
    ⟨fun ap hap => h .prpAp _ ⟨ap, hap, rfl⟩,
     h .prpDom _ rfl,
     h .prpRng _ rfl,
     h .prpFp _ rfl,
     h .prpIfp _ rfl,
     h .prpIrp _ rfl,
     h .prpSymp _ rfl,
     h .prpAsyp _ rfl,
     h .prpTrp _ rfl,
     h .prpSpo1 _ rfl,
     fun n hn => h .prpSpo2 _ ⟨n, hn, rfl⟩,
     h .prpEqp1 _ rfl,
     h .prpEqp2 _ rfl,
     h .prpPdw _ rfl,
     fun n i j hi hij hjn => h .prpAdp _ ⟨n, i, j, hi, hij, hjn, rfl⟩,
     h .prpInv1 _ rfl,
     h .prpInv2 _ rfl,
     fun n hn => h .prpKey _ ⟨n, hn, rfl⟩,
     h .prpNpa1 _ rfl,
     h .prpNpa2 _ rfl⟩, 
    ⟨h .clsThing _ rfl,
     h .clsNothing1 _ rfl,
     h .clsNothing2 _ rfl,
     fun n hn => h .clsInt1 _ ⟨n, hn, rfl⟩,
     fun n hn => h .clsInt2 _ ⟨n, hn, rfl⟩,
     fun n i hi hin => h .clsUni _ ⟨n, i, hi, hin, rfl⟩,
     h .clsCom _ rfl,
     h .clsSvf1 _ rfl,
     h .clsSvf2 _ rfl,
     h .clsAvf _ rfl,
     h .clsHv1 _ rfl,
     h .clsHv2 _ rfl,
     h .clsMaxc1 _ rfl,
     h .clsMaxc2 _ rfl,
     h .clsMaxqc1 _ rfl,
     h .clsMaxqc2 _ rfl,
     h .clsMaxqc3 _ rfl,
     h .clsMaxqc4 _ rfl,
     fun n hn => h .clsOo _ ⟨n, hn, rfl⟩⟩, 
    ⟨h .caxSco _ rfl,
     h .caxEqc1 _ rfl,
     h .caxEqc2 _ rfl,
     h .caxDw _ rfl,
     fun n i j hi hij hjn => h .caxAdc _ ⟨n, i, j, hi, hij, hjn, rfl⟩⟩, 
    ⟨fun dt hdt => h .dtType1 _ ⟨dt, hdt, rfl⟩,
     fun lt dt v h1 h2 h3 => h .dtType2 _ ⟨lt, dt, v, h1, h2, h3, rfl⟩,
     fun lt₁ lt₂ v h1 h2 => h .dtEq _ ⟨lt₁, lt₂, v, h1, h2, rfl⟩,
     fun lt₁ lt₂ v₁ v₂ h1 h2 h3 => h .dtDiff _ ⟨lt₁, lt₂, v₁, v₂, h1, h2, h3, rfl⟩,
     fun lt dt v h1 h2 h3 => h .dtNotType _ ⟨lt, dt, v, h1, h2, h3, rfl⟩⟩, 
    ⟨h .scmCls _ rfl,
     h .scmSco _ rfl,
     h .scmEqc1 _ rfl,
     h .scmEqc2 _ rfl,
     h .scmOp _ rfl,
     h .scmDp _ rfl,
     h .scmSpo _ rfl,
     h .scmEqp1 _ rfl,
     h .scmEqp2 _ rfl,
     h .scmDom1 _ rfl,
     h .scmDom2 _ rfl,
     h .scmRng1 _ rfl,
     h .scmRng2 _ rfl,
     h .scmHv _ rfl,
     h .scmSvf1 _ rfl,
     h .scmSvf2 _ rfl,
     h .scmAvf1 _ rfl,
     h .scmAvf2 _ rfl,
     fun n hn => h .scmInt _ ⟨n, hn, rfl⟩,
     fun n hn => h .scmUni _ ⟨n, hn, rfl⟩⟩⟩

/-- A structure is a model of R, the OWL 2 RL/RDF rules for D, exactly when
it satisfies Tables 4-9. -/
theorem models_RLTheory_iff (D : DatatypeMap) (M : Structure) (ρ : Var → M.D) :
    (∀ φ, RLTheory D φ → φ.sat M ρ) ↔ Tables D M := by
  constructor
  · intro h
    exact tables_of_holds fun nm r hr => (Rule.sat_toFormula r M ρ).1 (h _ ⟨nm, r, hr, rfl⟩)
  · rintro h φ ⟨nm, r, hr, rfl⟩
    exact (Rule.sat_toFormula r M ρ).2 (holds_of_tables h nm r hr)

end OwlRlPr1.Full.Pinned.Rules
