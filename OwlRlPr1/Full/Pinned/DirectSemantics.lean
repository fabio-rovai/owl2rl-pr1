import OwlRlPr1.Full.Direct

/-!
# Direct Semantics Tables 1 and 3-10, pinned

Each structure below is one table of OWL 2 Direct Semantics (Second Edition),
https://www.w3.org/TR/owl2-direct-semantics/, and each field is one row: its
docstring is the content-pinned cell text of `~/projects/w3c-pinned`
(`cells/ds.json`, normalisation `w3c-pinned/1`, HEAD db9b6a3), byte for byte,
and its type states that row for the definitions of `Full/Direct.lean`.
`python3 ~/projects/w3c-pinned/check.py --doc ds --lean --module
OwlRlPr1.Full.Pinned.DirectSemantics --project .` checks coverage (every one
of the 62 pins has exactly one field) and the docstrings.
`Interp.conforms` proves that every interpretation meets every row, so the
recursive definitions are the tables.

How a cell is read:

* sets of pairs and tuples are predicates; `#{ y | ... } ≥ n`, `≤ n` and `= n`
  are `AtLeast`, `AtMost` and `Exactly`;
* "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n" ranges over list positions `j`,
  `k` (`CEs[j]? = some CEj`), keeping repetitions;
* data ranges are predicates on tuples `List ΔD` (§2.2.2), so `(DT)DT` is the
  set of 1-tuples `[y]`, and "(Δ_{D})^{n} \ (DR)^{DT} where n is the arity of
  DR" is `ys.length = DR.arity ∧ ¬ DR.ext I ys`;
* the zi and wj of Table 9 are moved into the antecedent as existentials, as
  `∀ z, (A z → B)` is `(∃ z, A z) → B`.

This module holds only the pinned structures and their conformance
theorem: check.py requires every structure of a checked module to be a
pinned table.
-/

namespace OwlRlPr1.Full.Pinned.DirectSemantics

open OwlRlPr1.Full

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 1. Interpreting Object Property Expressions
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.2.1 Object Property Expressions
informative: no
table-html-sha256: 08e052737c3bc5fe5e17988cd665702a4374e5fc60b42be773736f90ac482f5e
pins: 1
-/
structure T1 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t1_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 1. Interpreting Object Property Expressions
  row: 2
  c1 [Object Property Expression]: ObjectInverseOf( OP )
  c2 [Interpretation ⋅ ^{OP}]: { ( x , y ) | ( y , x ) ∈ (OP)^{OP} }
  sha256: 8ae3c8d77109f7e8c7495ee961ff233720f48d4e6bedafdbff8526456df93daf
  -/
  t1_r2 : ∀ (P : IRI) (x y : I.Obj), I.ope (.inv P) x y ↔ I.op P y x

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 3. Interpreting Data Ranges
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.2.2 Data Ranges
informative: no
table-html-sha256: d379445dc6a703f056b948952e26951f271362b7e901f0790193dc6aeecc95e8
pins: 5
-/
structure T3 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t3_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 3. Interpreting Data Ranges
  row: 2
  c1 [Data Range]: DataIntersectionOf( DR_{1} ... DR_{n} )
  c2 [Interpretation ⋅ ^{DT}]: (DR_{1})^{DT} ∩ ... ∩ (DR_{n})^{DT}
  sha256: 6bf9f66250a7057abf9e2f9ae503fc684eaaa5d6aeb636738fe65dc078cc825a
  -/
  t3_r2 : ∀ (DRs : List DataRange) (ys : List I.Dat),
    (DataRange.intersectionOf DRs).ext I ys ↔ ∀ DR ∈ DRs, DR.ext I ys
  /--
  pin: ds t3_r3
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 3. Interpreting Data Ranges
  row: 3
  c1 [Data Range]: DataUnionOf( DR_{1} ... DR_{n} )
  c2 [Interpretation ⋅ ^{DT}]: (DR_{1})^{DT} ∪ ... ∪ (DR_{n})^{DT}
  sha256: 80526b5acc637cbd58dcbe0de7af9cfb54783931ca6372fa0d7ce503a7a4e845
  -/
  t3_r3 : ∀ (DRs : List DataRange) (ys : List I.Dat),
    (DataRange.unionOf DRs).ext I ys ↔ ∃ DR ∈ DRs, DR.ext I ys
  /--
  pin: ds t3_r4
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 3. Interpreting Data Ranges
  row: 4
  c1 [Data Range]: DataComplementOf( DR )
  c2 [Interpretation ⋅ ^{DT}]: (Δ_{D})^{n} \ (DR)^{DT} where n is the arity of DR
  sha256: b14397505df0f2abf8d85d4fddee3703b30b9cd7385431587fff2da5fc4fbfdd
  -/
  t3_r4 : ∀ (DR : DataRange) (ys : List I.Dat),
    (DataRange.complementOf DR).ext I ys ↔ ys.length = DR.arity ∧ ¬ DR.ext I ys
  /--
  pin: ds t3_r5
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 3. Interpreting Data Ranges
  row: 5
  c1 [Data Range]: DataOneOf( lt_{1} ... lt_{n} )
  c2 [Interpretation ⋅ ^{DT}]: { (lt_{1})^{LT} , ... , (lt_{n})^{LT} }
  sha256: 6dd7e681dc8a6712045af04ff950a67fbdf35d1efdb5d604d474605476faa489
  -/
  t3_r5 : ∀ (lts : List Literal) (ys : List I.Dat),
    (DataRange.oneOf lts).ext I ys ↔ ∃ lt ∈ lts, ys = [I.lit lt]
  /--
  pin: ds t3_r6
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 3. Interpreting Data Ranges
  row: 6
  c1 [Data Range]: DatatypeRestriction( DT F_{1} lt_{1} ... F_{n} lt_{n} )
  c2 [Interpretation ⋅ ^{DT}]: (DT)^{DT} ∩ ( F_{1} , lt_{1} )^{FA} ∩ ... ∩ ( F_{n} , lt_{n} )^{FA}
  sha256: 3fdcf163b17bc23cfb219a4ec310000543996237abe9cf381e67e58aad85ecdd
  -/
  t3_r6 : ∀ (DT : IRI) (fs : List (IRI × Literal)) (ys : List I.Dat),
    (DataRange.datatypeRestriction DT fs).ext I ys ↔
      ∃ y, ys = [y] ∧ I.dt DT y ∧ ∀ f ∈ fs, I.fa DT f.1 f.2 y

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 4. Interpreting Class Expressions
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.2.3 Class Expressions
informative: no
table-html-sha256: 72f068c74e1bc9e9bd9867401d2b0b80eed16acfc569372c4e48bde2003288f2
pins: 23
-/
structure T4 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t4_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 2
  c1 [Class Expression]: ObjectIntersectionOf( CE_{1} ... CE_{n} )
  c2 [Interpretation ⋅ ^{C}]: (CE_{1})^{C} ∩ ... ∩ (CE_{n})^{C}
  sha256: 799868cc2a455b32f161b1cd9a1afa1cd933e3613da9ddcd9af1240b763b15e1
  -/
  t4_r2 : ∀ (CEs : List ClassExpr) (x : I.Obj),
    (ClassExpr.objectIntersectionOf CEs).ext I x ↔ ∀ CE ∈ CEs, CE.ext I x
  /--
  pin: ds t4_r3
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 3
  c1 [Class Expression]: ObjectUnionOf( CE_{1} ... CE_{n} )
  c2 [Interpretation ⋅ ^{C}]: (CE_{1})^{C} ∪ ... ∪ (CE_{n})^{C}
  sha256: 4f177881933b6c768722ee35b647a48d92cca93e1fa1ee60e9c19d0b8d80ead6
  -/
  t4_r3 : ∀ (CEs : List ClassExpr) (x : I.Obj),
    (ClassExpr.objectUnionOf CEs).ext I x ↔ ∃ CE ∈ CEs, CE.ext I x
  /--
  pin: ds t4_r4
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 4
  c1 [Class Expression]: ObjectComplementOf( CE )
  c2 [Interpretation ⋅ ^{C}]: Δ_{I} \ (CE)^{C}
  sha256: f942a030ad62a9b11eae53330ad7b730078ae2a8a99d1346c79a446c2386689a
  -/
  t4_r4 : ∀ (CE : ClassExpr) (x : I.Obj), (ClassExpr.objectComplementOf CE).ext I x ↔ ¬ CE.ext I x
  /--
  pin: ds t4_r5
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 5
  c1 [Class Expression]: ObjectOneOf( a_{1} ... a_{n} )
  c2 [Interpretation ⋅ ^{C}]: { (a_{1})^{I} , ... , (a_{n})^{I} }
  sha256: 5183a79fa01611c66e76222dc25b06c8e4dd2f95f49209bea9e39364abac191d
  -/
  t4_r5 : ∀ (as : List Individual) (x : I.Obj),
    (ClassExpr.objectOneOf as).ext I x ↔ ∃ a ∈ as, x = I.ind a
  /--
  pin: ds t4_r6
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 6
  c1 [Class Expression]: ObjectSomeValuesFrom( OPE CE )
  c2 [Interpretation ⋅ ^{C}]: { x | ∃ y : ( x, y ) ∈ (OPE)^{OP} and y ∈ (CE)^{C} }
  sha256: 6c5b9601617c9a10f1dbbea335efee10497dc3d9888227c7e5cc05fe40b0fbc4
  -/
  t4_r6 : ∀ (P : OPE) (CE : ClassExpr) (x : I.Obj),
    (ClassExpr.objectSomeValuesFrom P CE).ext I x ↔ ∃ y, I.ope P x y ∧ CE.ext I y
  /--
  pin: ds t4_r7
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 7
  c1 [Class Expression]: ObjectAllValuesFrom( OPE CE )
  c2 [Interpretation ⋅ ^{C}]: { x | ∀ y : ( x, y ) ∈ (OPE)^{OP} implies y ∈ (CE)^{C} }
  sha256: 08bc580a1a5781bd20d79db2c54da2483003524b2bd55ae7d568109126c2d371
  -/
  t4_r7 : ∀ (P : OPE) (CE : ClassExpr) (x : I.Obj),
    (ClassExpr.objectAllValuesFrom P CE).ext I x ↔ ∀ y, I.ope P x y → CE.ext I y
  /--
  pin: ds t4_r8
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 8
  c1 [Class Expression]: ObjectHasValue( OPE a )
  c2 [Interpretation ⋅ ^{C}]: { x | ( x , (a)^{I} ) ∈ (OPE)^{OP} }
  sha256: 2aab16ec9705993b8a5f962063aed8ee6fbbcf23815fbcbf411ab235219b21db
  -/
  t4_r8 : ∀ (P : OPE) (a : Individual) (x : I.Obj),
    (ClassExpr.objectHasValue P a).ext I x ↔ I.ope P x (I.ind a)
  /--
  pin: ds t4_r9
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 9
  c1 [Class Expression]: ObjectHasSelf( OPE )
  c2 [Interpretation ⋅ ^{C}]: { x | ( x , x ) ∈ (OPE)^{OP} }
  sha256: 7b0bf18c2f2736bd30eaf4714c2939df9b5e6a18861a91c607fd0f2a01d089fc
  -/
  t4_r9 : ∀ (P : OPE) (x : I.Obj), (ClassExpr.objectHasSelf P).ext I x ↔ I.ope P x x
  /--
  pin: ds t4_r10
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 10
  c1 [Class Expression]: ObjectMinCardinality( n OPE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (OPE)^{OP} } ≥ n }
  sha256: 006df396703fb78508b495b56214060487192b6b1617150c8922023a8c8eee3e
  -/
  t4_r10 : ∀ (n : Nat) (P : OPE) (x : I.Obj),
    (ClassExpr.objectMinCardinality n P).ext I x ↔ AtLeast n fun y => I.ope P x y
  /--
  pin: ds t4_r11
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 11
  c1 [Class Expression]: ObjectMaxCardinality( n OPE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (OPE)^{OP} } ≤ n }
  sha256: 50148c1e7d57d776965dbbaeac8d481b6a6714b9934c770f9710303bcaf5c6f8
  -/
  t4_r11 : ∀ (n : Nat) (P : OPE) (x : I.Obj),
    (ClassExpr.objectMaxCardinality n P).ext I x ↔ AtMost n fun y => I.ope P x y
  /--
  pin: ds t4_r12
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 12
  c1 [Class Expression]: ObjectExactCardinality( n OPE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (OPE)^{OP} } = n }
  sha256: f0d32e62d93c450641ccd170ac126a1c58a13b43e205ec90a72d51e1615bcfa8
  -/
  t4_r12 : ∀ (n : Nat) (P : OPE) (x : I.Obj),
    (ClassExpr.objectExactCardinality n P).ext I x ↔ Exactly n fun y => I.ope P x y
  /--
  pin: ds t4_r13
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 13
  c1 [Class Expression]: ObjectMinCardinality( n OPE CE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (OPE)^{OP} and y ∈ (CE)^{C} } ≥ n }
  sha256: 518f8e0c4d01a4f8eeda74fcb1c723702182bc19ef02cb80e9b61ddd26a765a2
  -/
  t4_r13 : ∀ (n : Nat) (P : OPE) (CE : ClassExpr) (x : I.Obj),
    (ClassExpr.objectMinCardinalityQ n P CE).ext I x ↔
      AtLeast n fun y => I.ope P x y ∧ CE.ext I y
  /--
  pin: ds t4_r14
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 14
  c1 [Class Expression]: ObjectMaxCardinality( n OPE CE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (OPE)^{OP} and y ∈ (CE)^{C} } ≤ n }
  sha256: f92a1162ae6310199c8f96763023a280505efa8ed7ac9777bbd7f4fceeef09d4
  -/
  t4_r14 : ∀ (n : Nat) (P : OPE) (CE : ClassExpr) (x : I.Obj),
    (ClassExpr.objectMaxCardinalityQ n P CE).ext I x ↔
      AtMost n fun y => I.ope P x y ∧ CE.ext I y
  /--
  pin: ds t4_r15
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 15
  c1 [Class Expression]: ObjectExactCardinality( n OPE CE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (OPE)^{OP} and y ∈ (CE)^{C} } = n }
  sha256: 19d264d07ec11daa8add09400f011d1f75b6747b83017cb39ca02ac0d18ba2ee
  -/
  t4_r15 : ∀ (n : Nat) (P : OPE) (CE : ClassExpr) (x : I.Obj),
    (ClassExpr.objectExactCardinalityQ n P CE).ext I x ↔
      Exactly n fun y => I.ope P x y ∧ CE.ext I y
  /--
  pin: ds t4_r16
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 16
  c1 [Class Expression]: DataSomeValuesFrom( DPE_{1} ... DPE_{n} DR )
  c2 [Interpretation ⋅ ^{C}]: { x | ∃ y_{1}, ... , y_{n} : ( x , y_{k} ) ∈ (DPE_{k})^{DP} for each 1 ≤ k ≤ n and ( y_{1} , ... , y_{n} ) ∈ (DR)^{DT} }
  sha256: 27a8e34f3ba800f5f92294e48413c11b47f8af595c9801d0917c8d420fdcdb22
  -/
  t4_r16 : ∀ (Ps : List IRI) (DR : DataRange) (x : I.Obj),
    (ClassExpr.dataSomeValuesFrom Ps DR).ext I x ↔ ∃ ys, I.dpRel x Ps ys ∧ DR.ext I ys
  /--
  pin: ds t4_r17
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 17
  c1 [Class Expression]: DataAllValuesFrom( DPE_{1} ... DPE_{n} DR )
  c2 [Interpretation ⋅ ^{C}]: { x | ∀ y_{1}, ... , y_{n} : ( x , y_{k} ) ∈ (DPE_{k})^{DP} for each 1 ≤ k ≤ n imply ( y_{1} , ... , y_{n} ) ∈ (DR)^{DT} }
  sha256: b61dd76892eb985fa04e027add12ef082a2fb8861b27debda08bd88ca65eb5b5
  -/
  t4_r17 : ∀ (Ps : List IRI) (DR : DataRange) (x : I.Obj),
    (ClassExpr.dataAllValuesFrom Ps DR).ext I x ↔ ∀ ys, I.dpRel x Ps ys → DR.ext I ys
  /--
  pin: ds t4_r18
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 18
  c1 [Class Expression]: DataHasValue( DPE lt )
  c2 [Interpretation ⋅ ^{C}]: { x | ( x , (lt)^{LT} ) ∈ (DPE)^{DP} }
  sha256: 6e7c13342f4b50c9fa0ffebda3bb4483657dc4e088ee5bf42c41baa8e10ba271
  -/
  t4_r18 : ∀ (P : IRI) (lt : Literal) (x : I.Obj),
    (ClassExpr.dataHasValue P lt).ext I x ↔ I.dp P x (I.lit lt)
  /--
  pin: ds t4_r19
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 19
  c1 [Class Expression]: DataMinCardinality( n DPE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (DPE)^{DP}} ≥ n }
  sha256: d152d66efc9a6223c97fb798536f14af10d63b93e72b5472c2b46163a11a3671
  -/
  t4_r19 : ∀ (n : Nat) (P : IRI) (x : I.Obj),
    (ClassExpr.dataMinCardinality n P).ext I x ↔ AtLeast n fun y => I.dp P x y
  /--
  pin: ds t4_r20
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 20
  c1 [Class Expression]: DataMaxCardinality( n DPE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (DPE)^{DP} } ≤ n }
  sha256: bd5849b021203d4567ca4f34d6033d0601acea81396fa4f6cb26e2e9c58dbda3
  -/
  t4_r20 : ∀ (n : Nat) (P : IRI) (x : I.Obj),
    (ClassExpr.dataMaxCardinality n P).ext I x ↔ AtMost n fun y => I.dp P x y
  /--
  pin: ds t4_r21
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 21
  c1 [Class Expression]: DataExactCardinality( n DPE )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (DPE)^{DP} } = n }
  sha256: 7f904cdf13c25d223cbe6fc69d9729cfbfb285f23e05e81fab42ea8f29031f01
  -/
  t4_r21 : ∀ (n : Nat) (P : IRI) (x : I.Obj),
    (ClassExpr.dataExactCardinality n P).ext I x ↔ Exactly n fun y => I.dp P x y
  /--
  pin: ds t4_r22
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 22
  c1 [Class Expression]: DataMinCardinality( n DPE DR )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (DPE)^{DP} and y ∈ (DR)^{DT} } ≥ n }
  sha256: 1370d2fdfeb3529bacc2aff1a0fb2d74cbcf8d59872f216d7dfc320414d602fe
  -/
  t4_r22 : ∀ (n : Nat) (P : IRI) (DR : DataRange) (x : I.Obj),
    (ClassExpr.dataMinCardinalityQ n P DR).ext I x ↔
      AtLeast n fun y => I.dp P x y ∧ DR.ext I [y]
  /--
  pin: ds t4_r23
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 23
  c1 [Class Expression]: DataMaxCardinality( n DPE DR )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (DPE)^{DP} and y ∈ (DR)^{DT} } ≤ n }
  sha256: b6a3a6e7d54bf591a4125e455ca7eb20875e66712118c78662665a5cd8d63141
  -/
  t4_r23 : ∀ (n : Nat) (P : IRI) (DR : DataRange) (x : I.Obj),
    (ClassExpr.dataMaxCardinalityQ n P DR).ext I x ↔
      AtMost n fun y => I.dp P x y ∧ DR.ext I [y]
  /--
  pin: ds t4_r24
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 4. Interpreting Class Expressions
  row: 24
  c1 [Class Expression]: DataExactCardinality( n DPE DR )
  c2 [Interpretation ⋅ ^{C}]: { x | #{ y | ( x , y ) ∈ (DPE)^{DP} and y ∈ (DR)^{DT} } = n }
  sha256: d506e741739b5b797523dd02b907af5be66d6b3d4c57ac7e4075c80b6641dfa4
  -/
  t4_r24 : ∀ (n : Nat) (P : IRI) (DR : DataRange) (x : I.Obj),
    (ClassExpr.dataExactCardinalityQ n P DR).ext I x ↔
      Exactly n fun y => I.dp P x y ∧ DR.ext I [y]

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 5. Satisfaction of Class Expression Axioms in an Interpretation
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.3.1 Class Expression Axioms
informative: no
table-html-sha256: 4228336417d8b624d66cbd70f192db7f898704a99109ca288c49ee64537029ee
pins: 4
-/
structure T5 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t5_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 5. Satisfaction of Class Expression Axioms in an Interpretation
  row: 2
  c1 [Axiom]: SubClassOf( CE_{1} CE_{2} )
  c2 [Condition]: (CE_{1})^{C} ⊆ (CE_{2})^{C}
  sha256: db8dd9c7f2116bf0245b56bf16d8810ec8215692ba46c5876f12e194b4434b16
  -/
  t5_r2 : ∀ (CE1 CE2 : ClassExpr),
    I.sat (.subClassOf CE1 CE2) ↔ ∀ x, CE1.ext I x → CE2.ext I x
  /--
  pin: ds t5_r3
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 5. Satisfaction of Class Expression Axioms in an Interpretation
  row: 3
  c1 [Axiom]: EquivalentClasses( CE_{1} ... CE_{n} )
  c2 [Condition]: (CE_{j})^{C} = (CE_{k})^{C} for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n
  sha256: 78a18558219ac7f704893f2bb50d4457402ab529bb020451508b205cc291e7f8
  -/
  t5_r3 : ∀ (CEs : List ClassExpr), I.sat (.equivalentClasses CEs) ↔
    ∀ (j k : Nat) CEj CEk, CEs[j]? = some CEj → CEs[k]? = some CEk →
      ∀ x, CEj.ext I x ↔ CEk.ext I x
  /--
  pin: ds t5_r4
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 5. Satisfaction of Class Expression Axioms in an Interpretation
  row: 4
  c1 [Axiom]: DisjointClasses( CE_{1} ... CE_{n} )
  c2 [Condition]: (CE_{j})^{C} ∩ (CE_{k})^{C} = ∅ for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k
  sha256: f1592b3230e77483150c9d801ae606848eb617627fa19927a0f2bbcc83ca3b76
  -/
  t5_r4 : ∀ (CEs : List ClassExpr), I.sat (.disjointClasses CEs) ↔
    ∀ (j k : Nat) CEj CEk, j ≠ k → CEs[j]? = some CEj → CEs[k]? = some CEk →
      ∀ x, ¬ (CEj.ext I x ∧ CEk.ext I x)
  /--
  pin: ds t5_r5
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 5. Satisfaction of Class Expression Axioms in an Interpretation
  row: 5
  c1 [Axiom]: DisjointUnion( C CE_{1} ... CE_{n} )
  c2 [Condition]: (C)^{C} = (CE_{1})^{C} ∪ ... ∪ (CE_{n})^{C} and
  | (CE_{j})^{C} ∩ (CE_{k})^{C} = ∅ for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k
  sha256: d595275d797a0aa1d4a292d7a272b9fab0a9ef8f6d29aaf48d348d2c81076b69
  -/
  t5_r5 : ∀ (C : IRI) (CEs : List ClassExpr), I.sat (.disjointUnion C CEs) ↔
    (∀ x, I.cls C x ↔ ∃ CE ∈ CEs, CE.ext I x) ∧
    ∀ (j k : Nat) CEj CEk, j ≠ k → CEs[j]? = some CEj → CEs[k]? = some CEk →
      ∀ x, ¬ (CEj.ext I x ∧ CEk.ext I x)

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.3.2 Object Property Expression Axioms
informative: no
table-html-sha256: cf3fb5f73a0562f492a94ac9f6a99b257591e13398c6b2f61fd9136824e2c922
pins: 14
-/
structure T6 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t6_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 2
  c1 [Axiom]: SubObjectPropertyOf( OPE_{1} OPE_{2} )
  c2 [Condition]: (OPE_{1})^{OP} ⊆ (OPE_{2})^{OP}
  sha256: 8c6a1062a2d11bb95499e8a7f245df1b398a21d995d88a29fdfd3329b593055e
  -/
  t6_r2 : ∀ (P1 P2 : OPE),
    I.sat (.subObjectPropertyOf P1 P2) ↔ ∀ x y, I.ope P1 x y → I.ope P2 x y
  /--
  pin: ds t6_r3
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 3
  c1 [Axiom]: SubObjectPropertyOf( ObjectPropertyChain( OPE_{1} ... OPE_{n} ) OPE )
  c2 [Condition]: ∀ y_{0} , ... , y_{n} : ( y_{0} , y_{1} ) ∈ (OPE_{1})^{OP} and ... and ( y_{n-1} , y_{n} ) ∈ (OPE_{n})^{OP} imply ( y_{0} , y_{n} ) ∈ (OPE)^{OP}
  sha256: f7ea17529eee8dd0f31d4b8bea62db4f58bcd5a32dda43d57035c0085f743cd4
  -/
  t6_r3 : ∀ (ch : List OPE) (P : OPE),
    I.sat (.subObjectPropertyChainOf ch P) ↔ ∀ y₀ yₙ, I.chain ch y₀ yₙ → I.ope P y₀ yₙ
  /--
  pin: ds t6_r4
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 4
  c1 [Axiom]: EquivalentObjectProperties( OPE_{1} ... OPE_{n} )
  c2 [Condition]: (OPE_{j})^{OP} = (OPE_{k})^{OP} for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n
  sha256: a239e79487d4085fbc6c2066464d932fbc668f23586cceef8f3f482e56f14816
  -/
  t6_r4 : ∀ (Ps : List OPE), I.sat (.equivalentObjectProperties Ps) ↔
    ∀ (j k : Nat) Pj Pk, Ps[j]? = some Pj → Ps[k]? = some Pk →
      ∀ x y, I.ope Pj x y ↔ I.ope Pk x y
  /--
  pin: ds t6_r5
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 5
  c1 [Axiom]: DisjointObjectProperties( OPE_{1} ... OPE_{n} )
  c2 [Condition]: (OPE_{j})^{OP} ∩ (OPE_{k})^{OP} = ∅ for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k
  sha256: 6348f54064683cac94f4df7465c4d55c3c9c039848bbeaa94a098266bb9e9ed0
  -/
  t6_r5 : ∀ (Ps : List OPE), I.sat (.disjointObjectProperties Ps) ↔
    ∀ (j k : Nat) Pj Pk, j ≠ k → Ps[j]? = some Pj → Ps[k]? = some Pk →
      ∀ x y, ¬ (I.ope Pj x y ∧ I.ope Pk x y)
  /--
  pin: ds t6_r6
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 6
  c1 [Axiom]: ObjectPropertyDomain( OPE CE )
  c2 [Condition]: ∀ x , y : ( x , y ) ∈ (OPE)^{OP} implies x ∈ (CE)^{C}
  sha256: e455e8117629a4fbcaa4c7ec6d3af3342db8b75fbfc708fba39954693e0acd14
  -/
  t6_r6 : ∀ (P : OPE) (CE : ClassExpr),
    I.sat (.objectPropertyDomain P CE) ↔ ∀ x y, I.ope P x y → CE.ext I x
  /--
  pin: ds t6_r7
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 7
  c1 [Axiom]: ObjectPropertyRange( OPE CE )
  c2 [Condition]: ∀ x , y : ( x , y ) ∈ (OPE)^{OP} implies y ∈ (CE)^{C}
  sha256: 8abaae3573046490c3f220d2587a7c99138ff4f796f441fb71728bdd148dc2f6
  -/
  t6_r7 : ∀ (P : OPE) (CE : ClassExpr),
    I.sat (.objectPropertyRange P CE) ↔ ∀ x y, I.ope P x y → CE.ext I y
  /--
  pin: ds t6_r8
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 8
  c1 [Axiom]: InverseObjectProperties( OPE_{1} OPE_{2} )
  c2 [Condition]: (OPE_{1})^{OP} = { ( x , y ) | ( y , x ) ∈ (OPE_{2})^{OP} }
  sha256: b8b1c32c90043b25612c955d497057b8f0240790af08c42ad1422aef580a3fd0
  -/
  t6_r8 : ∀ (P1 P2 : OPE),
    I.sat (.inverseObjectProperties P1 P2) ↔ ∀ x y, I.ope P1 x y ↔ I.ope P2 y x
  /--
  pin: ds t6_r9
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 9
  c1 [Axiom]: FunctionalObjectProperty( OPE )
  c2 [Condition]: ∀ x , y_{1} , y_{2} : ( x , y_{1} ) ∈ (OPE)^{OP} and ( x , y_{2} ) ∈ (OPE)^{OP} imply y_{1} = y_{2}
  sha256: 647c7c9f826b46117060265a883b26712e079281998c1751e761c5bfc3dedd34
  -/
  t6_r9 : ∀ (P : OPE), I.sat (.functionalObjectProperty P) ↔
    ∀ x y₁ y₂, I.ope P x y₁ → I.ope P x y₂ → y₁ = y₂
  /--
  pin: ds t6_r10
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 10
  c1 [Axiom]: InverseFunctionalObjectProperty( OPE )
  c2 [Condition]: ∀ x_{1} , x_{2} , y : ( x_{1} , y ) ∈ (OPE)^{OP} and ( x_{2} , y ) ∈ (OPE)^{OP} imply x_{1} = x_{2}
  sha256: b57539460979b531cf4a573d33aff534e7a0ac96686ea93629f833a077d78ed7
  -/
  t6_r10 : ∀ (P : OPE), I.sat (.inverseFunctionalObjectProperty P) ↔
    ∀ x₁ x₂ y, I.ope P x₁ y → I.ope P x₂ y → x₁ = x₂
  /--
  pin: ds t6_r11
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 11
  c1 [Axiom]: ReflexiveObjectProperty( OPE )
  c2 [Condition]: ∀ x : x ∈ Δ_{I} implies ( x , x ) ∈ (OPE)^{OP}
  sha256: d7499c76a7d6854f85624082abd71eb71b038b14817717b423ef9c60b865b70c
  -/
  t6_r11 : ∀ (P : OPE), I.sat (.reflexiveObjectProperty P) ↔ ∀ x, I.ope P x x
  /--
  pin: ds t6_r12
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 12
  c1 [Axiom]: IrreflexiveObjectProperty( OPE )
  c2 [Condition]: ∀ x : x ∈ Δ_{I} implies ( x , x ) ∉ (OPE)^{OP}
  sha256: d57834b26c082c33301682ca3b2919adaf34ae1b1b8127d15b8e7ca69d6608b4
  -/
  t6_r12 : ∀ (P : OPE), I.sat (.irreflexiveObjectProperty P) ↔ ∀ x, ¬ I.ope P x x
  /--
  pin: ds t6_r13
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 13
  c1 [Axiom]: SymmetricObjectProperty( OPE )
  c2 [Condition]: ∀ x , y : ( x , y ) ∈ (OPE)^{OP} implies ( y , x ) ∈ (OPE)^{OP}
  sha256: acfa18a36d42f77d85aa154407529d794dac769b5642f883405890c5e943549d
  -/
  t6_r13 : ∀ (P : OPE), I.sat (.symmetricObjectProperty P) ↔ ∀ x y, I.ope P x y → I.ope P y x
  /--
  pin: ds t6_r14
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 14
  c1 [Axiom]: AsymmetricObjectProperty( OPE )
  c2 [Condition]: ∀ x , y : ( x , y ) ∈ (OPE)^{OP} implies ( y , x ) ∉ (OPE)^{OP}
  sha256: 593353c381fe8410d0cdf7bb102048dc0d9555df2a5a71e8bfbc479bd46bd6ae
  -/
  t6_r14 : ∀ (P : OPE), I.sat (.asymmetricObjectProperty P) ↔ ∀ x y, I.ope P x y → ¬ I.ope P y x
  /--
  pin: ds t6_r15
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 6. Satisfaction of Object Property Expression Axioms in an Interpretation
  row: 15
  c1 [Axiom]: TransitiveObjectProperty( OPE )
  c2 [Condition]: ∀ x , y , z : ( x , y ) ∈ (OPE)^{OP} and ( y , z ) ∈ (OPE)^{OP} imply ( x , z ) ∈ (OPE)^{OP}
  sha256: ffb8a1b67f1939234dac18890afb73bdeb4da1e6deac359e7ab48f718e0b589f
  -/
  t6_r15 : ∀ (P : OPE), I.sat (.transitiveObjectProperty P) ↔
    ∀ x y z, I.ope P x y → I.ope P y z → I.ope P x z

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.3.3 Data Property Expression Axioms
informative: no
table-html-sha256: 7b5a32b80d6216ceefbb32116b35bcb7eeb97426cecc1f4167de6882dc29cf37
pins: 6
-/
structure T7 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t7_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
  row: 2
  c1 [Axiom]: SubDataPropertyOf( DPE_{1} DPE_{2} )
  c2 [Condition]: (DPE_{1})^{DP} ⊆ (DPE_{2})^{DP}
  sha256: 16e3b2316008c5337409f135e887c30c2bd01928708c864083794b568c6b0792
  -/
  t7_r2 : ∀ (P1 P2 : IRI), I.sat (.subDataPropertyOf P1 P2) ↔ ∀ x y, I.dp P1 x y → I.dp P2 x y
  /--
  pin: ds t7_r3
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
  row: 3
  c1 [Axiom]: EquivalentDataProperties( DPE_{1} ... DPE_{n} )
  c2 [Condition]: (DPE_{j})^{DP} = (DPE_{k})^{DP} for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n
  sha256: d562cb6bd8ba15fc57c0e533b124fe61ead9582b8f27d617b5f451f01fe05f82
  -/
  t7_r3 : ∀ (Ps : List IRI), I.sat (.equivalentDataProperties Ps) ↔
    ∀ (j k : Nat) Pj Pk, Ps[j]? = some Pj → Ps[k]? = some Pk →
      ∀ x y, I.dp Pj x y ↔ I.dp Pk x y
  /--
  pin: ds t7_r4
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
  row: 4
  c1 [Axiom]: DisjointDataProperties( DPE_{1} ... DPE_{n} )
  c2 [Condition]: (DPE_{j})^{DP} ∩ (DPE_{k})^{DP} = ∅ for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k
  sha256: a4cbec83bd795a44332fc61a2bf228cb8b118d09beb77d85139f981c2dd8427f
  -/
  t7_r4 : ∀ (Ps : List IRI), I.sat (.disjointDataProperties Ps) ↔
    ∀ (j k : Nat) Pj Pk, j ≠ k → Ps[j]? = some Pj → Ps[k]? = some Pk →
      ∀ x y, ¬ (I.dp Pj x y ∧ I.dp Pk x y)
  /--
  pin: ds t7_r5
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
  row: 5
  c1 [Axiom]: DataPropertyDomain( DPE CE )
  c2 [Condition]: ∀ x , y : ( x , y ) ∈ (DPE)^{DP} implies x ∈ (CE)^{C}
  sha256: 3791f054b4b1587dd5e2dffb63215fb95439a9d7be5cc40395fa453f54cf367c
  -/
  t7_r5 : ∀ (P : IRI) (CE : ClassExpr),
    I.sat (.dataPropertyDomain P CE) ↔ ∀ x y, I.dp P x y → CE.ext I x
  /--
  pin: ds t7_r6
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
  row: 6
  c1 [Axiom]: DataPropertyRange( DPE DR )
  c2 [Condition]: ∀ x , y : ( x , y ) ∈ (DPE)^{DP} implies y ∈ (DR)^{DT}
  sha256: 4112358e8217e06a19b76c2c9580bbf508599a6d0fd636ac8bb07f7941e32754
  -/
  t7_r6 : ∀ (P : IRI) (DR : DataRange),
    I.sat (.dataPropertyRange P DR) ↔ ∀ x y, I.dp P x y → DR.ext I [y]
  /--
  pin: ds t7_r7
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 7. Satisfaction of Data Property Expression Axioms in an Interpretation
  row: 7
  c1 [Axiom]: FunctionalDataProperty( DPE )
  c2 [Condition]: ∀ x , y_{1} , y_{2} : ( x , y_{1} ) ∈ (DPE)^{DP} and ( x , y_{2} ) ∈ (DPE)^{DP} imply y_{1} = y_{2}
  sha256: 599adec42181e7dacde6ac468ce8607109d29b1c7bef487fa7a91f63e8d6f3b3
  -/
  t7_r7 : ∀ (P : IRI), I.sat (.functionalDataProperty P) ↔
    ∀ x y₁ y₂, I.dp P x y₁ → I.dp P x y₂ → y₁ = y₂

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 8. Satisfaction of Datatype Definitions in an Interpretation
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.3.4 Datatype Definitions
informative: no
table-html-sha256: 03bc995f329c5e6b03c2078033f62b63a284e52613039bc5155abbbcd2f61100
pins: 1
-/
structure T8 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t8_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 8. Satisfaction of Datatype Definitions in an Interpretation
  row: 2
  c1 [Axiom]: DatatypeDefinition( DT DR )
  c2 [Condition]: (DT)^{DT} = (DR)^{DT}
  sha256: f6ae3b2d606003f7b25441041ca2cb941954f443537f843641e93f1889de2938
  -/
  t8_r2 : ∀ (DT : IRI) (DR : DataRange), I.sat (.datatypeDefinition DT DR) ↔
    ∀ ys, (DataRange.datatype DT).ext I ys ↔ DR.ext I ys

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 9. Satisfaction of Keys in an Interpretation
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.3.5 Keys
informative: no
table-html-sha256: 9ae037028acabaa8856a5ab9ea63f9873dd5bddc013e10036b4e11f56c505d8d
pins: 1
-/
structure T9 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t9_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 9. Satisfaction of Keys in an Interpretation
  row: 2
  c1 [Axiom]: HasKey( CE ( OPE_{1} ... OPE_{m} ) ( DPE_{1} ... DPE_{n} ) )
  c2 [Condition]: ∀ x , y , z_{1} , ... , z_{m} , w_{1} , ... , w_{n} :
  | if x ∈ (CE)^{C} and x ∈ NAMED and
  | y ∈ (CE)^{C} and y ∈ NAMED and
  | ( x , z_{i} ) ∈ (OPE_{i})^{OP} and ( y , z_{i} ) ∈ (OPE_{i})^{OP} and z_{i} ∈ NAMED for each 1 ≤ i ≤ m and
  | ( x , w_{j} ) ∈ (DPE_{j})^{DP} and ( y , w_{j} ) ∈ (DPE_{j})^{DP} for each 1 ≤ j ≤ n
  | then x = y
  sha256: 84bacd907497d0f459ca07137873f1d9ec075b858cc7072240fbecd4ef1700b6
  -/
  t9_r2 : ∀ (CE : ClassExpr) (ops : List OPE) (dps : List IRI), I.sat (.hasKey CE ops dps) ↔
    ∀ x y, CE.ext I x → I.named x → CE.ext I y → I.named y →
      (∀ P ∈ ops, ∃ z, I.ope P x z ∧ I.ope P y z ∧ I.named z) →
      (∀ P ∈ dps, ∃ w, I.dp P x w ∧ I.dp P y w) →
      x = y

/--
OWL 2 Web Ontology Language Direct Semantics (Second Edition), Table 10. Satisfaction of Assertions in an Interpretation
source: https://www.w3.org/TR/owl2-direct-semantics/
section: 2.3.6 Assertions
informative: no
table-html-sha256: 78728ec2503c27ac4e63e43937464a316163e66f73436be37892b17d3b77d47a
pins: 7
-/
structure T10 {D : DatatypeMap} (I : Interp D) : Prop where
  /--
  pin: ds t10_r2
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 2
  c1 [Axiom]: SameIndividual( a_{1} ... a_{n} )
  c2 [Condition]: (a_{j})^{I} = (a_{k})^{I} for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n
  sha256: 1973bf38fba6caf8d69f021d7479e3841196f89856ebd84a792d1da089afab97
  -/
  t10_r2 : ∀ (as : List Individual), I.sat (.sameIndividual as) ↔
    ∀ (j k : Nat) aj ak, as[j]? = some aj → as[k]? = some ak → I.ind aj = I.ind ak
  /--
  pin: ds t10_r3
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 3
  c1 [Axiom]: DifferentIndividuals( a_{1} ... a_{n} )
  c2 [Condition]: (a_{j})^{I} ≠ (a_{k})^{I} for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k
  sha256: 014639eaba52708170aca0f19d74fcce0318abcce631f31e4f763484f218cafb
  -/
  t10_r3 : ∀ (as : List Individual), I.sat (.differentIndividuals as) ↔
    ∀ (j k : Nat) aj ak, j ≠ k → as[j]? = some aj → as[k]? = some ak → I.ind aj ≠ I.ind ak
  /--
  pin: ds t10_r4
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 4
  c1 [Axiom]: ClassAssertion( CE a )
  c2 [Condition]: (a)^{I} ∈ (CE)^{C}
  sha256: 90f7d559b7a1e5f16ef43e2a9781e84149270e628487a2b245ca4b64280a8bf7
  -/
  t10_r4 : ∀ (CE : ClassExpr) (a : Individual), I.sat (.classAssertion CE a) ↔ CE.ext I (I.ind a)
  /--
  pin: ds t10_r5
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 5
  c1 [Axiom]: ObjectPropertyAssertion( OPE a_{1} a_{2} )
  c2 [Condition]: ( (a_{1})^{I} , (a_{2})^{I} ) ∈ (OPE)^{OP}
  sha256: 561d746b9b6ec6522dd368b08514da406e38673231f44e7b5ecd1388f6661a31
  -/
  t10_r5 : ∀ (P : OPE) (a₁ a₂ : Individual),
    I.sat (.objectPropertyAssertion P a₁ a₂) ↔ I.ope P (I.ind a₁) (I.ind a₂)
  /--
  pin: ds t10_r6
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 6
  c1 [Axiom]: NegativeObjectPropertyAssertion( OPE a_{1} a_{2} )
  c2 [Condition]: ( (a_{1})^{I} , (a_{2})^{I} ) ∉ (OPE)^{OP}
  sha256: bb49de62a668d4fcbc8d5ae723e2c345deb8465bd3549931a3e743fd02477c14
  -/
  t10_r6 : ∀ (P : OPE) (a₁ a₂ : Individual),
    I.sat (.negativeObjectPropertyAssertion P a₁ a₂) ↔ ¬ I.ope P (I.ind a₁) (I.ind a₂)
  /--
  pin: ds t10_r7
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 7
  c1 [Axiom]: DataPropertyAssertion( DPE a lt )
  c2 [Condition]: ( (a)^{I} , (lt)^{LT} ) ∈ (DPE)^{DP}
  sha256: 6e8ef2857c6d936ad5f0295fc7f4cf7fff4551ec1525b66418a1f9e918e7160b
  -/
  t10_r7 : ∀ (P : IRI) (a : Individual) (lt : Literal),
    I.sat (.dataPropertyAssertion P a lt) ↔ I.dp P (I.ind a) (I.lit lt)
  /--
  pin: ds t10_r8
  source: https://www.w3.org/TR/owl2-direct-semantics/
  table: Table 10. Satisfaction of Assertions in an Interpretation
  row: 8
  c1 [Axiom]: NegativeDataPropertyAssertion( DPE a lt )
  c2 [Condition]: ( (a)^{I} , (lt)^{LT} ) ∉ (DPE)^{DP}
  sha256: 3344ece150462364501f22271d79942a7804e117a54948f9ceffc234648476f9
  -/
  t10_r8 : ∀ (P : IRI) (a : Individual) (lt : Literal),
    I.sat (.negativeDataPropertyAssertion P a lt) ↔ ¬ I.dp P (I.ind a) (I.lit lt)


/-! ## The definitions meet every row -/

variable {D : DatatypeMap}

theorem t1 (I : Interp D) : T1 I := ⟨fun _ _ _ => Iff.rfl⟩

theorem t3 (I : Interp D) : T3 I :=
  ⟨fun DRs ys => DataRange.extAll_iff I DRs ys, fun DRs ys => DataRange.extAny_iff I DRs ys,
   fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem t4 (I : Interp D) : T4 I := by
  constructor <;> intros <;>
    first
    | exact Iff.rfl
    | exact ClassExpr.extAll_iff I _ _
    | exact ClassExpr.extAny_iff I _ _

theorem t5 (I : Interp D) : T5 I :=
  ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun C CEs => by
    simp only [Interp.sat, ClassExpr.extAny_iff]; rfl⟩

theorem t6 (I : Interp D) : T6 I := by
  constructor <;> intros <;> exact Iff.rfl

theorem t7 (I : Interp D) : T7 I := by
  constructor <;> intros <;> exact Iff.rfl

theorem t8 (I : Interp D) : T8 I := ⟨fun _ _ => Iff.rfl⟩

theorem t9 (I : Interp D) : T9 I := ⟨fun _ _ _ => Iff.rfl⟩

theorem t10 (I : Interp D) : T10 I := by
  constructor <;> intros <;> exact Iff.rfl

/-- Every interpretation meets every row of Tables 1 and 3-10. -/
theorem Interp.conforms (I : Interp D) :
    T1 I ∧ T3 I ∧ T4 I ∧ T5 I ∧ T6 I ∧ T7 I ∧ T8 I ∧ T9 I ∧ T10 I :=
  ⟨t1 I, t3 I, t4 I, t5 I, t6 I, t7 I, t8 I, t9 I, t10 I⟩

end OwlRlPr1.Full.Pinned.DirectSemantics
