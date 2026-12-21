import OwlRlPr1.Full.Complete.Theorem
import OwlRlPr1.Full.Complete.Finding
import OwlRlPr1.Full.Complete.NonVacuity
import OwlRlPr1.Full.Complete.Guarded

/-!
# Axiom pins for the completeness development

One `#guard_msgs` pin per theorem stated in `OwlRlPr1/Full/Complete/`
(structure projections and generated equation lemmas excluded), with its
exact `#print axioms` footprint. Every footprint is a subset of `[propext,
Classical.choice, Quot.sound]`; a `sorry`, a `native_decide` or a new `axiom`
changes it and fails the build. `AxiomAudit.lean` reads this file with the
other two pin files.
-/

/-- info: 'OwlRlPr1.Full.Complete.LIST_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.LIST_holds

/-- info: 'OwlRlPr1.Full.Complete.ListSem.ne_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ListSem.ne_nil

/-- info: 'OwlRlPr1.Full.Complete.T5K.of_T5' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.T5K.of_T5

/-- info: 'OwlRlPr1.Full.Complete.caxAdc_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.caxAdc_ap

/-- info: 'OwlRlPr1.Full.Complete.caxDw_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.caxDw_ap

/-- info: 'OwlRlPr1.Full.Complete.caxEqc1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.caxEqc1_ap

/-- info: 'OwlRlPr1.Full.Complete.caxEqc2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.caxEqc2_ap

/-- info: 'OwlRlPr1.Full.Complete.caxSco_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.caxSco_ap

/-- info: 'OwlRlPr1.Full.Complete.clsAvf_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsAvf_ap

/-- info: 'OwlRlPr1.Full.Complete.clsCom_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsCom_ap

/-- info: 'OwlRlPr1.Full.Complete.clsHv1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsHv1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsHv2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsHv2_ap

/-- info: 'OwlRlPr1.Full.Complete.clsInt1_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsInt1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsInt2_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsInt2_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxc1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxc1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxc2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxc2_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxqc1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxqc1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxqc2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxqc2_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxqc3_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxqc3_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxqc4_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxqc4_ap

/-- info: 'OwlRlPr1.Full.Complete.clsNothing1_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsNothing1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsNothing2_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsNothing2_ap

/-- info: 'OwlRlPr1.Full.Complete.clsOo_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsOo_ap

/-- info: 'OwlRlPr1.Full.Complete.clsSvf1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsSvf1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsSvf2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsSvf2_ap

/-- info: 'OwlRlPr1.Full.Complete.clsThing_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsThing_ap

/-- info: 'OwlRlPr1.Full.Complete.clsUni_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsUni_ap

/-- info: 'OwlRlPr1.Full.Complete.dtDiff_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dtDiff_ap

/-- info: 'OwlRlPr1.Full.Complete.dtEq_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dtEq_ap

/-- info: 'OwlRlPr1.Full.Complete.dtNotType_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dtNotType_ap

/-- info: 'OwlRlPr1.Full.Complete.dtType2_ap' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dtType2_ap

/-- info: 'OwlRlPr1.Full.Complete.eqDiff1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqDiff1_ap

/-- info: 'OwlRlPr1.Full.Complete.eqDiff2_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqDiff2_ap

/-- info: 'OwlRlPr1.Full.Complete.eqRef_o' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqRef_o

/-- info: 'OwlRlPr1.Full.Complete.eqRef_p' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqRef_p

/-- info: 'OwlRlPr1.Full.Complete.eqRef_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqRef_s

/-- info: 'OwlRlPr1.Full.Complete.eqRepO_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqRepO_ap

/-- info: 'OwlRlPr1.Full.Complete.eqRepS_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqRepS_ap

/-- info: 'OwlRlPr1.Full.Complete.eqSym_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqSym_ap

/-- info: 'OwlRlPr1.Full.Complete.eqTrans_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eqTrans_ap

/-- info: 'OwlRlPr1.Full.Complete.eval_withCells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.eval_withCells

/-- info: 'OwlRlPr1.Full.Complete.holds_withCells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.holds_withCells

/-- info: 'OwlRlPr1.Full.Complete.idx_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.idx_eval

/-- info: 'OwlRlPr1.Full.Complete.listGo_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.listGo_holds

/-- info: 'OwlRlPr1.Full.Complete.mem_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.mem_idx

/-- info: 'OwlRlPr1.Full.Complete.noCell_c' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.noCell_c

/-- info: 'OwlRlPr1.Full.Complete.noCell_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.noCell_idx

/-- info: 'OwlRlPr1.Full.Complete.noCell_v' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.noCell_v

/-- info: 'OwlRlPr1.Full.Complete.noCell_vi' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.noCell_vi

/-- info: 'OwlRlPr1.Full.Complete.prpAdp_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpAdp_ap

/-- info: 'OwlRlPr1.Full.Complete.prpAsyp_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpAsyp_ap

/-- info: 'OwlRlPr1.Full.Complete.prpDom_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpDom_ap

/-- info: 'OwlRlPr1.Full.Complete.prpEqp1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpEqp1_ap

/-- info: 'OwlRlPr1.Full.Complete.prpEqp2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpEqp2_ap

/-- info: 'OwlRlPr1.Full.Complete.prpFp_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpFp_ap

/-- info: 'OwlRlPr1.Full.Complete.prpIfp_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpIfp_ap

/-- info: 'OwlRlPr1.Full.Complete.prpInv1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpInv1_ap

/-- info: 'OwlRlPr1.Full.Complete.prpInv2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpInv2_ap

/-- info: 'OwlRlPr1.Full.Complete.prpIrp_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpIrp_ap

/-- info: 'OwlRlPr1.Full.Complete.prpKey_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpKey_ap

/-- info: 'OwlRlPr1.Full.Complete.prpNpa1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpNpa1_ap

/-- info: 'OwlRlPr1.Full.Complete.prpNpa2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpNpa2_ap

/-- info: 'OwlRlPr1.Full.Complete.prpPdw_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpPdw_ap

/-- info: 'OwlRlPr1.Full.Complete.prpRng_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpRng_ap

/-- info: 'OwlRlPr1.Full.Complete.prpSpo1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpSpo1_ap

/-- info: 'OwlRlPr1.Full.Complete.prpSpo2_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpSpo2_ap

/-- info: 'OwlRlPr1.Full.Complete.prpSymp_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpSymp_ap

/-- info: 'OwlRlPr1.Full.Complete.prpTrp_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpTrp_ap

/-- info: 'OwlRlPr1.Full.Complete.ClassExpr.of_isEquiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ClassExpr.of_isEquiv

/-- info: 'OwlRlPr1.Full.Complete.ClassExpr.of_isEquivAll' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ClassExpr.of_isEquivAll

/-- info: 'OwlRlPr1.Full.Complete.Ctx.args_ce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.args_ce

/-- info: 'OwlRlPr1.Full.Complete.Ctx.chain_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.chain_nodes

/-- info: 'OwlRlPr1.Full.Complete.Ctx.char_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.char_parts

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dp_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dp_transfer

/-- info: 'OwlRlPr1.Full.Complete.Ctx.goodDP_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.goodDP_of

/-- info: 'OwlRlPr1.Full.Complete.Ctx.goodOP_of_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.goodOP_of_flatMap

/-- info: 'OwlRlPr1.Full.Complete.Ctx.holds_triplesOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.holds_triplesOf

/-- info: 'OwlRlPr1.Full.Complete.Ctx.list_choice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.list_choice

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ope_elem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ope_elem_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ope_good' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ope_good

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_asymmetricObjectProperty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_asymmetricObjectProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_axiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_axiom

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_classAssertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_classAssertion

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_dataPropertyAssertion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_dataPropertyAssertion

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_dataPropertyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_dataPropertyDomain

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_dataPropertyRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_dataPropertyRange

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_differentIndividuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_differentIndividuals

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_disjointClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_disjointClasses

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_disjointDataProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_disjointDataProperties

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_disjointObjectProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_disjointObjectProperties

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_equivalentClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_equivalentClasses

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_equivalentDataProperties' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_equivalentDataProperties

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_equivalentObjectProperties' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_equivalentObjectProperties

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_functionalDataProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_functionalDataProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_functionalObjectProperty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_functionalObjectProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_hasKey' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_hasKey

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_inverseFunctionalObjectProperty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_inverseFunctionalObjectProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_inverseObjectProperties' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_inverseObjectProperties

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_irreflexiveObjectProperty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_irreflexiveObjectProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_negativeDataPropertyAssertion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_negativeDataPropertyAssertion

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_negativeObjectPropertyAssertion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_negativeObjectPropertyAssertion

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_objectPropertyAssertion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_objectPropertyAssertion

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_objectPropertyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_objectPropertyDomain

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_objectPropertyRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_objectPropertyRange

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_sameIndividual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_sameIndividual

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_subClassOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_subClassOf

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_subDataPropertyOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_subDataPropertyOf

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_subObjectPropertyChainOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_subObjectPropertyChainOf

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_subObjectPropertyOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_subObjectPropertyOf

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_symmetricObjectProperty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_symmetricObjectProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_transitiveObjectProperty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_transitiveObjectProperty

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ce_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ce_sub

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ce_subL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ce_subL

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ce_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ce_super

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ce_superL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ce_superL

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dr_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dr_sub

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dr_subL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dr_subL

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dr_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dr_super

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dr_superL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dr_superL

/-- info: 'OwlRlPr1.Full.Complete.Ctx.goodCEL_of_uses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.goodCEL_of_uses

/-- info: 'OwlRlPr1.Full.Complete.Ctx.goodCE_of_uses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.goodCE_of_uses

/-- info: 'OwlRlPr1.Full.Complete.Ctx.holds_restriction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.holds_restriction

/-- info: 'OwlRlPr1.Full.Complete.Ctx.listSem_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.listSem_of

/-- info: 'OwlRlPr1.Full.Complete.Ctx.nnInt_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.nnInt_cases

/-- info: 'OwlRlPr1.Full.Complete.Ctx.qd_left' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.qd_left

/-- info: 'OwlRlPr1.Full.Complete.Ctx.qd_right' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.qd_right

/-- info: 'OwlRlPr1.Full.Complete.Ctx.toRDFL_ne_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.toRDFL_ne_nil

/-- info: 'OwlRlPr1.Full.Complete.DataRange.arity_of_isRL' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.DataRange.arity_of_isRL

/-- info: 'OwlRlPr1.Full.Complete.Zip2.all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Zip2.all

/-- info: 'OwlRlPr1.Full.Complete.Zip2.all_rev' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Zip2.all_rev

/-- info: 'OwlRlPr1.Full.Complete.Zip2.any' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Zip2.any

/-- info: 'OwlRlPr1.Full.Complete.atMost_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.atMost_one

/-- info: 'OwlRlPr1.Full.Complete.atMost_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.atMost_zero

/-- info: 'OwlRlPr1.Full.Complete.clsMaxdqc1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxdqc1_ap

/-- info: 'OwlRlPr1.Full.Complete.clsMaxdqc2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.clsMaxdqc2_ap

/-- info: 'OwlRlPr1.Full.Complete.single_of_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.single_of_wf

/-- info: 'OwlRlPr1.Full.Complete.D0_ndt' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.D0_ndt

/-- info: 'OwlRlPr1.Full.Complete.D9_extends_Dbar' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.D9_extends_Dbar

/-- info: 'OwlRlPr1.Full.Complete.D9_nonempty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.D9_nonempty

/-- info: 'OwlRlPr1.Full.Complete.D9_lexical' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.D9_lexical

/-- info: 'OwlRlPr1.Full.Complete.Dbar_nonempty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Dbar_nonempty

/-- info: 'OwlRlPr1.Full.Complete.O1e_inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.O1e_inconsistent

/-- info: 'OwlRlPr1.Full.Complete.O1e_inconsistent9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.O1e_inconsistent9

/-- info: 'OwlRlPr1.Full.Complete.Rule.holds_of_body_sub' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Rule.holds_of_body_sub

/-- info: 'OwlRlPr1.Full.Complete.dqc_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dqc_holds

/-- info: 'OwlRlPr1.Full.Complete.ds1_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ds1_false

/-- info: 'OwlRlPr1.Full.Complete.ds1_false_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ds1_false_nonempty

/-- info: 'OwlRlPr1.Full.Complete.finding8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.finding8

/-- info: 'OwlRlPr1.Full.Complete.finding8_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.finding8_data

/-- info: 'OwlRlPr1.Full.Complete.finding8_data_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.finding8_data_nonempty

/-- info: 'OwlRlPr1.Full.Complete.finding8_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.finding8_guarded

/-- info: 'OwlRlPr1.Full.Complete.finding8_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.finding8_nonempty

/-- info: 'OwlRlPr1.Full.Complete.guardedHyp_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.guardedHyp_e

/-- info: 'OwlRlPr1.Full.Complete.hyp8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.hyp8

/-- info: 'OwlRlPr1.Full.Complete.hyp9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.hyp9

/-- info: 'OwlRlPr1.Full.Complete.hypData8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.hypData8

/-- info: 'OwlRlPr1.Full.Complete.hypData9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.hypData9

/-- info: 'OwlRlPr1.Full.Complete.models_RLTheoryGuarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.models_RLTheoryGuarded

/-- info: 'OwlRlPr1.Full.Complete.not_dentails_D0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.not_dentails_D0

/-- info: 'OwlRlPr1.Full.Complete.not_dentails_Dbar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.not_dentails_Dbar

/-- info: 'OwlRlPr1.Full.Complete.not_entails_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.not_entails_guarded

/-- info: 'OwlRlPr1.Full.Complete.not_fresh8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.not_fresh8

/-- info: 'OwlRlPr1.Full.Complete.not_fresh9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.not_fresh9

/-- info: 'OwlRlPr1.Full.Complete.pk_maxqc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pk_maxqc

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedDataRules_false_D8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedDataRules_false_D8

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedDataRules_false_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedDataRules_false_nonempty

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedGuarded_false_D8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedGuarded_false_D8

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedGuarded_false_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedGuarded_false_nonempty

/-- info: 'OwlRlPr1.Full.Complete.pr1Repaired_false_D8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1Repaired_false_D8

/-- info: 'OwlRlPr1.Full.Complete.pr1Repaired_false_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1Repaired_false_nonempty

/-- info: 'OwlRlPr1.Full.Complete.safe_O1e' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.safe_O1e

/-- info: 'OwlRlPr1.Full.Complete.Ctx.NI_resp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.NI_resp

/-- info: 'OwlRlPr1.Full.Complete.Ctx.foex_of_assertions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.foex_of_assertions

/-- info: 'OwlRlPr1.Full.Complete.Ctx.jg_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.jg_model

/-- info: 'OwlRlPr1.Full.Complete.Ctx.keep_nmJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.keep_nmJ

/-- info: 'OwlRlPr1.Full.Complete.Ctx.key_nm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.key_nm

/-- info: 'OwlRlPr1.Full.Complete.Ctx.nmJ_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.nmJ_q

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ok_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ok_of_mem

/-- info: 'OwlRlPr1.Full.Complete.Ctx.reinterp_Jg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.reinterp_Jg

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_hasKey_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_hasKey_lift

/-- info: 'OwlRlPr1.Full.Complete.GuardedNV.k_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.GuardedNV.k_complete

/-- info: 'OwlRlPr1.Full.Complete.GuardedNV.k_dentails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.GuardedNV.k_dentails

/-- info: 'OwlRlPr1.Full.Complete.GuardedNV.k_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.GuardedNV.k_fresh

/-- info: 'OwlRlPr1.Full.Complete.GuardedNV.k_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.GuardedNV.k_hyp

/-- info: 'OwlRlPr1.Full.Complete.GuardedNV.k_not_anonFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.GuardedNV.k_not_anonFree

/-- info: 'OwlRlPr1.Full.Complete.GuardedNV.k_overMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.GuardedNV.k_overMap

/-- info: 'OwlRlPr1.Full.Complete.complete_guarded_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.complete_guarded_gen

/-- info: 'OwlRlPr1.Full.Complete.dtAll_of' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dtAll_of

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedGuardedXY_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedGuardedXY_complete

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedGuarded_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedGuarded_complete

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedGuarded_complete_of_noDatatypeDefinition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedGuarded_complete_of_noDatatypeDefinition

/-- info: 'OwlRlPr1.Full.Complete.prpKeyNamed_ap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.prpKeyNamed_ap

/-- info: 'OwlRlPr1.Full.Complete.rules47K_of' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.rules47K_of

/-- info: 'OwlRlPr1.Full.Complete.Ctx.clsN_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.clsN_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.clsN_resp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.clsN_resp

/-- info: 'OwlRlPr1.Full.Complete.Ctx.cls_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.cls_q

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dpN_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dpN_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dpN_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dpN_resp

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dp_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dp_cases

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dp_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dp_inr

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dp_lit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dp_lit_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dp_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dp_q

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dtDiff_on' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dtDiff_on

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dtEq_on' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dtEq_on

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dtNotType_on' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dtNotType_on

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dtType2_on' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dtType2_on

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dtop_ne_dbot' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dtop_ne_dbot

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dvN_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dvN_resp

/-- info: 'OwlRlPr1.Full.Complete.Ctx.holds_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.holds_append

/-- info: 'OwlRlPr1.Full.Complete.Ctx.holds_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.holds_cons

/-- info: 'OwlRlPr1.Full.Complete.Ctx.holds_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.holds_nil

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ind_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ind_named

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ind_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ind_node

/-- info: 'OwlRlPr1.Full.Complete.Ctx.lit_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.lit_J

/-- info: 'OwlRlPr1.Full.Complete.Ctx.lit_sameAs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.lit_sameAs

/-- info: 'OwlRlPr1.Full.Complete.Ctx.lit_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.lit_value_eq

/-- info: 'OwlRlPr1.Full.Complete.Ctx.named_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.named_J

/-- info: 'OwlRlPr1.Full.Complete.Ctx.opN_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.opN_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.opN_resp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.opN_resp

/-- info: 'OwlRlPr1.Full.Complete.Ctx.op_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.op_q

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ope_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ope_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.ope_q_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.ope_q_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.q_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.q_eq

/-- info: 'OwlRlPr1.Full.Complete.Ctx.q_surj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.q_surj

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_o' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_o

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_o_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_o_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_refl

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_s

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_s_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_s_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_symm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_symm

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rel_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rel_trans

/-- info: 'OwlRlPr1.Full.Complete.Ctx.seq_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.seq_holds

/-- info: 'OwlRlPr1.Full.Complete.Ctx.t4' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.t4

/-- info: 'OwlRlPr1.Full.Complete.Ctx.t5' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.t5

/-- info: 'OwlRlPr1.Full.Complete.Ctx.t6' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.t6

/-- info: 'OwlRlPr1.Full.Complete.Ctx.t7' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.t7

/-- info: 'OwlRlPr1.Full.Complete.Ctx.thing_ne_nothing' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.thing_ne_nothing

/-- info: 'OwlRlPr1.Full.Complete.Ctx.top_ne_bot' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.top_ne_bot

/-- info: 'OwlRlPr1.Full.Complete.Ctx.val_iri' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.val_iri

/-- info: 'OwlRlPr1.Full.Complete.Ctx.val_lit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.val_lit

/-- info: 'OwlRlPr1.Full.Complete.atLeast_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.atLeast_congr

/-- info: 'OwlRlPr1.Full.Complete.atLeast_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.atLeast_inl

/-- info: 'OwlRlPr1.Full.Complete.atMost_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.atMost_congr

/-- info: 'OwlRlPr1.Full.Complete.atMost_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.atMost_inl

/-- info: 'OwlRlPr1.Full.Complete.chain_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.chain_inr

/-- info: 'OwlRlPr1.Full.Complete.chain_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.chain_lift

/-- info: 'OwlRlPr1.Full.Complete.exactly_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.exactly_congr

/-- info: 'OwlRlPr1.Full.Complete.exactly_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.exactly_inl

/-- info: 'OwlRlPr1.Full.Complete.extAll_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.extAll_inl

/-- info: 'OwlRlPr1.Full.Complete.extAny_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.extAny_inl

/-- info: 'OwlRlPr1.Full.Complete.ext_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ext_inl

/-- info: 'OwlRlPr1.Full.Complete.isSubAll_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.isSubAll_mem

/-- info: 'OwlRlPr1.Full.Complete.isSuperAll_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.isSuperAll_mem

/-- info: 'OwlRlPr1.Full.Complete.lefts_of' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lefts_of

/-- info: 'OwlRlPr1.Full.Complete.liftInd_named_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.liftInd_named_not

/-- info: 'OwlRlPr1.Full.Complete.liftInd_named_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.liftInd_named_of

/-- info: 'OwlRlPr1.Full.Complete.lift_cls_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_cls_inl

/-- info: 'OwlRlPr1.Full.Complete.lift_cls_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_cls_inr

/-- info: 'OwlRlPr1.Full.Complete.lift_dpRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_dpRel

/-- info: 'OwlRlPr1.Full.Complete.lift_dp_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_dp_cases

/-- info: 'OwlRlPr1.Full.Complete.lift_dp_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_dp_inl

/-- info: 'OwlRlPr1.Full.Complete.lift_dp_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_dp_inr

/-- info: 'OwlRlPr1.Full.Complete.lift_dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_dr

/-- info: 'OwlRlPr1.Full.Complete.lift_drAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_drAll

/-- info: 'OwlRlPr1.Full.Complete.lift_drAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_drAny

/-- info: 'OwlRlPr1.Full.Complete.lift_dt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_dt

/-- info: 'OwlRlPr1.Full.Complete.lift_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_ind

/-- info: 'OwlRlPr1.Full.Complete.lift_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_lit

/-- info: 'OwlRlPr1.Full.Complete.lift_named_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_named_inl

/-- info: 'OwlRlPr1.Full.Complete.lift_ope_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_ope_cases

/-- info: 'OwlRlPr1.Full.Complete.lift_ope_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_ope_inl

/-- info: 'OwlRlPr1.Full.Complete.lift_ope_inr_l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_ope_inr_l

/-- info: 'OwlRlPr1.Full.Complete.lift_ope_inr_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lift_ope_inr_r

/-- info: 'OwlRlPr1.Full.Complete.nodup_map_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.nodup_map_inl

/-- info: 'OwlRlPr1.Full.Complete.ok_append' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_append

/-- info: 'OwlRlPr1.Full.Complete.ok_dp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_dp

/-- info: 'OwlRlPr1.Full.Complete.ok_dp'' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_dp'

/-- info: 'OwlRlPr1.Full.Complete.ok_dpUses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_dpUses

/-- info: 'OwlRlPr1.Full.Complete.ok_flatMap_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_flatMap_op

/-- info: 'OwlRlPr1.Full.Complete.ok_inds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_inds

/-- info: 'OwlRlPr1.Full.Complete.ok_op' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ok_op

/-- info: 'OwlRlPr1.Full.Complete.sat_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.sat_lift

/-- info: 'OwlRlPr1.Full.Complete.subAll_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.subAll_inr

/-- info: 'OwlRlPr1.Full.Complete.subAny_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.subAny_inr

/-- info: 'OwlRlPr1.Full.Complete.sub_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.sub_inr

/-- info: 'OwlRlPr1.Full.Complete.unlift_pr1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.unlift_pr1

/-- info: 'OwlRlPr1.Full.Complete.usesL_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.usesL_mem

/-- info: 'OwlRlPr1.Full.Complete.wfAll_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.wfAll_mem

/-- info: 'OwlRlPr1.Full.Complete.Axiom.litIn_toRDF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Axiom.litIn_toRDF

/-- info: 'OwlRlPr1.Full.Complete.ClassExpr.litIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ClassExpr.litIn

/-- info: 'OwlRlPr1.Full.Complete.ClassExpr.litInL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ClassExpr.litInL

/-- info: 'OwlRlPr1.Full.Complete.DataRange.litIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.DataRange.litIn

/-- info: 'OwlRlPr1.Full.Complete.DataRange.litInL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.DataRange.litInL

/-- info: 'OwlRlPr1.Full.Complete.LitIn.lits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.LitIn.lits

/-- info: 'OwlRlPr1.Full.Complete.LitIn.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.LitIn.mono

/-- info: 'OwlRlPr1.Full.Complete.litIn_args' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.litIn_args

/-- info: 'OwlRlPr1.Full.Complete.litIn_restriction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.litIn_restriction

/-- info: 'OwlRlPr1.Full.Complete.litIn_seq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.litIn_seq

/-- info: 'OwlRlPr1.Full.Complete.lit_mem_rdf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lit_mem_rdf

/-- info: 'OwlRlPr1.Full.Complete.seq_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.seq_first

/-- info: 'OwlRlPr1.Full.Complete.seq_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.seq_sub

/-- info: 'OwlRlPr1.Full.Complete.Ctx.disjoint_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.disjoint_cases

/-- info: 'OwlRlPr1.Full.Complete.Ctx.listSem_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.listSem_first

/-- info: 'OwlRlPr1.Full.Complete.Zip2.get' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Zip2.get

/-- info: 'OwlRlPr1.Full.Complete.Zip2.length_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Zip2.length_eq

/-- info: 'OwlRlPr1.Full.Complete.allPairs_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.allPairs_of

/-- info: 'OwlRlPr1.Full.Complete.chainPairs_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.chainPairs_mem

/-- info: 'OwlRlPr1.Full.Complete.chain_all_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.chain_all_pairs

/-- info: 'OwlRlPr1.Full.Complete.distinctPairs_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.distinctPairs_of

/-- info: 'OwlRlPr1.Full.Complete.mapIdx_ce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.mapIdx_ce

/-- info: 'OwlRlPr1.Full.Complete.mapIdx_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.mapIdx_getElem

/-- info: 'OwlRlPr1.Full.Complete.mapIdx_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.mapIdx_length

/-- info: 'OwlRlPr1.Full.Complete.onv_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.onv_complete

/-- info: 'OwlRlPr1.Full.Complete.onv_complete_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.onv_complete_data

/-- info: 'OwlRlPr1.Full.Complete.onv_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.onv_fresh

/-- info: 'OwlRlPr1.Full.Complete.onv_repaired2_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.onv_repaired2_hyp

/-- info: 'OwlRlPr1.Full.Complete.onv_repairedData2_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.onv_repairedData2_hyp

/-- info: 'OwlRlPr1.Full.Complete.CompleteHyp.of_repaired2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.CompleteHyp.of_repaired2

/-- info: 'OwlRlPr1.Full.Complete.CoreHyp.of_repairedData2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.CoreHyp.of_repairedData2

/-- info: 'OwlRlPr1.Full.Complete.Ctx.axOK_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.axOK_of_mem

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dr_ext_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dr_ext_iff

/-- info: 'OwlRlPr1.Full.Complete.Ctx.dr_ext_iffL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.dr_ext_iffL

/-- info: 'OwlRlPr1.Full.Complete.Ctx.good_of_typing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.good_of_typing

/-- info: 'OwlRlPr1.Full.Complete.Ctx.j_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.j_model

/-- info: 'OwlRlPr1.Full.Complete.Ctx.o2_assertion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.o2_assertion

/-- info: 'OwlRlPr1.Full.Complete.Ctx.reinterp_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.reinterp_J

/-- info: 'OwlRlPr1.Full.Complete.Ctx.rl_lit_dt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.rl_lit_dt

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_datatypeDefinition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_datatypeDefinition

/-- info: 'OwlRlPr1.Full.Complete.Ctx.sat_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Ctx.sat_of_mem

/-- info: 'OwlRlPr1.Full.Complete.chainPairs_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.chainPairs_cases

/-- info: 'OwlRlPr1.Full.Complete.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.complete

/-- info: 'OwlRlPr1.Full.Complete.complete_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.complete_data

/-- info: 'OwlRlPr1.Full.Complete.complete_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.complete_gen

/-- info: 'OwlRlPr1.Full.Complete.complete_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.complete_on

/-- info: 'OwlRlPr1.Full.Complete.drExtDAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.drExtDAll_iff

/-- info: 'OwlRlPr1.Full.Complete.dtOn_of_on' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.dtOn_of_on

/-- info: 'OwlRlPr1.Full.Complete.filterMap_count_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.filterMap_count_unique

/-- info: 'OwlRlPr1.Full.Complete.inconsistent_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.inconsistent_complete

/-- info: 'OwlRlPr1.Full.Complete.inconsistent_complete_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.inconsistent_complete_all

/-- info: 'OwlRlPr1.Full.Complete.lits_append_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lits_append_left

/-- info: 'OwlRlPr1.Full.Complete.lits_append_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.lits_append_right

/-- info: 'OwlRlPr1.Full.Complete.pr1Repaired2_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1Repaired2_complete

/-- info: 'OwlRlPr1.Full.Complete.pr1Repaired2_complete_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1Repaired2_complete_on

/-- info: 'OwlRlPr1.Full.Complete.pr1Repaired2_of_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1Repaired2_of_sound

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedData2_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedData2_complete

/-- info: 'OwlRlPr1.Full.Complete.pr1RepairedData2_of_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1RepairedData2_of_sound

/-- info: 'OwlRlPr1.Full.Complete.pr1Repaired_complete_of_noDatatypeDefinition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.pr1Repaired_complete_of_noDatatypeDefinition

/-- info: 'OwlRlPr1.Full.Complete.rules47_of_on' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.rules47_of_on

/-- info: 'OwlRlPr1.Full.Complete.AnnAxiom.toRDF_of_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.AnnAxiom.toRDF_of_nil

/-- info: 'OwlRlPr1.Full.Complete.AnnAxiom.toRDF_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.AnnAxiom.toRDF_sub

/-- info: 'OwlRlPr1.Full.Complete.Axiom.dt_of_uses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.Axiom.dt_of_uses

/-- info: 'OwlRlPr1.Full.Complete.ClassExpr.dt_of_uses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ClassExpr.dt_of_uses

/-- info: 'OwlRlPr1.Full.Complete.ClassExpr.dt_of_usesL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ClassExpr.dt_of_usesL

/-- info: 'OwlRlPr1.Full.Complete.DataRange.dt_of_uses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.DataRange.dt_of_uses

/-- info: 'OwlRlPr1.Full.Complete.DataRange.dt_of_usesL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.DataRange.dt_of_usesL

/-- info: 'OwlRlPr1.Full.Complete.axiomsRDF_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.axiomsRDF_cases

/-- info: 'OwlRlPr1.Full.Complete.axiomsRDF_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.axiomsRDF_mem

/-- info: 'OwlRlPr1.Full.Complete.no_dt_dps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.no_dt_dps

/-- info: 'OwlRlPr1.Full.Complete.no_dt_ind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.no_dt_ind

/-- info: 'OwlRlPr1.Full.Complete.no_dt_inds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.no_dt_inds

/-- info: 'OwlRlPr1.Full.Complete.no_dt_ope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.no_dt_ope

/-- info: 'OwlRlPr1.Full.Complete.no_dt_opes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.no_dt_opes

/-- info: 'OwlRlPr1.Full.Complete.rdf_mem_of_axiom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.rdf_mem_of_axiom

/-- info: 'OwlRlPr1.Full.Complete.D8_extends_D0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.D8_extends_D0

/-- info: 'OwlRlPr1.Full.Complete.ds1_mentioned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Complete.ds1_mentioned
