import OwlRlPr1.Bridge.Hyp
import OwlRlPr1.Bridge.Saturate
import OwlRlPr1.Bridge.Finding
import OwlRlPr1.Bridge.Guarded

/-!
# Axiom pins for the bridge

One `#guard_msgs` pin per theorem stated in `OwlRlPr1/Bridge/`, with its
exact `#print axioms` footprint, written by `scripts/bridge_pins.lean`. Every
footprint is a subset of `[propext, Classical.choice, Quot.sound]`; a
`sorry`, a `native_decide` or a new `axiom` changes it and fails the build.
-/

/-- info: 'OwlRlPr1.Bridge.Finding10.Idx.ofList_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Finding10.Idx.ofList_ok

/-- info: 'OwlRlPr1.Bridge.Finding10.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Finding10.accepted

/-- info: 'OwlRlPr1.Bridge.Finding10.closed' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Finding10.closed

/-- info: 'OwlRlPr1.Bridge.Finding10.decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Finding10.decodes

/-- info: 'OwlRlPr1.Bridge.Finding10.not_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Finding10.not_entailed

/-- info: 'OwlRlPr1.Bridge.Finding10.refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Finding10.refused

/-- info: 'OwlRlPr1.Bridge.Idx.build_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Idx.build_all

/-- info: 'OwlRlPr1.Bridge.Idx.build_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Idx.build_mem

/-- info: 'OwlRlPr1.Bridge.Idx.mem_cands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Idx.mem_cands

/-- info: 'OwlRlPr1.Bridge.Idx.ok_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Idx.ok_of_check

/-- info: 'OwlRlPr1.Bridge.LitTable.cls_of_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.cls_of_value

/-- info: 'OwlRlPr1.Bridge.LitTable.freshOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.freshOK_sound

/-- info: 'OwlRlPr1.Bridge.LitTable.mapOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.mapOK_sound

/-- info: 'OwlRlPr1.Bridge.LitTable.ndt_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.ndt_eq

/-- info: 'OwlRlPr1.Bridge.LitTable.separatesCards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.separatesCards

/-- info: 'OwlRlPr1.Bridge.LitTable.value_eq_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.value_eq_iff

/-- info: 'OwlRlPr1.Bridge.LitTable.value_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.value_none

/-- info: 'OwlRlPr1.Bridge.LitTable.value_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.value_some

/-- info: 'OwlRlPr1.Bridge.LitTable.vs_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.LitTable.vs_iff

/-- info: 'OwlRlPr1.Bridge.O1Hyp.of_corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.O1Hyp.of_corrected

/-- info: 'OwlRlPr1.Bridge.RestWalk.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.RestWalk.prefix

/-- info: 'OwlRlPr1.Bridge.Subst.Ext.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Subst.Ext.refl

/-- info: 'OwlRlPr1.Bridge.Subst.Ext.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Subst.Ext.trans

/-- info: 'OwlRlPr1.Bridge.Subst.agree_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Subst.agree_nil

/-- info: 'OwlRlPr1.Bridge.Subst.get_cons_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.Subst.get_cons_self

/-- info: 'OwlRlPr1.Bridge.TablesK.of_guarded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.TablesK.of_guarded

/-- info: 'OwlRlPr1.Bridge.TablesK.of_tables' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.TablesK.of_tables

/-- info: 'OwlRlPr1.Bridge.allTyped_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.allTyped_sound

/-- info: 'OwlRlPr1.Bridge.arm_clsAvf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsAvf

/-- info: 'OwlRlPr1.Bridge.arm_clsHv1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsHv1

/-- info: 'OwlRlPr1.Bridge.arm_clsHv2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsHv2

/-- info: 'OwlRlPr1.Bridge.arm_clsInt1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsInt1

/-- info: 'OwlRlPr1.Bridge.arm_clsInt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsInt2

/-- info: 'OwlRlPr1.Bridge.arm_clsOo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsOo

/-- info: 'OwlRlPr1.Bridge.arm_clsSvf1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsSvf1

/-- info: 'OwlRlPr1.Bridge.arm_clsUni' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_clsUni

/-- info: 'OwlRlPr1.Bridge.arm_eqRepO' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_eqRepO

/-- info: 'OwlRlPr1.Bridge.arm_eqRepP' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_eqRepP

/-- info: 'OwlRlPr1.Bridge.arm_eqRepS' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_eqRepS

/-- info: 'OwlRlPr1.Bridge.arm_eqSym' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_eqSym

/-- info: 'OwlRlPr1.Bridge.arm_eqTrans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_eqTrans

/-- info: 'OwlRlPr1.Bridge.arm_prpInv1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_prpInv1

/-- info: 'OwlRlPr1.Bridge.arm_prpInv2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_prpInv2

/-- info: 'OwlRlPr1.Bridge.arm_prpSymp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_prpSymp

/-- info: 'OwlRlPr1.Bridge.arm_prpTrp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_prpTrp

/-- info: 'OwlRlPr1.Bridge.arm_rdfs11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_rdfs11

/-- info: 'OwlRlPr1.Bridge.arm_rdfs2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_rdfs2

/-- info: 'OwlRlPr1.Bridge.arm_rdfs3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_rdfs3

/-- info: 'OwlRlPr1.Bridge.arm_rdfs5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_rdfs5

/-- info: 'OwlRlPr1.Bridge.arm_rdfs7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_rdfs7

/-- info: 'OwlRlPr1.Bridge.arm_rdfs9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_rdfs9

/-- info: 'OwlRlPr1.Bridge.arm_scmAvf1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmAvf1

/-- info: 'OwlRlPr1.Bridge.arm_scmAvf2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmAvf2

/-- info: 'OwlRlPr1.Bridge.arm_scmDom1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmDom1

/-- info: 'OwlRlPr1.Bridge.arm_scmDom2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmDom2

/-- info: 'OwlRlPr1.Bridge.arm_scmEqc1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmEqc1

/-- info: 'OwlRlPr1.Bridge.arm_scmEqp1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmEqp1

/-- info: 'OwlRlPr1.Bridge.arm_scmRng1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmRng1

/-- info: 'OwlRlPr1.Bridge.arm_scmRng2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmRng2

/-- info: 'OwlRlPr1.Bridge.arm_scmSvf1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmSvf1

/-- info: 'OwlRlPr1.Bridge.arm_scmSvf2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.arm_scmSvf2

/-- info: 'OwlRlPr1.Bridge.cert_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.cert_holds

/-- info: 'OwlRlPr1.Bridge.cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.cert_sound

/-- info: 'OwlRlPr1.Bridge.chain_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.chain_sound

/-- info: 'OwlRlPr1.Bridge.checkAllL_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.checkAllL_sound

/-- info: 'OwlRlPr1.Bridge.checkAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.checkAll_sound

/-- info: 'OwlRlPr1.Bridge.closure_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.closure_model

/-- info: 'OwlRlPr1.Bridge.consCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.consCheck_sound

/-- info: 'OwlRlPr1.Bridge.cons_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.cons_verdict

/-- info: 'OwlRlPr1.Bridge.consistent_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.consistent_tab

/-- info: 'OwlRlPr1.Bridge.decode_voc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.decode_voc

/-- info: 'OwlRlPr1.Bridge.decode_vocab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.decode_vocab

/-- info: 'OwlRlPr1.Bridge.dtCheck_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.dtCheck_at

/-- info: 'OwlRlPr1.Bridge.dtCheck_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.dtCheck_cls

/-- info: 'OwlRlPr1.Bridge.dt_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.dt_holds

/-- info: 'OwlRlPr1.Bridge.entailed_guarded_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.entailed_guarded_tab

/-- info: 'OwlRlPr1.Bridge.entailed_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.entailed_tab

/-- info: 'OwlRlPr1.Bridge.eqRepP_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.eqRepP_ap

/-- info: 'OwlRlPr1.Bridge.eval_herb' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.eval_herb

/-- info: 'OwlRlPr1.Bridge.fixed_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.fixed_holds

/-- info: 'OwlRlPr1.Bridge.gndA_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.gndA_eq

/-- info: 'OwlRlPr1.Bridge.gndT_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.gndT_eq

/-- info: 'OwlRlPr1.Bridge.holds_herb' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.holds_herb

/-- info: 'OwlRlPr1.Bridge.holds_of_long_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.holds_of_long_list

/-- info: 'OwlRlPr1.Bridge.hypCheckGuarded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.hypCheckGuarded_sound

/-- info: 'OwlRlPr1.Bridge.hypCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.hypCheck_sound

/-- info: 'OwlRlPr1.Bridge.idx_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.idx_length

/-- info: 'OwlRlPr1.Bridge.idx_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.idx_ne_nil

/-- info: 'OwlRlPr1.Bridge.inconsistent_guarded_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.inconsistent_guarded_tab

/-- info: 'OwlRlPr1.Bridge.inconsistent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.inconsistent_sound

/-- info: 'OwlRlPr1.Bridge.inconsistent_sound_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.inconsistent_sound_guarded

/-- info: 'OwlRlPr1.Bridge.inconsistent_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.inconsistent_tab

/-- info: 'OwlRlPr1.Bridge.inconsistent_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.inconsistent_verdict

/-- info: 'OwlRlPr1.Bridge.listGo_walk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.listGo_walk

/-- info: 'OwlRlPr1.Bridge.list_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.list_sub

/-- info: 'OwlRlPr1.Bridge.matchAtom_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.matchAtom_complete

/-- info: 'OwlRlPr1.Bridge.matchAtom_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.matchAtom_ext

/-- info: 'OwlRlPr1.Bridge.matchBody_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.matchBody_complete

/-- info: 'OwlRlPr1.Bridge.matchTerm_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.matchTerm_complete

/-- info: 'OwlRlPr1.Bridge.matchTerm_ext' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.matchTerm_ext

/-- info: 'OwlRlPr1.Bridge.mem_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.mem_layer

/-- info: 'OwlRlPr1.Bridge.mem_of_contains_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.mem_of_contains_ofList

/-- info: 'OwlRlPr1.Bridge.mem_of_lookupL' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.mem_of_lookupL

/-- info: 'OwlRlPr1.Bridge.mem_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.mem_pairs

/-- info: 'OwlRlPr1.Bridge.noCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.noCheck_sound

/-- info: 'OwlRlPr1.Bridge.no_corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.no_corrected

/-- info: 'OwlRlPr1.Bridge.no_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.no_verdict

/-- info: 'OwlRlPr1.Bridge.no_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.no_walk

/-- info: 'OwlRlPr1.Bridge.nodeVal_ground' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.nodeVal_ground

/-- info: 'OwlRlPr1.Bridge.nodeVal_herb' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.nodeVal_herb

/-- info: 'OwlRlPr1.Bridge.nodeVal_subst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.nodeVal_subst

/-- info: 'OwlRlPr1.Bridge.not_entailed_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.not_entailed_tab

/-- info: 'OwlRlPr1.Bridge.o1CheckGuarded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.o1CheckGuarded_sound

/-- info: 'OwlRlPr1.Bridge.o1Check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.o1Check_sound

/-- info: 'OwlRlPr1.Bridge.rarm_caxDw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_caxDw

/-- info: 'OwlRlPr1.Bridge.rarm_clsCom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_clsCom

/-- info: 'OwlRlPr1.Bridge.rarm_clsMaxc1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_clsMaxc1

/-- info: 'OwlRlPr1.Bridge.rarm_clsMaxqc1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_clsMaxqc1

/-- info: 'OwlRlPr1.Bridge.rarm_clsMaxqc2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_clsMaxqc2

/-- info: 'OwlRlPr1.Bridge.rarm_clsNothing2' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_clsNothing2

/-- info: 'OwlRlPr1.Bridge.rarm_eqDiff1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_eqDiff1

/-- info: 'OwlRlPr1.Bridge.rarm_prpAsyp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_prpAsyp

/-- info: 'OwlRlPr1.Bridge.rarm_prpIrp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_prpIrp

/-- info: 'OwlRlPr1.Bridge.rarm_prpNpa1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_prpNpa1

/-- info: 'OwlRlPr1.Bridge.rarm_prpNpa2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_prpNpa2

/-- info: 'OwlRlPr1.Bridge.rarm_prpPdw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.rarm_prpPdw

/-- info: 'OwlRlPr1.Bridge.refutation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.refutation_sound

/-- info: 'OwlRlPr1.Bridge.refute_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.refute_fo

/-- info: 'OwlRlPr1.Bridge.refute_fo_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.refute_fo_guarded

/-- info: 'OwlRlPr1.Bridge.refute_step_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.refute_step_sound

/-- info: 'OwlRlPr1.Bridge.resolve_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.resolve_eq

/-- info: 'OwlRlPr1.Bridge.ruleOK_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.ruleOK_holds

/-- info: 'OwlRlPr1.Bridge.schema_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.schema_holds

/-- info: 'OwlRlPr1.Bridge.scmAvf1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmAvf1_ap

/-- info: 'OwlRlPr1.Bridge.scmAvf2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmAvf2_ap

/-- info: 'OwlRlPr1.Bridge.scmDom1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmDom1_ap

/-- info: 'OwlRlPr1.Bridge.scmDom2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmDom2_ap

/-- info: 'OwlRlPr1.Bridge.scmEqc1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmEqc1_ap

/-- info: 'OwlRlPr1.Bridge.scmEqp1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmEqp1_ap

/-- info: 'OwlRlPr1.Bridge.scmRng1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmRng1_ap

/-- info: 'OwlRlPr1.Bridge.scmRng2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmRng2_ap

/-- info: 'OwlRlPr1.Bridge.scmSco_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmSco_ap

/-- info: 'OwlRlPr1.Bridge.scmSpo_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmSpo_ap

/-- info: 'OwlRlPr1.Bridge.scmSvf1_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmSvf1_ap

/-- info: 'OwlRlPr1.Bridge.scmSvf2_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.scmSvf2_ap

/-- info: 'OwlRlPr1.Bridge.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.step_sound

/-- info: 'OwlRlPr1.Bridge.struct_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.struct_holds

/-- info: 'OwlRlPr1.Bridge.tablesK_and_graph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.tablesK_and_graph

/-- info: 'OwlRlPr1.Bridge.tablesK_of_holds' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.tablesK_of_holds

/-- info: 'OwlRlPr1.Bridge.tables_and_graph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.tables_and_graph

/-- info: 'OwlRlPr1.Bridge.voc_nodeVal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.voc_nodeVal

/-- info: 'OwlRlPr1.Bridge.walkBound_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.walkBound_spec

/-- info: 'OwlRlPr1.Bridge.yes_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_ex

/-- info: 'OwlRlPr1.Bridge.yes_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_fo

/-- info: 'OwlRlPr1.Bridge.yes_fo_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_fo_guarded

/-- info: 'OwlRlPr1.Bridge.yes_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_holds

/-- info: 'OwlRlPr1.Bridge.yes_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_sk

/-- info: 'OwlRlPr1.Bridge.yes_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_verdict

/-- info: 'OwlRlPr1.Bridge.yes_verdict_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.yes_verdict_guarded

