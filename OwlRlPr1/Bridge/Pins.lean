import OwlRlPr1.Bridge.Closure

/-!
# Axiom pins for the bridge

One `#guard_msgs` pin per theorem stated in `OwlRlPr1/Bridge/`, with its
exact `#print axioms` footprint, written by `scripts/bridge_pins.lean`. Every
footprint is a subset of `[propext, Classical.choice, Quot.sound]`; a
`sorry`, a `native_decide` or a new `axiom` changes it and fails the build.
-/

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

/-- info: 'OwlRlPr1.Bridge.closure_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.closure_model

/-- info: 'OwlRlPr1.Bridge.dtCheck_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.dtCheck_at

/-- info: 'OwlRlPr1.Bridge.dtCheck_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.dtCheck_cls

/-- info: 'OwlRlPr1.Bridge.dt_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.dt_holds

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

/-- info: 'OwlRlPr1.Bridge.idx_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.idx_length

/-- info: 'OwlRlPr1.Bridge.idx_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.idx_ne_nil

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

/-- info: 'OwlRlPr1.Bridge.mem_of_lookupL' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.mem_of_lookupL

/-- info: 'OwlRlPr1.Bridge.mem_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.mem_pairs

/-- info: 'OwlRlPr1.Bridge.noCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.noCheck_sound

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

/-- info: 'OwlRlPr1.Bridge.resolve_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.resolve_eq

/-- info: 'OwlRlPr1.Bridge.ruleOK_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.ruleOK_holds

/-- info: 'OwlRlPr1.Bridge.schema_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.schema_holds

/-- info: 'OwlRlPr1.Bridge.struct_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.struct_holds

/-- info: 'OwlRlPr1.Bridge.walkBound_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Bridge.walkBound_spec

