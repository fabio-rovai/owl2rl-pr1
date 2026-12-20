import OwlRlPr1.Fragment.Counterexample
import OwlRlPr1.Fragment.Repair

/-!
# Axiom pins

One `#guard_msgs` pin per theorem stated in the library. Each pin records
the exact `#print axioms` footprint; every footprint is a subset of
`[propext, Classical.choice, Quot.sound]`. If a proof is changed to use
`sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`) or a new `axiom`,
its footprint changes, the message no longer matches, and `lake build`
fails. `AxiomAudit.lean` checks every constant of the library, pinned or not.
-/

/-- info: 'OwlRlPr1.PunningFree.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.PunningFree.unique

/-- info: 'OwlRlPr1.FOEntails.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.FOEntails.mono

/-- info: 'OwlRlPr1.FOEntails.strengthen' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.FOEntails.strengthen

/-- info: 'OwlRlPr1.sat_conjList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_conjList

/-- info: 'OwlRlPr1.override_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.override_nil

/-- info: 'OwlRlPr1.override_cons_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.override_cons_self

/-- info: 'OwlRlPr1.override_cons_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.override_cons_upd

/-- info: 'OwlRlPr1.sat_alls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_alls

/-- info: 'OwlRlPr1.sat_exs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_exs

/-- info: 'OwlRlPr1.sat_conjList_atoms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_conjList_atoms

/-- info: 'OwlRlPr1.Term.eval_override' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Term.eval_override

/-- info: 'OwlRlPr1.Atom.holds_override' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Atom.holds_override

/-- info: 'OwlRlPr1.Rule.sat_toFormula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Rule.sat_toFormula

/-- info: 'OwlRlPr1.Node.eval_toTermEx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Node.eval_toTermEx

/-- info: 'OwlRlPr1.sat_atomList_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_atomList_ex

/-- info: 'OwlRlPr1.sat_FOex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_FOex

/-- info: 'OwlRlPr1.sat_FOsk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_FOsk

/-- info: 'OwlRlPr1.sat_FOfree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.sat_FOfree

/-- info: 'OwlRlPr1.FOsk_imp_FOex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.FOsk_imp_FOex

/-- info: 'OwlRlPr1.FOfree_imp_FOex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.FOfree_imp_FOex

/-- info: 'OwlRlPr1.prpKey_one_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.prpKey_one_apply

/-- info: 'OwlRlPr1.eqRepS_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.eqRepS_apply

/-- info: 'OwlRlPr1.prpFp_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.prpFp_apply

/-- info: 'OwlRlPr1.Counterexample.hyp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.hyp

/-- info: 'OwlRlPr1.Counterexample.typing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.typing

/-- info: 'OwlRlPr1.Counterexample.Iw_named_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.Iw_named_exact

/-- info: 'OwlRlPr1.Counterexample.Iw_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.Iw_model

/-- info: 'OwlRlPr1.Counterexample.O1_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.O1_consistent

/-- info: 'OwlRlPr1.Counterexample.not_direct_entailed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.not_direct_entailed

/-- info: 'OwlRlPr1.Counterexample.derive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.derive

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_of

/-- info: 'OwlRlPr1.Counterexample.fo_entailed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_superset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_superset

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_sk_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_sk_of

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_free_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_free_of

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_atom

/-- info: 'OwlRlPr1.Counterexample.hyp_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.hyp_s

/-- info: 'OwlRlPr1.Counterexample.Iws_named_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.Iws_named_exact

/-- info: 'OwlRlPr1.Counterexample.Iws_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.Iws_model

/-- info: 'OwlRlPr1.Counterexample.O1s_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.O1s_consistent

/-- info: 'OwlRlPr1.Counterexample.not_direct_entailed_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.not_direct_entailed_s

/-- info: 'OwlRlPr1.Counterexample.derive_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.derive_s

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_s_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_s_of

/-- info: 'OwlRlPr1.Counterexample.hyp_f' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.hyp_f

/-- info: 'OwlRlPr1.Counterexample.Iwf_named_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.Iwf_named_exact

/-- info: 'OwlRlPr1.Counterexample.Iwf_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.Iwf_model

/-- info: 'OwlRlPr1.Counterexample.O1f_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.O1f_consistent

/-- info: 'OwlRlPr1.Counterexample.not_direct_entailed_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.not_direct_entailed_f

/-- info: 'OwlRlPr1.Counterexample.derive_f' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.derive_f

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_f_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_f_of

/-- info: 'OwlRlPr1.Counterexample.decls_nil_of_assertions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.decls_nil_of_assertions

/-- info: 'OwlRlPr1.Counterexample.only_assertions_untyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.only_assertions_untyped

/-- info: 'OwlRlPr1.Counterexample.O2d_typed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.O2d_typed

/-- info: 'OwlRlPr1.Counterexample.not_direct_entailed_d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.not_direct_entailed_d

/-- info: 'OwlRlPr1.Counterexample.fo_entailed_d_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.fo_entailed_d_of

/-- info: 'OwlRlPr1.Counterexample.pr1_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.pr1_fails

/-- info: 'OwlRlPr1.Counterexample.pr1_fails_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.pr1_fails_strict

/-- info: 'OwlRlPr1.Counterexample.pr1_fails_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.pr1_fails_letter

/-- info: 'OwlRlPr1.Counterexample.pr1_fails_declared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.pr1_fails_declared

/-- info: 'OwlRlPr1.Counterexample.pr1_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Counterexample.pr1_false

/-- info: 'OwlRlPr1.Repair.hyp_n' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.hyp_n

/-- info: 'OwlRlPr1.Repair.repaired_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.repaired_direct

/-- info: 'OwlRlPr1.Repair.repaired_fo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.repaired_fo

/-- info: 'OwlRlPr1.Repair.repaired_direct_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.repaired_direct_s

/-- info: 'OwlRlPr1.Repair.model_sameAs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.model_sameAs

/-- info: 'OwlRlPr1.Repair.eval_rsv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eval_rsv

/-- info: 'OwlRlPr1.Repair.eqRef_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eqRef_holds

/-- info: 'OwlRlPr1.Repair.eqSym_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eqSym_holds

/-- info: 'OwlRlPr1.Repair.eqTrans_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eqTrans_holds

/-- info: 'OwlRlPr1.Repair.eqRepS_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eqRepS_holds

/-- info: 'OwlRlPr1.Repair.eqRepP_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eqRepP_holds

/-- info: 'OwlRlPr1.Repair.eqRepO_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.eqRepO_holds

/-- info: 'OwlRlPr1.Repair.seqDom_ne_cell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.seqDom_ne_cell

/-- info: 'OwlRlPr1.Repair.seqDom_eq_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.seqDom_eq_nil

/-- info: 'OwlRlPr1.Repair.seqDom_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.seqDom_cons

/-- info: 'OwlRlPr1.Repair.hasKey_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.hasKey_unique

/-- info: 'OwlRlPr1.Repair.list_forces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.list_forces

/-- info: 'OwlRlPr1.Repair.uses_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.uses_of_mem

/-- info: 'OwlRlPr1.Repair.typeT_sym' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.typeT_sym

/-- info: 'OwlRlPr1.Repair.propT_obj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.propT_obj

/-- info: 'OwlRlPr1.Repair.prpKey_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.prpKey_holds

/-- info: 'OwlRlPr1.Repair.prpFp_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.prpFp_holds

/-- info: 'OwlRlPr1.Repair.cst_iri_ind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.cst_iri_ind

/-- info: 'OwlRlPr1.Repair.cst_iri_sym' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.cst_iri_sym

/-- info: 'OwlRlPr1.Repair.not_ind_of_pun' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.not_ind_of_pun

/-- info: 'OwlRlPr1.Repair.mem_axiomsRDF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.mem_axiomsRDF

/-- info: 'OwlRlPr1.Repair.mem_axiomsRDF_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.mem_axiomsRDF_of

/-- info: 'OwlRlPr1.Repair.mem_seqTriples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.mem_seqTriples

/-- info: 'OwlRlPr1.Repair.mem_sameChain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.mem_sameChain

/-- info: 'OwlRlPr1.Repair.cst_seqNode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.cst_seqNode

/-- info: 'OwlRlPr1.Repair.anons_nil_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.anons_nil_of_mem

/-- info: 'OwlRlPr1.Repair.named_of_anons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.named_of_anons

/-- info: 'OwlRlPr1.Repair.graph_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.graph_holds

/-- info: 'OwlRlPr1.Repair.cst_iri_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.cst_iri_eq

/-- info: 'OwlRlPr1.Repair.chain_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.chain_eq

/-- info: 'OwlRlPr1.Repair.rule_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.rule_holds

/-- info: 'OwlRlPr1.Repair.repaired_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.repaired_sound

/-- info: 'OwlRlPr1.Repair.repaired_sound_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.repaired_sound_ex

/-- info: 'OwlRlPr1.Repair.repaired_direct_via_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.repaired_direct_via_general

/-- info: 'OwlRlPr1.Repair.counterexample_not_anonFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Repair.counterexample_not_anonFree
