import OwlRlPr1.Full.NonVacuity
import OwlRlPr1.Full.Pinned.DirectSemantics
import OwlRlPr1.Full.Pinned.Rules

/-!
# Axiom pins for the full development

One `#guard_msgs` pin per theorem stated in `OwlRlPr1/Full/` (structure
projections and generated equation lemmas excluded). Each pin records the
exact `#print axioms` footprint; every footprint is a subset of `[propext,
Classical.choice, Quot.sound]`. A `sorry` (`sorryAx`), `native_decide`
(`Lean.ofReduceBool`) or a new `axiom` changes the footprint and fails the
build. `AxiomAudit.lean` checks every constant of the library, pinned or not.
-/

/-- info: 'OwlRlPr1.Full.owl2DatatypeMapIRIs_length' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.owl2DatatypeMapIRIs_length

/-- info: 'OwlRlPr1.Full.rlDatatypes_length' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.rlDatatypes_length

/-- info: 'OwlRlPr1.Full.ClassExpr.extAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.ClassExpr.extAll_iff

/-- info: 'OwlRlPr1.Full.ClassExpr.extAny_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.ClassExpr.extAny_iff

/-- info: 'OwlRlPr1.Full.DEntails.of_inconsistent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.DEntails.of_inconsistent

/-- info: 'OwlRlPr1.Full.DataRange.extAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.DataRange.extAll_iff

/-- info: 'OwlRlPr1.Full.DataRange.extAny_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.DataRange.extAny_iff

/-- info: 'OwlRlPr1.Full.Atom.holds_override' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Atom.holds_override

/-- info: 'OwlRlPr1.Full.FOEntails.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.FOEntails.mono

/-- info: 'OwlRlPr1.Full.FOEntails.strengthen' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.FOEntails.strengthen

/-- info: 'OwlRlPr1.Full.FOfree_imp_FOex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.FOfree_imp_FOex

/-- info: 'OwlRlPr1.Full.FOsk_imp_FOex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.FOsk_imp_FOex

/-- info: 'OwlRlPr1.Full.Head.sat_toFormula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Head.sat_toFormula

/-- info: 'OwlRlPr1.Full.Node.eval_toTermEx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Node.eval_toTermEx

/-- info: 'OwlRlPr1.Full.Rule.sat_toFormula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Rule.sat_toFormula

/-- info: 'OwlRlPr1.Full.Term.eval_override' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Term.eval_override

/-- info: 'OwlRlPr1.Full.override_cons_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.override_cons_self

/-- info: 'OwlRlPr1.Full.override_cons_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.override_cons_upd

/-- info: 'OwlRlPr1.Full.override_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.override_nil

/-- info: 'OwlRlPr1.Full.sat_FOex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_FOex

/-- info: 'OwlRlPr1.Full.sat_FOfree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_FOfree

/-- info: 'OwlRlPr1.Full.sat_FOsk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_FOsk

/-- info: 'OwlRlPr1.Full.sat_alls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_alls

/-- info: 'OwlRlPr1.Full.sat_atomList_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_atomList_ex

/-- info: 'OwlRlPr1.Full.sat_conjList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_conjList

/-- info: 'OwlRlPr1.Full.sat_conjList_atoms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_conjList_atoms

/-- info: 'OwlRlPr1.Full.sat_exs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.sat_exs

/-- info: 'OwlRlPr1.Full.Findings.Ig_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.Ig_model

/-- info: 'OwlRlPr1.Full.Findings.O1d_inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O1d_inconsistent

/-- info: 'OwlRlPr1.Full.Findings.O1g_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O1g_datatypes

/-- info: 'OwlRlPr1.Full.Findings.O1g_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O1g_lits

/-- info: 'OwlRlPr1.Full.Findings.O1h_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O1h_datatypes

/-- info: 'OwlRlPr1.Full.Findings.O1h_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O1h_lits

/-- info: 'OwlRlPr1.Full.Findings.O1h_triples' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O1h_triples

/-- info: 'OwlRlPr1.Full.Findings.O2g_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O2g_datatypes

/-- info: 'OwlRlPr1.Full.Findings.O2g_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.O2g_lits

/-- info: 'OwlRlPr1.Full.Findings.dentails_of_no_axioms' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.dentails_of_no_axioms

/-- info: 'OwlRlPr1.Full.Findings.derive_g' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.derive_g

/-- info: 'OwlRlPr1.Full.Findings.eqRepO_memXY' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.eqRepO_memXY

/-- info: 'OwlRlPr1.Full.Findings.finding1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.finding1

/-- info: 'OwlRlPr1.Full.Findings.finding2_annotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.finding2_annotation

/-- info: 'OwlRlPr1.Full.Findings.finding2_iri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.finding2_iri

/-- info: 'OwlRlPr1.Full.Findings.finding3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.finding3

/-- info: 'OwlRlPr1.Full.Findings.fo_entailed_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.fo_entailed_g

/-- info: 'OwlRlPr1.Full.Findings.guardedHyp_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.guardedHyp_g

/-- info: 'OwlRlPr1.Full.Findings.guardedXY_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.guardedXY_false

/-- info: 'OwlRlPr1.Full.Findings.hyp_ann' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.hyp_ann

/-- info: 'OwlRlPr1.Full.Findings.hyp_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.hyp_d

/-- info: 'OwlRlPr1.Full.Findings.hyp_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.hyp_g

/-- info: 'OwlRlPr1.Full.Findings.hyp_iri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.hyp_iri

/-- info: 'OwlRlPr1.Full.Findings.not_direct_entailed_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.not_direct_entailed_g

/-- info: 'OwlRlPr1.Full.Findings.overMap_of_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.overMap_of_nil

/-- info: 'OwlRlPr1.Full.Findings.pr1_original_false_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.pr1_original_false_any

/-- info: 'OwlRlPr1.Full.Findings.pr1_original_false_only_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.pr1_original_false_only_if

/-- info: 'OwlRlPr1.Full.Findings.prof1_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.prof1_letter

/-- info: 'OwlRlPr1.Full.Findings.prpFp_memXY' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.prpFp_memXY

/-- info: 'OwlRlPr1.Full.Findings.prpKeyXY1_memXY' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.prpKeyXY1_memXY

/-- info: 'OwlRlPr1.Full.Findings.safe_O1d' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.safe_O1d

/-- info: 'OwlRlPr1.Full.Findings.safe_O1h' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Findings.safe_O1h

/-- info: 'OwlRlPr1.Full.NonVacuity.Onv_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.Onv_datatypes

/-- info: 'OwlRlPr1.Full.NonVacuity.Onv_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.Onv_lits

/-- info: 'OwlRlPr1.Full.NonVacuity.caxSco_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.caxSco_apply

/-- info: 'OwlRlPr1.Full.NonVacuity.clsSvf1_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.clsSvf1_apply

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_agree

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_consistent

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_dentails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_dentails

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_fo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_fo

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_repaired_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_repaired_hyp

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_rl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_rl

/-- info: 'OwlRlPr1.Full.NonVacuity.onv_rules_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.onv_rules_satisfiable

/-- info: 'OwlRlPr1.Full.NonVacuity.safe_Onv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.NonVacuity.safe_Onv

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.Interp.conforms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.Interp.conforms

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t1' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t1

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t10

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t3

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t4

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t5

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t6

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t7

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t8

/-- info: 'OwlRlPr1.Full.Pinned.DirectSemantics.t9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.DirectSemantics.t9

/-- info: 'OwlRlPr1.Full.Pinned.Rules.holds_of_tables' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.Rules.holds_of_tables

/-- info: 'OwlRlPr1.Full.Pinned.Rules.models_RLTheory_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.Rules.models_RLTheory_iff

/-- info: 'OwlRlPr1.Full.Pinned.Rules.pinRules_length' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.Rules.pinRules_length

/-- info: 'OwlRlPr1.Full.Pinned.Rules.pinRules_names' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.Rules.pinRules_names

/-- info: 'OwlRlPr1.Full.Pinned.Rules.tables_of_holds' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Pinned.Rules.tables_of_holds

/-- info: 'OwlRlPr1.Full.Port.Iwf_lit_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.Iwf_lit_one

/-- info: 'OwlRlPr1.Full.Port.Iwf_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.Iwf_model

/-- info: 'OwlRlPr1.Full.Port.Iws_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.Iws_lit

/-- info: 'OwlRlPr1.Full.Port.Iws_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.Iws_model

/-- info: 'OwlRlPr1.Full.Port.PR1Original_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.PR1Original_eq

/-- info: 'OwlRlPr1.Full.Port.decls_nil_of_assertions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.decls_nil_of_assertions

/-- info: 'OwlRlPr1.Full.Port.derive_f' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.derive_f

/-- info: 'OwlRlPr1.Full.Port.derive_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.derive_s

/-- info: 'OwlRlPr1.Full.Port.eqRepO_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.eqRepO_apply

/-- info: 'OwlRlPr1.Full.Port.eqRepO_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.eqRepO_mem

/-- info: 'OwlRlPr1.Full.Port.eqRepS_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.eqRepS_apply

/-- info: 'OwlRlPr1.Full.Port.eqRepS_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.eqRepS_mem

/-- info: 'OwlRlPr1.Full.Port.fo_entailed_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.fo_entailed_f

/-- info: 'OwlRlPr1.Full.Port.fo_entailed_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.fo_entailed_s

/-- info: 'OwlRlPr1.Full.Port.hyp_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.hyp_f

/-- info: 'OwlRlPr1.Full.Port.hyp_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.hyp_s

/-- info: 'OwlRlPr1.Full.Port.not_direct_entailed_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.not_direct_entailed_f

/-- info: 'OwlRlPr1.Full.Port.not_direct_entailed_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.not_direct_entailed_s

/-- info: 'OwlRlPr1.Full.Port.only_assertions_untyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.only_assertions_untyped

/-- info: 'OwlRlPr1.Full.Port.pr1_fails_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.pr1_fails_letter

/-- info: 'OwlRlPr1.Full.Port.pr1_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.pr1_false

/-- info: 'OwlRlPr1.Full.Port.pr1_original_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.pr1_original_false

/-- info: 'OwlRlPr1.Full.Port.prpFp_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.prpFp_apply

/-- info: 'OwlRlPr1.Full.Port.prpFp_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.prpFp_mem

/-- info: 'OwlRlPr1.Full.Port.prpKey1_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.prpKey1_apply

/-- info: 'OwlRlPr1.Full.Port.prpKey1_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.prpKey1_mem

/-- info: 'OwlRlPr1.Full.Port.prpKeyXY1_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.prpKeyXY1_apply

/-- info: 'OwlRlPr1.Full.Port.reading_of_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.reading_of_ex

/-- info: 'OwlRlPr1.Full.Port.sk_of_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Port.sk_of_ex

/-- info: 'OwlRlPr1.Full.Ontology.NoPunning.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Ontology.NoPunning.unique

/-- info: 'OwlRlPr1.Full.RLTheory.mem' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.RLTheory.mem

/-- info: 'OwlRlPr1.Full.RLTheoryOn_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.RLTheoryOn_sub

/-- info: 'OwlRlPr1.Full.RuleName.count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.RuleName.count

/-- info: 'OwlRlPr1.Full.RuleName.instOn_inst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.RuleName.instOn_inst

/-- info: 'OwlRlPr1.Full.RuleName.labels' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.RuleName.labels

/-- info: 'OwlRlPr1.Full.SafeModel.T_differentFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_differentFrom

/-- info: 'OwlRlPr1.Full.SafeModel.T_eqc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_eqc

/-- info: 'OwlRlPr1.Full.SafeModel.T_eqp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_eqp

/-- info: 'OwlRlPr1.Full.SafeModel.T_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_none

/-- info: 'OwlRlPr1.Full.SafeModel.T_sameAs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_sameAs

/-- info: 'OwlRlPr1.Full.SafeModel.T_sco' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_sco

/-- info: 'OwlRlPr1.Full.SafeModel.T_spo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_spo

/-- info: 'OwlRlPr1.Full.SafeModel.T_syn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_syn

/-- info: 'OwlRlPr1.Full.SafeModel.T_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.T_type

/-- info: 'OwlRlPr1.Full.SafeModel.avf_object_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.avf_object_free

/-- info: 'OwlRlPr1.Full.SafeModel.cst_bnode' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.cst_bnode

/-- info: 'OwlRlPr1.Full.SafeModel.cst_eq_iri' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.cst_eq_iri

/-- info: 'OwlRlPr1.Full.SafeModel.cst_iri' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.cst_iri

/-- info: 'OwlRlPr1.Full.SafeModel.eval_c' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eval_c

/-- info: 'OwlRlPr1.Full.SafeModel.eval_lit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eval_lit

/-- info: 'OwlRlPr1.Full.SafeModel.eval_v' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eval_v

/-- info: 'OwlRlPr1.Full.SafeModel.eval_var' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eval_var

/-- info: 'OwlRlPr1.Full.SafeModel.eval_vi' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eval_vi

/-- info: 'OwlRlPr1.Full.SafeModel.first_object_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.first_object_free

/-- info: 'OwlRlPr1.Full.SafeModel.freeNode_typeOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.freeNode_typeOK

/-- info: 'OwlRlPr1.Full.SafeModel.freePred_T' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.freePred_T

/-- info: 'OwlRlPr1.Full.SafeModel.holds_tr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.holds_tr

/-- info: 'OwlRlPr1.Full.SafeModel.listGo_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.listGo_first

/-- info: 'OwlRlPr1.Full.SafeModel.list_elem_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.list_elem_free

/-- info: 'OwlRlPr1.Full.SafeModel.mem_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.mem_idx

/-- info: 'OwlRlPr1.Full.SafeModel.onProperty_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.onProperty_free

/-- info: 'OwlRlPr1.Full.SafeModel.pk_allValuesFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_allValuesFrom

/-- info: 'OwlRlPr1.Full.SafeModel.pk_differentFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_differentFrom

/-- info: 'OwlRlPr1.Full.SafeModel.pk_eqc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_eqc

/-- info: 'OwlRlPr1.Full.SafeModel.pk_eqp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_eqp

/-- info: 'OwlRlPr1.Full.SafeModel.pk_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_first

/-- info: 'OwlRlPr1.Full.SafeModel.pk_hasValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_hasValue

/-- info: 'OwlRlPr1.Full.SafeModel.pk_intersectionOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_intersectionOf

/-- info: 'OwlRlPr1.Full.SafeModel.pk_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_none

/-- info: 'OwlRlPr1.Full.SafeModel.pk_onProperty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_onProperty

/-- info: 'OwlRlPr1.Full.SafeModel.pk_oneOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_oneOf

/-- info: 'OwlRlPr1.Full.SafeModel.pk_sameAs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_sameAs

/-- info: 'OwlRlPr1.Full.SafeModel.pk_sco' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_sco

/-- info: 'OwlRlPr1.Full.SafeModel.pk_someValuesFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_someValuesFrom

/-- info: 'OwlRlPr1.Full.SafeModel.pk_spo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_spo

/-- info: 'OwlRlPr1.Full.SafeModel.pk_syn_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_syn_of

/-- info: 'OwlRlPr1.Full.SafeModel.pk_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_type

/-- info: 'OwlRlPr1.Full.SafeModel.pk_unionOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_unionOf

/-- info: 'OwlRlPr1.Full.SafeModel.safe_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.safe_mem

/-- info: 'OwlRlPr1.Full.SafeModel.safe_syn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.safe_syn

/-- info: 'OwlRlPr1.Full.SafeModel.subject_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.subject_free

/-- info: 'OwlRlPr1.Full.SafeModel.tk_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.tk_none

/-- info: 'OwlRlPr1.Full.SafeModel.typeOK_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.typeOK_all

/-- info: 'OwlRlPr1.Full.SafeModel.typeOK_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.typeOK_none

/-- info: 'OwlRlPr1.Full.SafeModel.FO_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.FO_holds

/-- info: 'OwlRlPr1.Full.SafeModel.FOex_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.FOex_holds

/-- info: 'OwlRlPr1.Full.SafeModel.FOsk_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.FOsk_holds

/-- info: 'OwlRlPr1.Full.SafeModel.caxAdc_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.caxAdc_holds

/-- info: 'OwlRlPr1.Full.SafeModel.caxDw_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.caxDw_holds

/-- info: 'OwlRlPr1.Full.SafeModel.caxEqc1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.caxEqc1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.caxEqc2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.caxEqc2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.caxSco_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.caxSco_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsAvf_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsAvf_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsCom_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsCom_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsHv1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsHv1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsHv2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsHv2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsInt1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsInt1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsInt2_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsInt2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsMaxc1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsMaxc1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsMaxc2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsMaxc2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsMaxqc1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsMaxqc1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsMaxqc2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsMaxqc2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsMaxqc3_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsMaxqc3_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsMaxqc4_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsMaxqc4_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsNothing1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsNothing1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsNothing2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsNothing2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsOo_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsOo_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsSvf1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsSvf1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsSvf2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsSvf2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsThing_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsThing_holds

/-- info: 'OwlRlPr1.Full.SafeModel.clsUni_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.clsUni_holds

/-- info: 'OwlRlPr1.Full.SafeModel.dtDiff_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.dtDiff_holds

/-- info: 'OwlRlPr1.Full.SafeModel.dtEq_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.dtEq_holds

/-- info: 'OwlRlPr1.Full.SafeModel.dtNotType_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.dtNotType_holds

/-- info: 'OwlRlPr1.Full.SafeModel.dtType1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.dtType1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.dtType2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.dtType2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqDiff1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqDiff1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqDiff2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqDiff2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqDiff3_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqDiff3_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqRef_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqRef_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqRepO_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqRepO_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqRepP_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqRepP_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqRepS_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqRepS_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqSym_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqSym_holds

/-- info: 'OwlRlPr1.Full.SafeModel.eqTrans_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.eqTrans_holds

/-- info: 'OwlRlPr1.Full.SafeModel.graph_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.graph_holds

/-- info: 'OwlRlPr1.Full.SafeModel.models_RLTheory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.models_RLTheory

/-- info: 'OwlRlPr1.Full.SafeModel.never' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.never

/-- info: 'OwlRlPr1.Full.SafeModel.neverType' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.neverType

/-- info: 'OwlRlPr1.Full.SafeModel.nodeVal_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.nodeVal_self

/-- info: 'OwlRlPr1.Full.SafeModel.not_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.not_entails

/-- info: 'OwlRlPr1.Full.SafeModel.pk_type_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.pk_type_eq

/-- info: 'OwlRlPr1.Full.SafeModel.prpAdp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpAdp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpAp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpAp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpAsyp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpAsyp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpDom_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpDom_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpEqp1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpEqp1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpEqp2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpEqp2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpFp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpFp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpIfp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpIfp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpInv1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpInv1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpInv2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpInv2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpIrp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpIrp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpKey_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpKey_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpNpa1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpNpa1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpNpa2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpNpa2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpPdw_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpPdw_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpRng_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpRng_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpSpo1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpSpo1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpSpo2_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpSpo2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpSymp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpSymp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.prpTrp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.prpTrp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.rules_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.rules_hold

/-- info: 'OwlRlPr1.Full.SafeModel.satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.satisfiable

/-- info: 'OwlRlPr1.Full.SafeModel.scmAvf1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmAvf1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmAvf2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmAvf2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmCls_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmCls_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmDom1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmDom1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmDom2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmDom2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmDp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmDp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmEqc1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmEqc1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmEqc2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmEqc2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmEqp1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmEqp1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmEqp2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmEqp2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmHv_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmHv_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmInt_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmInt_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmOp_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmOp_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmRng1_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmRng1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmRng2_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmRng2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmSco_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmSco_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmSpo_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmSpo_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmSvf1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmSvf1_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmSvf2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmSvf2_holds

/-- info: 'OwlRlPr1.Full.SafeModel.scmUni_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.scmUni_holds

/-- info: 'OwlRlPr1.Full.SafeModel.tk_dt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.tk_dt

/-- info: 'OwlRlPr1.Full.SafeModel.vacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.SafeModel.vacuous

/-- info: 'OwlRlPr1.Full.Ontology.axs_ofAxioms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Ontology.axs_ofAxioms
