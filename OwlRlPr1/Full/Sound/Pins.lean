import OwlRlPr1.Full.Sound.Gaps

/-!
# Axiom pins for the soundness development

One `#guard_msgs` pin per theorem stated in `OwlRlPr1/Full/Sound/`
(structure projections and generated equation lemmas excluded), grouped by
module. Each pin records the exact `#print axioms` footprint; every
footprint is a subset of `[propext, Classical.choice, Quot.sound]`. A
`sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`) or a new
`axiom` changes the footprint and fails the build.
-/

/-! ## OwlRlPr1.Full.Sound.Axioms -/

/-- info: 'OwlRlPr1.Full.Sound.FO_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.FO_holds

/-- info: 'OwlRlPr1.Full.Sound.GH_chainPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GH_chainPairs

/-- info: 'OwlRlPr1.Full.Sound.InOL.of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.InOL.of_mem

/-- info: 'OwlRlPr1.Full.Sound.InOL_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.InOL_of

/-- info: 'OwlRlPr1.Full.Sound.InO_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.InO_of

/-- info: 'OwlRlPr1.Full.Sound.annAxiom_GH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.annAxiom_GH

/-- info: 'OwlRlPr1.Full.Sound.annL_GH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.annL_GH

/-- info: 'OwlRlPr1.Full.Sound.ann_GH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ann_GH

/-- info: 'OwlRlPr1.Full.Sound.ap_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ap_free

/-- info: 'OwlRlPr1.Full.Sound.args_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.args_ce

/-- info: 'OwlRlPr1.Full.Sound.args_ope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.args_ope

/-- info: 'OwlRlPr1.Full.Sound.axFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.axFacts

/-- info: 'OwlRlPr1.Full.Sound.axiomsRDF_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.axiomsRDF_mem

/-- info: 'OwlRlPr1.Full.Sound.ce_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ce_at

/-- info: 'OwlRlPr1.Full.Sound.chain_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.chain_J

/-- info: 'OwlRlPr1.Full.Sound.char_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.char_rdf

/-- info: 'OwlRlPr1.Full.Sound.decl_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.decl_rdf

/-- info: 'OwlRlPr1.Full.Sound.disjointClasses_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.disjointClasses_rdf

/-- info: 'OwlRlPr1.Full.Sound.disjointRDF_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.disjointRDF_other

/-- info: 'OwlRlPr1.Full.Sound.distinct_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.distinct_map

/-- info: 'OwlRlPr1.Full.Sound.dp_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dp_iff

/-- info: 'OwlRlPr1.Full.Sound.dp_incl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dp_incl

/-- info: 'OwlRlPr1.Full.Sound.dps_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dps_good

/-- info: 'OwlRlPr1.Full.Sound.dr_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dr_at

/-- info: 'OwlRlPr1.Full.Sound.dt_typ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dt_typ

/-- info: 'OwlRlPr1.Full.Sound.equiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.equiv_iff

/-- info: 'OwlRlPr1.Full.Sound.equivalentClasses_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.equivalentClasses_rdf

/-- info: 'OwlRlPr1.Full.Sound.free_owl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.free_owl

/-- info: 'OwlRlPr1.Full.Sound.getElem?_of_map_nv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.getElem?_of_map_nv

/-- info: 'OwlRlPr1.Full.Sound.graph_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.graph_holds

/-- info: 'OwlRlPr1.Full.Sound.header_GH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.header_GH

/-- info: 'OwlRlPr1.Full.Sound.ind_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ind_ok

/-- info: 'OwlRlPr1.Full.Sound.mapIdx_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mapIdx_length

/-- info: 'OwlRlPr1.Full.Sound.map_dt_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.map_dt_ok

/-- info: 'OwlRlPr1.Full.Sound.mem_dpUses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mem_dpUses

/-- info: 'OwlRlPr1.Full.Sound.mem_flatMap_uses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mem_flatMap_uses

/-- info: 'OwlRlPr1.Full.Sound.nv_gen_ax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nv_gen_ax

/-- info: 'OwlRlPr1.Full.Sound.objectPropertyAxiom_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.objectPropertyAxiom_rdf

/-- info: 'OwlRlPr1.Full.Sound.ope_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_at

/-- info: 'OwlRlPr1.Full.Sound.ope_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_iff

/-- info: 'OwlRlPr1.Full.Sound.ope_incl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_incl

/-- info: 'OwlRlPr1.Full.Sound.ope_use' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_use

/-- info: 'OwlRlPr1.Full.Sound.opes_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.opes_good

/-- info: 'OwlRlPr1.Full.Sound.otherAxiom_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.otherAxiom_rdf

/-- info: 'OwlRlPr1.Full.Sound.pk_annotatedProperty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_annotatedProperty

/-- info: 'OwlRlPr1.Full.Sound.pk_annotatedSource' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_annotatedSource

/-- info: 'OwlRlPr1.Full.Sound.pk_annotatedTarget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_annotatedTarget

/-- info: 'OwlRlPr1.Full.Sound.pk_builtin_ap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_builtin_ap

/-- info: 'OwlRlPr1.Full.Sound.pk_imports' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_imports

/-- info: 'OwlRlPr1.Full.Sound.pk_versionIRI' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_versionIRI

/-- info: 'OwlRlPr1.Full.Sound.reifyAll_GH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.reifyAll_GH

/-- info: 'OwlRlPr1.Full.Sound.subClassOf_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.subClassOf_rdf

/-- info: 'OwlRlPr1.Full.Sound.two_ope_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.two_ope_rdf

/-- info: 'OwlRlPr1.Full.Sound.type_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.type_top


/-! ## OwlRlPr1.Full.Sound.Basic -/

/-- info: 'OwlRlPr1.Full.Sound.Tm_ent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Tm_ent

/-- info: 'OwlRlPr1.Full.Sound.Tm_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Tm_free

/-- info: 'OwlRlPr1.Full.Sound.Tm_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Tm_prop

/-- info: 'OwlRlPr1.Full.Sound.cext1Ent_thing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.cext1Ent_thing

/-- info: 'OwlRlPr1.Full.Sound.isDataPropI_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isDataPropI_user

/-- info: 'OwlRlPr1.Full.Sound.isDataProp_not_obj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isDataProp_not_obj

/-- info: 'OwlRlPr1.Full.Sound.isObjPropI_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isObjPropI_user

/-- info: 'OwlRlPr1.Full.Sound.isObjProp_not_data' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isObjProp_not_data

/-- info: 'OwlRlPr1.Full.Sound.isProp_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isProp_cases

/-- info: 'OwlRlPr1.Full.Sound.listVal_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.listVal_cons

/-- info: 'OwlRlPr1.Full.Sound.listVal_eq_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.listVal_eq_nil

/-- info: 'OwlRlPr1.Full.Sound.listVal_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.listVal_inj

/-- info: 'OwlRlPr1.Full.Sound.listVal_ne_nil_lst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.listVal_ne_nil_lst

/-- info: 'OwlRlPr1.Full.Sound.litVal_nn01' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.litVal_nn01

/-- info: 'OwlRlPr1.Full.Sound.litVal_of_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.litVal_of_value

/-- info: 'OwlRlPr1.Full.Sound.litVal_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.litVal_some

/-- info: 'OwlRlPr1.Full.Sound.mk_adc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_adc

/-- info: 'OwlRlPr1.Full.Sound.mk_adp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_adp

/-- info: 'OwlRlPr1.Full.Sound.mk_allDiff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_allDiff

/-- info: 'OwlRlPr1.Full.Sound.mk_annotation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_annotation

/-- info: 'OwlRlPr1.Full.Sound.mk_annotationProperty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_annotationProperty

/-- info: 'OwlRlPr1.Full.Sound.mk_asyp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_asyp

/-- info: 'OwlRlPr1.Full.Sound.mk_axiom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_axiom

/-- info: 'OwlRlPr1.Full.Sound.mk_cls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_cls

/-- info: 'OwlRlPr1.Full.Sound.mk_dataProp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_dataProp

/-- info: 'OwlRlPr1.Full.Sound.mk_datatype' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_datatype

/-- info: 'OwlRlPr1.Full.Sound.mk_fp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_fp

/-- info: 'OwlRlPr1.Full.Sound.mk_ifp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_ifp

/-- info: 'OwlRlPr1.Full.Sound.mk_irp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_irp

/-- info: 'OwlRlPr1.Full.Sound.mk_named' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_named

/-- info: 'OwlRlPr1.Full.Sound.mk_nothing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_nothing

/-- info: 'OwlRlPr1.Full.Sound.mk_npa' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_npa

/-- info: 'OwlRlPr1.Full.Sound.mk_objProp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_objProp

/-- info: 'OwlRlPr1.Full.Sound.mk_ontology' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_ontology

/-- info: 'OwlRlPr1.Full.Sound.mk_rdf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_rdf

/-- info: 'OwlRlPr1.Full.Sound.mk_rdfs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_rdfs

/-- info: 'OwlRlPr1.Full.Sound.mk_restriction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_restriction

/-- info: 'OwlRlPr1.Full.Sound.mk_symp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_symp

/-- info: 'OwlRlPr1.Full.Sound.mk_thing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_thing

/-- info: 'OwlRlPr1.Full.Sound.mk_trp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_trp

/-- info: 'OwlRlPr1.Full.Sound.mk_user' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_user

/-- info: 'OwlRlPr1.Full.Sound.mk_xsd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mk_xsd

/-- info: 'OwlRlPr1.Full.Sound.nn_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nn_le_one

/-- info: 'OwlRlPr1.Full.Sound.nonMeta_of_ne_ent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nonMeta_of_ne_ent

/-- info: 'OwlRlPr1.Full.Sound.pextI_data' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pextI_data

/-- info: 'OwlRlPr1.Full.Sound.pextI_obj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pextI_obj

/-- info: 'OwlRlPr1.Full.Sound.pext_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pext_data

/-- info: 'OwlRlPr1.Full.Sound.pext_obj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pext_obj

/-- info: 'OwlRlPr1.Full.Sound.pext_subj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pext_subj

/-- info: 'OwlRlPr1.Full.Sound.pk_aprop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_aprop

/-- info: 'OwlRlPr1.Full.Sound.pk_avf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_avf

/-- info: 'OwlRlPr1.Full.Sound.pk_com' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_com

/-- info: 'OwlRlPr1.Full.Sound.pk_diff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_diff

/-- info: 'OwlRlPr1.Full.Sound.pk_distinctMembers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_distinctMembers

/-- info: 'OwlRlPr1.Full.Sound.pk_dom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_dom

/-- info: 'OwlRlPr1.Full.Sound.pk_dw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_dw

/-- info: 'OwlRlPr1.Full.Sound.pk_eqc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_eqc

/-- info: 'OwlRlPr1.Full.Sound.pk_eqp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_eqp

/-- info: 'OwlRlPr1.Full.Sound.pk_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_first

/-- info: 'OwlRlPr1.Full.Sound.pk_hv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_hv

/-- info: 'OwlRlPr1.Full.Sound.pk_int' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_int

/-- info: 'OwlRlPr1.Full.Sound.pk_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_inv

/-- info: 'OwlRlPr1.Full.Sound.pk_key' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_key

/-- info: 'OwlRlPr1.Full.Sound.pk_maxc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_maxc

/-- info: 'OwlRlPr1.Full.Sound.pk_maxqc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_maxqc

/-- info: 'OwlRlPr1.Full.Sound.pk_members' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_members

/-- info: 'OwlRlPr1.Full.Sound.pk_onClass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_onClass

/-- info: 'OwlRlPr1.Full.Sound.pk_onDR' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_onDR

/-- info: 'OwlRlPr1.Full.Sound.pk_onProp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_onProp

/-- info: 'OwlRlPr1.Full.Sound.pk_oneOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_oneOf

/-- info: 'OwlRlPr1.Full.Sound.pk_pca' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_pca

/-- info: 'OwlRlPr1.Full.Sound.pk_pdw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_pdw

/-- info: 'OwlRlPr1.Full.Sound.pk_rest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_rest

/-- info: 'OwlRlPr1.Full.Sound.pk_rng' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_rng

/-- info: 'OwlRlPr1.Full.Sound.pk_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_same

/-- info: 'OwlRlPr1.Full.Sound.pk_sco' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_sco

/-- info: 'OwlRlPr1.Full.Sound.pk_spo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_spo

/-- info: 'OwlRlPr1.Full.Sound.pk_src' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_src

/-- info: 'OwlRlPr1.Full.Sound.pk_svf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_svf

/-- info: 'OwlRlPr1.Full.Sound.pk_tgtI' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_tgtI

/-- info: 'OwlRlPr1.Full.Sound.pk_tgtV' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_tgtV

/-- info: 'OwlRlPr1.Full.Sound.pk_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_type

/-- info: 'OwlRlPr1.Full.Sound.pk_uni' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_uni

/-- info: 'OwlRlPr1.Full.Sound.pk_user' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pk_user

/-- info: 'OwlRlPr1.Full.Sound.typ_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_ce

/-- info: 'OwlRlPr1.Full.Sound.typ_dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_dr

/-- info: 'OwlRlPr1.Full.Sound.typ_meta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_meta

/-- info: 'OwlRlPr1.Full.Sound.typ_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_none

/-- info: 'OwlRlPr1.Full.Sound.typ_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_nothing

/-- info: 'OwlRlPr1.Full.Sound.typ_of_nonMeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_of_nonMeta

/-- info: 'OwlRlPr1.Full.Sound.typ_thing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_thing

/-- info: 'OwlRlPr1.Full.Sound.valIRI_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_cases

/-- info: 'OwlRlPr1.Full.Sound.valIRI_ent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_ent

/-- info: 'OwlRlPr1.Full.Sound.valIRI_inj_ind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_inj_ind

/-- info: 'OwlRlPr1.Full.Sound.valIRI_owl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_owl

/-- info: 'OwlRlPr1.Full.Sound.valIRI_rdf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_rdf

/-- info: 'OwlRlPr1.Full.Sound.valIRI_rdfs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_rdfs

/-- info: 'OwlRlPr1.Full.Sound.valIRI_res' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_res

/-- info: 'OwlRlPr1.Full.Sound.valIRI_xsd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_xsd


/-! ## OwlRlPr1.Full.Sound.Gaps -/

/-- info: 'OwlRlPr1.Full.Sound.Gap.D01_not_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.D01_not_separates

/-- info: 'OwlRlPr1.Full.Sound.Gap.Dnil_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.Dnil_separates

/-- info: 'OwlRlPr1.Full.Sound.Gap.Ic_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.Ic_model

/-- info: 'OwlRlPr1.Full.Sound.Gap.Ir_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.Ir_model

/-- info: 'OwlRlPr1.Full.Sound.Gap.O1c_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O1c_datatypes

/-- info: 'OwlRlPr1.Full.Sound.Gap.O1c_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O1c_lits

/-- info: 'OwlRlPr1.Full.Sound.Gap.O1c_reservedOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O1c_reservedOK

/-- info: 'OwlRlPr1.Full.Sound.Gap.O1r_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O1r_datatypes

/-- info: 'OwlRlPr1.Full.Sound.Gap.O1r_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O1r_lits

/-- info: 'OwlRlPr1.Full.Sound.Gap.O1r_not_reservedOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O1r_not_reservedOK

/-- info: 'OwlRlPr1.Full.Sound.Gap.O2c_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O2c_datatypes

/-- info: 'OwlRlPr1.Full.Sound.Gap.O2c_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O2c_lits

/-- info: 'OwlRlPr1.Full.Sound.Gap.O2r_datatypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O2r_datatypes

/-- info: 'OwlRlPr1.Full.Sound.Gap.O2r_lits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.O2r_lits

/-- info: 'OwlRlPr1.Full.Sound.Gap.atMost1_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.atMost1_false

/-- info: 'OwlRlPr1.Full.Sound.Gap.clsMaxc1_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.clsMaxc1_apply

/-- info: 'OwlRlPr1.Full.Sound.Gap.dataHyp_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.dataHyp_c

/-- info: 'OwlRlPr1.Full.Sound.Gap.dataHyp_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.dataHyp_r

/-- info: 'OwlRlPr1.Full.Sound.Gap.dtEq_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.dtEq_apply

/-- info: 'OwlRlPr1.Full.Sound.Gap.gapA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.gapA

/-- info: 'OwlRlPr1.Full.Sound.Gap.gapB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.gapB

/-- info: 'OwlRlPr1.Full.Sound.Gap.fo_entailed_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.fo_entailed_c

/-- info: 'OwlRlPr1.Full.Sound.Gap.fo_entailed_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.fo_entailed_r

/-- info: 'OwlRlPr1.Full.Sound.Gap.fo_inconsistent_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.fo_inconsistent_c

/-- info: 'OwlRlPr1.Full.Sound.Gap.guardedHyp_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.guardedHyp_c

/-- info: 'OwlRlPr1.Full.Sound.Gap.guardedHyp_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.guardedHyp_r

/-- info: 'OwlRlPr1.Full.Sound.Gap.hyp_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.hyp_c

/-- info: 'OwlRlPr1.Full.Sound.Gap.hyp_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.hyp_r

/-- info: 'OwlRlPr1.Full.Sound.Gap.nn_values' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.nn_values

/-- info: 'OwlRlPr1.Full.Sound.Gap.not_direct_entailed_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.not_direct_entailed_c

/-- info: 'OwlRlPr1.Full.Sound.Gap.not_direct_entailed_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.not_direct_entailed_r

/-- info: 'OwlRlPr1.Full.Sound.Gap.pr1Sound_hyp_onv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.pr1Sound_hyp_onv

/-- info: 'OwlRlPr1.Full.Sound.Gap.reservedUse_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.reservedUse_iff

/-- info: 'OwlRlPr1.Full.Sound.Gap.reservedOK_iff_sec5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.reservedOK_iff_sec5

/-- info: 'OwlRlPr1.Full.Sound.Gap.xsdNNILex_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.xsdNNILex_examples

/-- info: 'OwlRlPr1.Full.Sound.Gap.separates_of_coincides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.separates_of_coincides

/-- info: 'OwlRlPr1.Full.Sound.Gap.Dnni_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.Dnni_contains

/-- info: 'OwlRlPr1.Full.Sound.Gap.Dnni_coincides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.Dnni_coincides

/-- info: 'OwlRlPr1.Full.Sound.Gap.pr1Sound_hyp_Dnni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Gap.pr1Sound_hyp_Dnni


/-! ## OwlRlPr1.Full.Sound.Good -/

/-- info: 'OwlRlPr1.Full.Sound.GoodAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GoodAll_iff

/-- info: 'OwlRlPr1.Full.Sound.GoodDRAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GoodDRAll_iff

/-- info: 'OwlRlPr1.Full.Sound.InO.sub2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.InO.sub2

/-- info: 'OwlRlPr1.Full.Sound.InOL.head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.InOL.head

/-- info: 'OwlRlPr1.Full.Sound.InOL.tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.InOL.tail

/-- info: 'OwlRlPr1.Full.Sound.IndOK.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.IndOK.eq

/-- info: 'OwlRlPr1.Full.Sound.arity_rl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.arity_rl

/-- info: 'OwlRlPr1.Full.Sound.atMost0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.atMost0

/-- info: 'OwlRlPr1.Full.Sound.atMost1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.atMost1

/-- info: 'OwlRlPr1.Full.Sound.builtin_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.builtin_ap

/-- info: 'OwlRlPr1.Full.Sound.builtin_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.builtin_cls

/-- info: 'OwlRlPr1.Full.Sound.builtin_dp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.builtin_dp

/-- info: 'OwlRlPr1.Full.Sound.builtin_dt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.builtin_dt

/-- info: 'OwlRlPr1.Full.Sound.builtin_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.builtin_ind

/-- info: 'OwlRlPr1.Full.Sound.builtin_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.builtin_op

/-- info: 'OwlRlPr1.Full.Sound.cls_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.cls_good

/-- info: 'OwlRlPr1.Full.Sound.cxAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.cxAll_iff

/-- info: 'OwlRlPr1.Full.Sound.cxAny_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.cxAny_iff

/-- info: 'OwlRlPr1.Full.Sound.dhv_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dhv_good

/-- info: 'OwlRlPr1.Full.Sound.dpRel_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dpRel_single

/-- info: 'OwlRlPr1.Full.Sound.dp_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dp_good

/-- info: 'OwlRlPr1.Full.Sound.dp_rel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dp_rel

/-- info: 'OwlRlPr1.Full.Sound.drAll_good' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.drAll_good

/-- info: 'OwlRlPr1.Full.Sound.drWfAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.drWfAll_iff

/-- info: 'OwlRlPr1.Full.Sound.dr_good' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dr_good

/-- info: 'OwlRlPr1.Full.Sound.dxAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dxAll_iff

/-- info: 'OwlRlPr1.Full.Sound.dxAny_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dxAny_iff

/-- info: 'OwlRlPr1.Full.Sound.dx_dat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dx_dat

/-- info: 'OwlRlPr1.Full.Sound.dx_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dx_iff

/-- info: 'OwlRlPr1.Full.Sound.equivAll_subsup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.equivAll_subsup

/-- info: 'OwlRlPr1.Full.Sound.equiv_subsup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.equiv_subsup

/-- info: 'OwlRlPr1.Full.Sound.ext1_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ext1_good

/-- info: 'OwlRlPr1.Full.Sound.ext1_goodDR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ext1_goodDR

/-- info: 'OwlRlPr1.Full.Sound.filler_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.filler_good

/-- info: 'OwlRlPr1.Full.Sound.goodAny_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.goodAny_obj

/-- info: 'OwlRlPr1.Full.Sound.goodDR_isRL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.goodDR_isRL

/-- info: 'OwlRlPr1.Full.Sound.good_cls_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_cls_obj

/-- info: 'OwlRlPr1.Full.Sound.good_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_equiv

/-- info: 'OwlRlPr1.Full.Sound.good_nonMeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_nonMeta

/-- info: 'OwlRlPr1.Full.Sound.good_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_obj

/-- info: 'OwlRlPr1.Full.Sound.good_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_sub

/-- info: 'OwlRlPr1.Full.Sound.good_subAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_subAll

/-- info: 'OwlRlPr1.Full.Sound.good_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_super

/-- info: 'OwlRlPr1.Full.Sound.good_superAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.good_superAll

/-- info: 'OwlRlPr1.Full.Sound.hv_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.hv_good

/-- info: 'OwlRlPr1.Full.Sound.ind_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ind_good

/-- info: 'OwlRlPr1.Full.Sound.isDataProp_valIRI' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isDataProp_valIRI

/-- info: 'OwlRlPr1.Full.Sound.isEquivAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isEquivAll_iff

/-- info: 'OwlRlPr1.Full.Sound.isObjProp_valIRI' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isObjProp_valIRI

/-- info: 'OwlRlPr1.Full.Sound.isRLAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isRLAll_iff

/-- info: 'OwlRlPr1.Full.Sound.isSubAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isSubAll_iff

/-- info: 'OwlRlPr1.Full.Sound.isSuperAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isSuperAll_iff

/-- info: 'OwlRlPr1.Full.Sound.isThing_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.isThing_eq

/-- info: 'OwlRlPr1.Full.Sound.maxSem_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.maxSem_of

/-- info: 'OwlRlPr1.Full.Sound.maxSem_of_dat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.maxSem_of_dat

/-- info: 'OwlRlPr1.Full.Sound.nonMeta_valCE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nonMeta_valCE

/-- info: 'OwlRlPr1.Full.Sound.nonMeta_valDR' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nonMeta_valDR

/-- info: 'OwlRlPr1.Full.Sound.not_reserved_of' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.not_reserved_of

/-- info: 'OwlRlPr1.Full.Sound.oneOf_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.oneOf_good

/-- info: 'OwlRlPr1.Full.Sound.ope_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_good

/-- info: 'OwlRlPr1.Full.Sound.ope_rel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_rel

/-- info: 'OwlRlPr1.Full.Sound.single_of_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.single_of_wf

/-- info: 'OwlRlPr1.Full.Sound.subAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.subAll_ok

/-- info: 'OwlRlPr1.Full.Sound.subAny_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.subAny_ok

/-- info: 'OwlRlPr1.Full.Sound.sub_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.sub_ok

/-- info: 'OwlRlPr1.Full.Sound.supAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.supAll_ok

/-- info: 'OwlRlPr1.Full.Sound.sup_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.sup_ok

/-- info: 'OwlRlPr1.Full.Sound.typ_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_good

/-- info: 'OwlRlPr1.Full.Sound.typ_goodDR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_goodDR

/-- info: 'OwlRlPr1.Full.Sound.valIRI_of_use' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_of_use

/-- info: 'OwlRlPr1.Full.Sound.wfAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.wfAll_iff


/-! ## OwlRlPr1.Full.Sound.Graph -/

/-- info: 'OwlRlPr1.Full.Sound.Elts.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.Elts.append

/-- info: 'OwlRlPr1.Full.Sound.GH_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GH_append

/-- info: 'OwlRlPr1.Full.Sound.GH_append_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GH_append_iff

/-- info: 'OwlRlPr1.Full.Sound.GH_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GH_cons

/-- info: 'OwlRlPr1.Full.Sound.GH_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GH_nil

/-- info: 'OwlRlPr1.Full.Sound.GH_triplesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.GH_triplesOf

/-- info: 'OwlRlPr1.Full.Sound.ceL_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ceL_eq

/-- info: 'OwlRlPr1.Full.Sound.ceL_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ceL_rdf

/-- info: 'OwlRlPr1.Full.Sound.ce_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ce_rdf

/-- info: 'OwlRlPr1.Full.Sound.drL_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.drL_eq

/-- info: 'OwlRlPr1.Full.Sound.drL_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.drL_rdf

/-- info: 'OwlRlPr1.Full.Sound.dr_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dr_rdf

/-- info: 'OwlRlPr1.Full.Sound.inds_elts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.inds_elts

/-- info: 'OwlRlPr1.Full.Sound.iris_elts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.iris_elts

/-- info: 'OwlRlPr1.Full.Sound.locate_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.locate_child

/-- info: 'OwlRlPr1.Full.Sound.locate_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.locate_cons

/-- info: 'OwlRlPr1.Full.Sound.locate_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.locate_ne_nil

/-- info: 'OwlRlPr1.Full.Sound.map_fst_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.map_fst_of

/-- info: 'OwlRlPr1.Full.Sound.nv_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nv_cell

/-- info: 'OwlRlPr1.Full.Sound.nv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nv_gen

/-- info: 'OwlRlPr1.Full.Sound.nv_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nv_ind

/-- info: 'OwlRlPr1.Full.Sound.nv_iri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nv_iri

/-- info: 'OwlRlPr1.Full.Sound.nv_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.nv_lit

/-- info: 'OwlRlPr1.Full.Sound.opeL_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.opeL_rdf

/-- info: 'OwlRlPr1.Full.Sound.ope_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.ope_rdf

/-- info: 'OwlRlPr1.Full.Sound.restr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.restr_ok

/-- info: 'OwlRlPr1.Full.Sound.seq_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.seq_at

/-- info: 'OwlRlPr1.Full.Sound.seq_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.seq_ok

/-- info: 'OwlRlPr1.Full.Sound.typ_class_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_class_of

/-- info: 'OwlRlPr1.Full.Sound.valIRI_of_objPropI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_of_objPropI


/-! ## OwlRlPr1.Full.Sound.Main -/

/-- info: 'OwlRlPr1.Full.Sound.pr1Sound_iff_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pr1Sound_iff_complete

/-- info: 'OwlRlPr1.Full.Sound.pr1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pr1_sound

/-- info: 'OwlRlPr1.Full.Sound.pr1Data_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pr1Data_sound

/-- info: 'OwlRlPr1.Full.Sound.pr1Guarded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.pr1Guarded_sound

/-- info: 'OwlRlPr1.Full.Sound.sound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.sound_of


/-! ## OwlRlPr1.Full.Sound.Model -/

/-- info: 'OwlRlPr1.Full.nnInt_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms OwlRlPr1.Full.nnInt_eq


/-! ## OwlRlPr1.Full.Sound.ReadBack -/

/-- info: 'OwlRlPr1.Full.Sound.axiomsRDF_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.axiomsRDF_sub

/-- info: 'OwlRlPr1.Full.Sound.chainPairs_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.chainPairs_mem

/-- info: 'OwlRlPr1.Full.Sound.chain_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.chain_eq

/-- info: 'OwlRlPr1.Full.Sound.class_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.class_ok

/-- info: 'OwlRlPr1.Full.Sound.cst_nob' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.cst_nob

/-- info: 'OwlRlPr1.Full.Sound.dataProp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dataProp_ok

/-- info: 'OwlRlPr1.Full.Sound.decl_of_use' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.decl_of_use

/-- info: 'OwlRlPr1.Full.Sound.holds2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.holds2_of

/-- info: 'OwlRlPr1.Full.Sound.mains_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mains_mem

/-- info: 'OwlRlPr1.Full.Sound.objProp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.objProp_ok

/-- info: 'OwlRlPr1.Full.Sound.prop_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prop_decl

/-- info: 'OwlRlPr1.Full.Sound.readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.readback

/-- info: 'OwlRlPr1.Full.Sound.use_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.use_mem

/-- info: 'OwlRlPr1.Full.Sound.valIRI_obj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valIRI_obj


/-! ## OwlRlPr1.Full.Sound.Rules -/

/-- info: 'OwlRlPr1.Full.Sound.LIST_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.LIST_val

/-- info: 'OwlRlPr1.Full.Sound.avf_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.avf_cx

/-- info: 'OwlRlPr1.Full.Sound.body_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.body_atom

/-- info: 'OwlRlPr1.Full.Sound.caxAdc_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.caxAdc_holds

/-- info: 'OwlRlPr1.Full.Sound.caxDw_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.caxDw_holds

/-- info: 'OwlRlPr1.Full.Sound.caxEqc1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.caxEqc1_holds

/-- info: 'OwlRlPr1.Full.Sound.caxEqc2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.caxEqc2_holds

/-- info: 'OwlRlPr1.Full.Sound.caxSco_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.caxSco_holds

/-- info: 'OwlRlPr1.Full.Sound.chainRel_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.chainRel_of

/-- info: 'OwlRlPr1.Full.Sound.clsAvf_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsAvf_holds

/-- info: 'OwlRlPr1.Full.Sound.clsCom_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsCom_holds

/-- info: 'OwlRlPr1.Full.Sound.clsHv1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsHv1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsHv2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsHv2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsInt1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsInt1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsInt2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsInt2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxc1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxc1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxc2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxc2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxdqc1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxdqc1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxdqc2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxdqc2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxqc1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxqc1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxqc2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxqc2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxqc3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxqc3_holds

/-- info: 'OwlRlPr1.Full.Sound.clsMaxqc4_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsMaxqc4_holds

/-- info: 'OwlRlPr1.Full.Sound.clsNothing1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsNothing1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsNothing2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsNothing2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsOo_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsOo_holds

/-- info: 'OwlRlPr1.Full.Sound.clsSvf1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsSvf1_holds

/-- info: 'OwlRlPr1.Full.Sound.clsSvf2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsSvf2_holds

/-- info: 'OwlRlPr1.Full.Sound.clsThing_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsThing_holds

/-- info: 'OwlRlPr1.Full.Sound.clsUni_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.clsUni_holds

/-- info: 'OwlRlPr1.Full.Sound.dtDiff_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dtDiff_holds

/-- info: 'OwlRlPr1.Full.Sound.dtEq_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dtEq_holds

/-- info: 'OwlRlPr1.Full.Sound.dtNotType_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dtNotType_holds

/-- info: 'OwlRlPr1.Full.Sound.dtType1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dtType1_holds

/-- info: 'OwlRlPr1.Full.Sound.dtType2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.dtType2_holds

/-- info: 'OwlRlPr1.Full.Sound.eqDiff1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqDiff1_holds

/-- info: 'OwlRlPr1.Full.Sound.eqDiff2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqDiff2_holds

/-- info: 'OwlRlPr1.Full.Sound.eqDiff3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqDiff3_holds

/-- info: 'OwlRlPr1.Full.Sound.eqRef_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqRef_holds

/-- info: 'OwlRlPr1.Full.Sound.eqRepO_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqRepO_holds

/-- info: 'OwlRlPr1.Full.Sound.eqRepP_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqRepP_holds

/-- info: 'OwlRlPr1.Full.Sound.eqRepS_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqRepS_holds

/-- info: 'OwlRlPr1.Full.Sound.eqSym_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqSym_holds

/-- info: 'OwlRlPr1.Full.Sound.eqTrans_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eqTrans_holds

/-- info: 'OwlRlPr1.Full.Sound.eval_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eval_c

/-- info: 'OwlRlPr1.Full.Sound.eval_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eval_lit

/-- info: 'OwlRlPr1.Full.Sound.eval_nn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eval_nn

/-- info: 'OwlRlPr1.Full.Sound.eval_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eval_v

/-- info: 'OwlRlPr1.Full.Sound.eval_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eval_var

/-- info: 'OwlRlPr1.Full.Sound.eval_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.eval_vi

/-- info: 'OwlRlPr1.Full.Sound.getElem?_idx_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.getElem?_idx_eval

/-- info: 'OwlRlPr1.Full.Sound.holds_ne_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.holds_ne_key

/-- info: 'OwlRlPr1.Full.Sound.holds_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.holds_tr

/-- info: 'OwlRlPr1.Full.Sound.hv_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.hv_cx

/-- info: 'OwlRlPr1.Full.Sound.idx_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.idx_eval

/-- info: 'OwlRlPr1.Full.Sound.idx_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.idx_ne_nil

/-- info: 'OwlRlPr1.Full.Sound.indName_cext1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.indName_cext1

/-- info: 'OwlRlPr1.Full.Sound.keyAtoms_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.keyAtoms_mem

/-- info: 'OwlRlPr1.Full.Sound.key_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.key_apply

/-- info: 'OwlRlPr1.Full.Sound.listGo_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.listGo_val

/-- info: 'OwlRlPr1.Full.Sound.list_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.list_of

/-- info: 'OwlRlPr1.Full.Sound.maxc_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.maxc_cx

/-- info: 'OwlRlPr1.Full.Sound.maxdqc_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.maxdqc_cx

/-- info: 'OwlRlPr1.Full.Sound.maxqc_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.maxqc_cx

/-- info: 'OwlRlPr1.Full.Sound.mem_idx_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.mem_idx_eval

/-- info: 'OwlRlPr1.Full.Sound.models_RLTheory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.models_RLTheory

/-- info: 'OwlRlPr1.Full.Sound.models_RLTheoryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.models_RLTheoryData

/-- info: 'OwlRlPr1.Full.Sound.models_RLTheoryGuarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.models_RLTheoryGuarded

/-- info: 'OwlRlPr1.Full.Sound.prpAdp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpAdp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpAp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpAp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpAsyp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpAsyp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpDom_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpDom_holds

/-- info: 'OwlRlPr1.Full.Sound.prpEqp1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpEqp1_holds

/-- info: 'OwlRlPr1.Full.Sound.prpEqp2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpEqp2_holds

/-- info: 'OwlRlPr1.Full.Sound.prpFp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpFp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpIfp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpIfp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpInv1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpInv1_holds

/-- info: 'OwlRlPr1.Full.Sound.prpInv2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpInv2_holds

/-- info: 'OwlRlPr1.Full.Sound.prpIrp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpIrp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpKeyNamed_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpKeyNamed_holds

/-- info: 'OwlRlPr1.Full.Sound.prpKey_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpKey_holds

/-- info: 'OwlRlPr1.Full.Sound.prpNpa1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpNpa1_holds

/-- info: 'OwlRlPr1.Full.Sound.prpNpa2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpNpa2_holds

/-- info: 'OwlRlPr1.Full.Sound.prpPdw_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpPdw_holds

/-- info: 'OwlRlPr1.Full.Sound.prpRng_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpRng_holds

/-- info: 'OwlRlPr1.Full.Sound.prpSpo1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpSpo1_holds

/-- info: 'OwlRlPr1.Full.Sound.prpSpo2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpSpo2_holds

/-- info: 'OwlRlPr1.Full.Sound.prpSymp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpSymp_holds

/-- info: 'OwlRlPr1.Full.Sound.prpTrp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.prpTrp_holds

/-- info: 'OwlRlPr1.Full.Sound.rProp_isProp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.rProp_isProp

/-- info: 'OwlRlPr1.Full.Sound.rl_dt_reserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.rl_dt_reserved

/-- info: 'OwlRlPr1.Full.Sound.scmAvf1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmAvf1_holds

/-- info: 'OwlRlPr1.Full.Sound.scmAvf2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmAvf2_holds

/-- info: 'OwlRlPr1.Full.Sound.scmCls_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmCls_holds

/-- info: 'OwlRlPr1.Full.Sound.scmDom1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmDom1_holds

/-- info: 'OwlRlPr1.Full.Sound.scmDom2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmDom2_holds

/-- info: 'OwlRlPr1.Full.Sound.scmDp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmDp_holds

/-- info: 'OwlRlPr1.Full.Sound.scmEqc1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmEqc1_holds

/-- info: 'OwlRlPr1.Full.Sound.scmEqc2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmEqc2_holds

/-- info: 'OwlRlPr1.Full.Sound.scmEqp1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmEqp1_holds

/-- info: 'OwlRlPr1.Full.Sound.scmEqp2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmEqp2_holds

/-- info: 'OwlRlPr1.Full.Sound.scmHv_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmHv_holds

/-- info: 'OwlRlPr1.Full.Sound.scmInt_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmInt_holds

/-- info: 'OwlRlPr1.Full.Sound.scmOp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmOp_holds

/-- info: 'OwlRlPr1.Full.Sound.scmRng1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmRng1_holds

/-- info: 'OwlRlPr1.Full.Sound.scmRng2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmRng2_holds

/-- info: 'OwlRlPr1.Full.Sound.scmSco_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmSco_holds

/-- info: 'OwlRlPr1.Full.Sound.scmSpo_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmSpo_holds

/-- info: 'OwlRlPr1.Full.Sound.scmSvf1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmSvf1_holds

/-- info: 'OwlRlPr1.Full.Sound.scmSvf2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmSvf2_holds

/-- info: 'OwlRlPr1.Full.Sound.scmUni_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.scmUni_holds

/-- info: 'OwlRlPr1.Full.Sound.svf_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.svf_cx

/-- info: 'OwlRlPr1.Full.Sound.svf_thing_obj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.svf_thing_obj

/-- info: 'OwlRlPr1.Full.Sound.tables_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.tables_hold

/-- info: 'OwlRlPr1.Full.Sound.typ_valCE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_valCE

/-- info: 'OwlRlPr1.Full.Sound.typ_valDR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.typ_valDR

/-- info: 'OwlRlPr1.Full.Sound.valCE_thing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Sound.valCE_thing
