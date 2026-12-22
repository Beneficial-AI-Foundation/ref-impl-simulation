import Sim

/-! # Axiom checks

Each check fails when the axiom list of a theorem changes. `appendix.md`, section 5, says
where each non-standard axiom comes from. -/

/-- info: 'Sim.labeled_extract_refines' depends on axioms: [propext, Classical.choice, Quot.sound, Aeneas.Std.core.fmt.Formatter] -/
#guard_msgs in #print axioms Sim.labeled_extract_refines

/--
info: 'Sim.labeled_extract_refines_zero_salt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Aeneas.Std.core.fmt.Formatter]
-/
#guard_msgs in #print axioms Sim.labeled_extract_refines_zero_salt

/-- info: 'Sim.labeled_expand_refines' depends on axioms: [propext, Classical.choice, Quot.sound, Aeneas.Std.core.fmt.Formatter] -/
#guard_msgs in #print axioms Sim.labeled_expand_refines

/--
info: 'Sim.key_schedule_base_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.key_schedule_base_refines

/--
info: 'Sim.Witness.key_schedule_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.Witness.key_schedule_instance

/--
info: 'Sim.key_schedule_base_refines_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.key_schedule_base_refines_base

/--
info: 'Sim.key_schedule_base_refines_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.key_schedule_base_refines_on

/-- info: 'Sim.ref_key_schedule_base_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sim.ref_key_schedule_base_spec

/--
info: 'Sim.real_key_schedule_base_spec_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.real_key_schedule_base_spec_on

/--
info: 'Sim.real_key_schedule_base_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.real_key_schedule_base_spec

/-- info: 'Sim.Witness.providerSpec' depends on axioms: [propext, Classical.choice, Quot.sound, Aeneas.Std.core.fmt.Formatter] -/
#guard_msgs in #print axioms Sim.Witness.providerSpec

/-- info: 'Sim.Witness.rngYields' depends on axioms: [propext, Classical.choice, Quot.sound, Aeneas.Std.core.fmt.Formatter] -/
#guard_msgs in #print axioms Sim.Witness.rngYields

/--
info: 'Sim.Witness.real_key_schedule_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Str.Insts.CoreFmtDisplay.fmt,
 Aeneas.Std.core.fmt.Formatter,
 Sim.str_base_nonce._native.decide.ax_1✝,
 Sim.str_base_nonce._native.native_decide.ax_1_2✝,
 Sim.str_exp._native.decide.ax_1✝,
 Sim.str_exp._native.native_decide.ax_1_2✝,
 Sim.str_info_hash._native.decide.ax_1✝,
 Sim.str_info_hash._native.native_decide.ax_1_2✝,
 Sim.str_key._native.decide.ax_1✝,
 Sim.str_key._native.native_decide.ax_1_2✝,
 Sim.str_psk_id_hash._native.decide.ax_1✝,
 Sim.str_psk_id_hash._native.native_decide.ax_1_2✝,
 Sim.str_secret._native.decide.ax_1✝,
 Sim.str_secret._native.native_decide.ax_1_2✝,
 hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 Real.Hpke.key_schedule._native.decide.ax_3✝,
 Real.Hpke.key_schedule._native.decide.ax_5✝,
 Real.Hpke.key_schedule._native.decide.ax_7✝,
 Real.Hpke.key_schedule._native.decide.ax_9✝,
 Real.Hpke.key_schedule_context._native.decide.ax_2✝,
 Real.Hpke.key_schedule_context._native.decide.ax_4✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_11✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_3✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_5✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_7✝,
 Real.HpkeError.Insts.CoreConvertFromError.from._native.decide.ax_9✝]
-/
#guard_msgs in #print axioms Sim.Witness.real_key_schedule_instance
