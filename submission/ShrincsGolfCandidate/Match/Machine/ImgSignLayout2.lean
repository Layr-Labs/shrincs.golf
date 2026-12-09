import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem codeAt_SG_ms_twins : CodeAt signImage SG_PC_ms_twins CODE_ms_twins := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 712).take 78 = CODE_ms_twins := by decide +kernel
  exact h ▸ List.take_prefix 78 (signImage.code.drop 712)

theorem codeAt_SG_ms_pair : CodeAt signImage SG_PC_ms_pair CODE_ms_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 790).take 10 = CODE_ms_pair := by decide +kernel
  exact h ▸ List.take_prefix 10 (signImage.code.drop 790)

theorem codeAt_SG_ms_next_pair : CodeAt signImage SG_PC_ms_next_pair CODE_ms_next_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 800).take 18 = CODE_ms_next_pair := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 800)

theorem codeAt_SG_ms_read : CodeAt signImage SG_PC_ms_read CODE_ms_read := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 818).take 30 = CODE_ms_read := by decide +kernel
  exact h ▸ List.take_prefix 30 (signImage.code.drop 818)

theorem codeAt_SG_hout_node_c1 : CodeAt signImage SG_PC_hout_node_c1 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 848).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 848)

theorem codeAt_SG_hout_nodem : CodeAt signImage SG_PC_hout_nodem CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 860).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 860)

theorem codeAt_SG_hash_merge_m : CodeAt signImage SG_PC_hash_merge_m CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 873).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 873)

theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 893).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (signImage.code.drop 893)

theorem codeAt_SG_store_le_bytes : CodeAt signImage SG_PC_store_le_bytes CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 938).take 6 = CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 938)

theorem codeAt_SG_muladd_limbs32 : CodeAt signImage SG_PC_muladd_limbs32 CODE_muladd_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 944).take 15 = CODE_muladd_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 944)

theorem codeAt_SG_mulmod : CodeAt signImage SG_PC_mulmod CODE_mulmod := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 959).take 50 = CODE_mulmod := by decide +kernel
  exact h ▸ List.take_prefix 50 (signImage.code.drop 959)

theorem codeAt_SG_coefs : CodeAt signImage SG_PC_coefs CODE_coefs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1009).take 80 = CODE_coefs := by decide +kernel
  exact h ▸ List.take_prefix 80 (signImage.code.drop 1009)

end ShrincsGolfCandidate.S2769.Machine
