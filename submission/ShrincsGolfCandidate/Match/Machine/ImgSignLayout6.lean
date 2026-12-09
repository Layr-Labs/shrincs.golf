import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem codeAt_SG_run_fold_body : CodeAt signImage SG_PC_run_fold_body CODE_SG_run_fold_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2799).take 104 = CODE_SG_run_fold_body := by decide +kernel
  exact h ▸ List.take_prefix 104 (signImage.code.drop 2799)

theorem codeAt_SG_fold_ok_body : CodeAt signImage SG_PC_fold_ok_body CODE_SG_fold_ok_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2903).take 25 = CODE_SG_fold_ok_body := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 2903)

theorem codeAt_SG_l0_prep : CodeAt signImage SG_PC_l0_prep CODE_l0_prep := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2928).take 74 = CODE_l0_prep := by decide +kernel
  exact h ▸ List.take_prefix 74 (signImage.code.drop 2928)

theorem codeAt_SG_bgs_ms_hook : CodeAt signImage SG_PC_bgs_ms_hook CODE_bgs_ms_hook := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3002).take 12 = CODE_bgs_ms_hook := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 3002)

theorem codeAt_SG_hs_l0_skip : CodeAt signImage SG_PC_hs_l0_skip CODE_hs_l0_skip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3014).take 3 = CODE_hs_l0_skip := by decide +kernel
  exact h ▸ List.take_prefix 3 (signImage.code.drop 3014)

theorem codeAt_SG_pack_tail : CodeAt signImage SG_PC_pack_tail CODE_pack_tail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3017).take 13 = CODE_pack_tail := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 3017)

theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PV_bgs_build_owner CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1621).take 255 = CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 255 (signImage.code.drop 1621)

theorem codeAt_SG_ht_sign : CodeAt signImage SG_PV_ht_sign CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2024).take 240 = CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 240 (signImage.code.drop 2024)

theorem codeAt_SG_bgs_sign : CodeAt signImage SG_PV_bgs_sign CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1867).take 99 = CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 99 (signImage.code.drop 1867)

theorem codeAt_SG_pack_sig : CodeAt signImage SG_PV_pack_sig CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2282).take 240 = CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 240 (signImage.code.drop 2282)

theorem codeAt_SG_nibble_loop : CodeAt signImage SG_PC_nibble_loop CODE_SG_nibble_loop := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3030).take 8 = CODE_SG_nibble_loop := by decide +kernel
  exact h ▸ List.take_prefix 8 (signImage.code.drop 3030)

theorem codeAt_SG_nibble_exit : CodeAt signImage SG_PC_nibble_exit CODE_SG_nibble_exit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3038).take 2 = CODE_SG_nibble_exit := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 3038)

end ShrincsGolfCandidate.S2769.Machine
