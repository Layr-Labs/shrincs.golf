import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem codeAt_SG_run_fold : CodeAt signImage SG_PC_run_fold CODE_SG_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2529).take 1 = CODE_SG_run_fold := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2529)

theorem codeAt_SG_fold_go : CodeAt signImage SG_PC_fold_go CODE_SG_fold_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2530).take 1 = CODE_SG_fold_go := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2530)

theorem codeAt_SG_fold_ok : CodeAt signImage SG_PC_fold_ok CODE_SG_fold_ok := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2531).take 1 = CODE_SG_fold_ok := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2531)

theorem codeAt_SG_u1_offers : CodeAt signImage SG_PC_u1_offers CODE_u1_offers := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2532).take 45 = CODE_u1_offers := by decide +kernel
  exact h ▸ List.take_prefix 45 (signImage.code.drop 2532)

theorem codeAt_SG_u_stop : CodeAt signImage SG_PC_u_stop CODE_u_stop := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2577).take 18 = CODE_u_stop := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 2577)

theorem codeAt_SG_u_const : CodeAt signImage SG_PC_u_const CODE_u_const := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2595).take 13 = CODE_u_const := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 2595)

theorem codeAt_SG_u_offer : CodeAt signImage SG_PC_u_offer CODE_u_offer := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2608).take 34 = CODE_u_offer := by decide +kernel
  exact h ▸ List.take_prefix 34 (signImage.code.drop 2608)

theorem codeAt_SG_u_word : CodeAt signImage SG_PC_u_word CODE_u_word := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2642).take 27 = CODE_u_word := by decide +kernel
  exact h ▸ List.take_prefix 27 (signImage.code.drop 2642)

theorem codeAt_SG_u_hit : CodeAt signImage SG_PC_u_hit CODE_u_hit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2669).take 24 = CODE_u_hit := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 2669)

theorem codeAt_SG_u2_root : CodeAt signImage SG_PC_u2_root CODE_u2_root := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2693).take 73 = CODE_u2_root := by decide +kernel
  exact h ▸ List.take_prefix 73 (signImage.code.drop 2693)

theorem codeAt_SG_hs_again : CodeAt signImage SG_PC_hs_again CODE_hs_again := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2766).take 23 = CODE_hs_again := by decide +kernel
  exact h ▸ List.take_prefix 23 (signImage.code.drop 2766)

theorem codeAt_SG_top3_div : CodeAt signImage SG_PC_top3_div CODE_top3_div := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2789).take 10 = CODE_top3_div := by decide +kernel
  exact h ▸ List.take_prefix 10 (signImage.code.drop 2789)

end ShrincsGolfCandidate.S2769.Machine
