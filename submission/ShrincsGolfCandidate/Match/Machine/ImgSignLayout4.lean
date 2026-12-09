import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem codeAt_SG_bgs_build_owner_e : CodeAt signImage SG_PC_bgs_build_owner_e CODE_bgs_build_owner_e := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1633).take 243 = CODE_bgs_build_owner_e := by decide +kernel
  exact h ▸ List.take_prefix 243 (signImage.code.drop 1633)

theorem codeAt_SG_bgs_sign_e : CodeAt signImage SG_PC_bgs_sign_e CODE_bgs_sign_e := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1876).take 90 = CODE_bgs_sign_e := by decide +kernel
  exact h ▸ List.take_prefix 90 (signImage.code.drop 1876)

theorem codeAt_SG_rodec : CodeAt signImage SG_PC_rodec CODE_rodec_sg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1966).take 30 = CODE_rodec_sg := by decide +kernel
  exact h ▸ List.take_prefix 30 (signImage.code.drop 1966)

theorem codeAt_SG_rodec_tail : CodeAt signImage SG_PC_rodec_tail CODE_rodec_sg_tail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1996).take 2 = CODE_rodec_sg_tail := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 1996)

theorem codeAt_SG_save : CodeAt signImage SG_PC_save CODE_save := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1998).take 14 = CODE_save := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 1998)

theorem codeAt_SG_restore : CodeAt signImage SG_PC_restore CODE_restore := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2012).take 15 = CODE_restore := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 2012)

theorem codeAt_SG_ht_open3 : CodeAt signImage SG_PC_ht_open3 CODE_ht_open3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2027).take 9 = CODE_ht_open3 := by decide +kernel
  exact h ▸ List.take_prefix 9 (signImage.code.drop 2027)

theorem codeAt_SG_ht_sign_e : CodeAt signImage SG_PC_ht_sign_e CODE_ht_sign_e := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2036).take 228 = CODE_ht_sign_e := by decide +kernel
  exact h ▸ List.take_prefix 228 (signImage.code.drop 2036)

theorem codeAt_SG_hs_path : CodeAt signImage SG_PC_hs_path CODE_hs_path := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2264).take 23 = CODE_hs_path := by decide +kernel
  exact h ▸ List.take_prefix 23 (signImage.code.drop 2264)

theorem codeAt_SG_hs_coefs : CodeAt signImage SG_PC_hs_coefs CODE_hs_coefs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2287).take 5 = CODE_hs_coefs := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2287)

theorem codeAt_SG_pack_sig_e : CodeAt signImage SG_PC_pack_sig_e CODE_pack_sig_e := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2292).take 230 = CODE_pack_sig_e := by decide +kernel
  exact h ▸ List.take_prefix 230 (signImage.code.drop 2292)

theorem codeAt_SG_fold_buf : CodeAt signImage SG_PC_fold_buf CODE_fold_buf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2522).take 7 = CODE_fold_buf := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 2522)

end ShrincsGolfCandidate.S2769.Machine
