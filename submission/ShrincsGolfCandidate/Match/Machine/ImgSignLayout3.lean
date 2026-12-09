import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem codeAt_SG_poly_at : CodeAt signImage SG_PC_poly_at CODE_poly_at := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1089).take 21 = CODE_poly_at := by decide +kernel
  exact h ▸ List.take_prefix 21 (signImage.code.drop 1089)

theorem codeAt_SG_leaf_pos : CodeAt signImage SG_PC_leaf_pos CODE_leaf_pos := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1110).take 7 = CODE_leaf_pos := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 1110)

theorem codeAt_SG_ht_leaf : CodeAt signImage SG_PC_ht_leaf CODE_SG_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1117).take 90 = CODE_SG_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 90 (signImage.code.drop 1117)

theorem codeAt_SG_ht_tree : CodeAt signImage SG_PC_ht_tree CODE_SG_ht_tree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1207).take 66 = CODE_SG_ht_tree := by decide +kernel
  exact h ▸ List.take_prefix 66 (signImage.code.drop 1207)

theorem codeAt_SG_divmod_144_nhtx : CodeAt signImage SG_PC_divmod_144_nhtx CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1273).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 1273)

theorem codeAt_SG_divmod_128_64 : CodeAt signImage SG_PC_divmod_128_64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1298).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 1298)

theorem codeAt_SG_unrank_cw : CodeAt signImage SG_PC_unrank_cw CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1316).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 1316)

theorem codeAt_SG_check_hmsg : CodeAt signImage SG_PC_check_hmsg CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1348).take 51 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 51 (signImage.code.drop 1348)

theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage SG_PC_decode_hmsg_fields CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1399).take 119 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 119 (signImage.code.drop 1399)

theorem codeAt_SG_build_dp0_only : CodeAt signImage SG_PC_build_dp0_only CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1518).take 47 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 47 (signImage.code.drop 1518)

theorem codeAt_SG_unrank_wots : CodeAt signImage SG_PC_unrank_wots CODE_unrank_wots := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1565).take 53 = CODE_unrank_wots := by decide +kernel
  exact h ▸ List.take_prefix 53 (signImage.code.drop 1565)

theorem codeAt_SG_unrank_half : CodeAt signImage SG_PC_unrank_half CODE_unrank_half := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1618).take 15 = CODE_unrank_half := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 1618)

end ShrincsGolfCandidate.S2769.Machine
