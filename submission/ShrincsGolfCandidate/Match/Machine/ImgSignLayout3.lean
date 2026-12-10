import ShrincsGolfCandidate.Match.Machine.ImgSignLayout2

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8192

abbrev SG_PC_run_chain : BitVec 64 := 0x1e08#64

private theorem sg_drop_20 : signImage.code.drop 898 = CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 20) sg_drop_19 (by decide +kernel)

theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_run_chain <+: signImage.code.drop 898
  rw [sg_drop_20]
  exact List.prefix_append _ _

abbrev SG_PC_rep_nodem : BitVec 64 := 0x1ebc#64

private theorem sg_drop_21 : signImage.code.drop 943 = CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 45) sg_drop_20 (by decide +kernel)

theorem codeAt_SG_rep_nodem : CodeAt signImage SG_PC_rep_nodem CODE_sg_mt_pad := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_sg_mt_pad <+: signImage.code.drop 943
  rw [sg_drop_21]
  exact List.prefix_append _ _

abbrev SG_PC_mulmod : BitVec 64 := 0x1f10#64

private theorem sg_drop_22 : signImage.code.drop 964 = CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 21) sg_drop_21 (by decide +kernel)

theorem codeAt_SG_mulmod : CodeAt signImage SG_PC_mulmod CODE_mulmod := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_mulmod <+: signImage.code.drop 964
  rw [sg_drop_22]
  exact List.prefix_append _ _

abbrev SG_PC_coefs : BitVec 64 := 0x1fd8#64

private theorem sg_drop_23 : signImage.code.drop 1014 = CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 50) sg_drop_22 (by decide +kernel)

theorem codeAt_SG_coefs : CodeAt signImage SG_PC_coefs CODE_coefs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_coefs <+: signImage.code.drop 1014
  rw [sg_drop_23]
  exact List.prefix_append _ _

abbrev SG_PC_poly_at : BitVec 64 := 0x2118#64

private theorem sg_drop_24 : signImage.code.drop 1094 = CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 80) sg_drop_23 (by decide +kernel)

theorem codeAt_SG_poly_at : CodeAt signImage SG_PC_poly_at CODE_poly_at := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_poly_at <+: signImage.code.drop 1094
  rw [sg_drop_24]
  exact List.prefix_append _ _

abbrev SG_PC_leaf_pos : BitVec 64 := 0x216c#64

private theorem sg_drop_25 : signImage.code.drop 1115 = CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 21) sg_drop_24 (by decide +kernel)

theorem codeAt_SG_leaf_pos : CodeAt signImage SG_PC_leaf_pos CODE_leaf_pos := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_leaf_pos <+: signImage.code.drop 1115
  rw [sg_drop_25]
  exact List.prefix_append _ _

abbrev SG_PC_ht_leaf : BitVec 64 := 0x2188#64

private theorem sg_drop_26 : signImage.code.drop 1122 = CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 7) sg_drop_25 (by decide +kernel)

theorem codeAt_SG_ht_leaf : CodeAt signImage SG_PC_ht_leaf CODE_SG_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_SG_ht_leaf <+: signImage.code.drop 1122
  rw [sg_drop_26]
  exact List.prefix_append _ _

abbrev SG_PC_ht_tree : BitVec 64 := 0x233c#64

private theorem sg_drop_27 : signImage.code.drop 1231 = CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 109) sg_drop_26 (by decide +kernel)

theorem codeAt_SG_ht_tree : CodeAt signImage SG_PC_ht_tree CODE_ht_tree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ht_tree <+: signImage.code.drop 1231
  rw [sg_drop_27]
  exact List.prefix_append _ _

abbrev SG_PC_sg_ro_pad : BitVec 64 := 0x2498#64

private theorem sg_drop_28 : signImage.code.drop 1318 = CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 87) sg_drop_27 (by decide +kernel)

theorem codeAt_SG_sg_ro_pad : CodeAt signImage SG_PC_sg_ro_pad CODE_sg_ro_pad := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_sg_ro_pad <+: signImage.code.drop 1318
  rw [sg_drop_28]
  exact List.prefix_append _ _

abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x24fc#64

theorem sg_drop_29 : signImage.code.drop 1343 = CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))) :=
  sg_drop_next (n := 25) sg_drop_28 (by decide +kernel)

theorem codeAt_SG_divmod_128_64 : CodeAt signImage SG_PC_divmod_128_64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_divmod_128_64 <+: signImage.code.drop 1343
  rw [sg_drop_29]
  exact List.prefix_append _ _

end ShrincsGolfCandidate.S2769.Machine
