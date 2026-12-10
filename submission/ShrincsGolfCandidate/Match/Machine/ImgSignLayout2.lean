import ShrincsGolfCandidate.Match.Machine.ImgSignLayout1

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8192

abbrev SG_PC_ms_append : BitVec 64 := 0x1a08#64

private theorem sg_drop_10 : signImage.code.drop 642 = CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 24) sg_drop_9 (by decide +kernel)

theorem codeAt_SG_ms_append : CodeAt signImage SG_PC_ms_append CODE_ms_append := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_append <+: signImage.code.drop 642
  rw [sg_drop_10]
  exact List.prefix_append _ _

abbrev SG_PC_ms_link : BitVec 64 := 0x1a40#64

private theorem sg_drop_11 : signImage.code.drop 656 = CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 14) sg_drop_10 (by decide +kernel)

theorem codeAt_SG_ms_link : CodeAt signImage SG_PC_ms_link CODE_ms_link := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_link <+: signImage.code.drop 656
  rw [sg_drop_11]
  exact List.prefix_append _ _

abbrev SG_PC_ms_mark : BitVec 64 := 0x1ac4#64

private theorem sg_drop_12 : signImage.code.drop 689 = CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 33) sg_drop_11 (by decide +kernel)

theorem codeAt_SG_ms_mark : CodeAt signImage SG_PC_ms_mark CODE_ms_mark := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_mark <+: signImage.code.drop 689
  rw [sg_drop_12]
  exact List.prefix_append _ _

abbrev SG_PC_ms_twins : BitVec 64 := 0x1b34#64

private theorem sg_drop_13 : signImage.code.drop 717 = CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 28) sg_drop_12 (by decide +kernel)

theorem codeAt_SG_ms_twins : CodeAt signImage SG_PC_ms_twins CODE_ms_twins := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_twins <+: signImage.code.drop 717
  rw [sg_drop_13]
  exact List.prefix_append _ _

abbrev SG_PC_ms_pair : BitVec 64 := 0x1c6c#64

private theorem sg_drop_14 : signImage.code.drop 795 = CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 78) sg_drop_13 (by decide +kernel)

theorem codeAt_SG_ms_pair : CodeAt signImage SG_PC_ms_pair CODE_ms_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_pair <+: signImage.code.drop 795
  rw [sg_drop_14]
  exact List.prefix_append _ _

abbrev SG_PC_ms_next_pair : BitVec 64 := 0x1c94#64

private theorem sg_drop_15 : signImage.code.drop 805 = CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 10) sg_drop_14 (by decide +kernel)

theorem codeAt_SG_ms_next_pair : CodeAt signImage SG_PC_ms_next_pair CODE_ms_next_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_next_pair <+: signImage.code.drop 805
  rw [sg_drop_15]
  exact List.prefix_append _ _

abbrev SG_PC_ms_read : BitVec 64 := 0x1cdc#64

private theorem sg_drop_16 : signImage.code.drop 823 = CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 18) sg_drop_15 (by decide +kernel)

theorem codeAt_SG_ms_read : CodeAt signImage SG_PC_ms_read CODE_ms_read := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_read <+: signImage.code.drop 823
  rw [sg_drop_16]
  exact List.prefix_append _ _

abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x1d54#64

private theorem sg_drop_17 : signImage.code.drop 853 = CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 30) sg_drop_16 (by decide +kernel)

theorem codeAt_SG_hout_node_c1 : CodeAt signImage SG_PC_hout_node_c1 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hout_node_c1 <+: signImage.code.drop 853
  rw [sg_drop_17]
  exact List.prefix_append _ _

abbrev SG_PC_hout_nodem : BitVec 64 := 0x1d84#64

private theorem sg_drop_18 : signImage.code.drop 865 = CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 12) sg_drop_17 (by decide +kernel)

theorem codeAt_SG_hout_nodem : CodeAt signImage SG_PC_hout_nodem CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hout_nodem <+: signImage.code.drop 865
  rw [sg_drop_18]
  exact List.prefix_append _ _

abbrev SG_PC_hash_merge_m : BitVec 64 := 0x1db8#64

theorem sg_drop_19 : signImage.code.drop 878 = CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 13) sg_drop_18 (by decide +kernel)

theorem codeAt_SG_hash_merge_m : CodeAt signImage SG_PC_hash_merge_m CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hash_merge_m <+: signImage.code.drop 878
  rw [sg_drop_19]
  exact List.prefix_append _ _

end ShrincsGolfCandidate.S2769.Machine
