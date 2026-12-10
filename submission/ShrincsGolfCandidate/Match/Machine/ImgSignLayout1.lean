import ShrincsGolfCandidate.Match.Machine.ImgSignData

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8192

abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64

private theorem sg_drop_0 : signImage.code.drop 0 = CODE_sg_start ++ (CODE_SG_ms_far ++ (CODE_ms_go ++ (CODE_SG_ms_search_body ++ (CODE_SG_ms_search_exit ++ (CODE_u_const ++ (CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  rfl

theorem codeAt_SG_sg_start : CodeAt signImage SG_PC_sg_start CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_sg_start <+: signImage.code.drop 0
  rw [sg_drop_0]
  exact List.prefix_append _ _

abbrev SG_PC_ms_far : BitVec 64 := 0x1328#64

private theorem sg_drop_1 : signImage.code.drop 202 = CODE_SG_ms_far ++ (CODE_ms_go ++ (CODE_SG_ms_search_body ++ (CODE_SG_ms_search_exit ++ (CODE_u_const ++ (CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 202) sg_drop_0 (by decide +kernel)

theorem codeAt_SG_ms_far : CodeAt signImage SG_PC_ms_far CODE_SG_ms_far := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_SG_ms_far <+: signImage.code.drop 202
  rw [sg_drop_1]
  exact List.prefix_append _ _

abbrev SG_PC_ms_go : BitVec 64 := 0x1338#64

private theorem sg_drop_2 : signImage.code.drop 206 = CODE_ms_go ++ (CODE_SG_ms_search_body ++ (CODE_SG_ms_search_exit ++ (CODE_u_const ++ (CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 4) sg_drop_1 (by decide +kernel)

theorem codeAt_SG_ms_go : CodeAt signImage SG_PC_ms_go CODE_ms_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_go <+: signImage.code.drop 206
  rw [sg_drop_2]
  exact List.prefix_append _ _

abbrev SG_PC_ms_search : BitVec 64 := 0x1378#64

private theorem sg_drop_3 : signImage.code.drop 222 = CODE_SG_ms_search_body ++ (CODE_SG_ms_search_exit ++ (CODE_u_const ++ (CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 16) sg_drop_2 (by decide +kernel)

theorem codeAt_SG_ms_search : CodeAt signImage SG_PC_ms_search CODE_SG_ms_search_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_SG_ms_search_body <+: signImage.code.drop 222
  rw [sg_drop_3]
  exact List.prefix_append _ _

abbrev SG_PC_ms_exit : BitVec 64 := 0x18e0#64

private theorem sg_drop_4 : signImage.code.drop 568 = CODE_SG_ms_search_exit ++ (CODE_u_const ++ (CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 346) sg_drop_3 (by decide +kernel)

theorem codeAt_SG_ms_exit : CodeAt signImage SG_PC_ms_exit CODE_SG_ms_search_exit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_SG_ms_search_exit <+: signImage.code.drop 568
  rw [sg_drop_4]
  exact List.prefix_append _ _

abbrev SG_PC_u_const : BitVec 64 := 0x18e8#64

private theorem sg_drop_5 : signImage.code.drop 570 = CODE_u_const ++ (CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 2) sg_drop_4 (by decide +kernel)

theorem codeAt_SG_u_const : CodeAt signImage SG_PC_u_const CODE_u_const := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u_const <+: signImage.code.drop 570
  rw [sg_drop_5]
  exact List.prefix_append _ _

abbrev SG_PC_ms_base : BitVec 64 := 0x191c#64

private theorem sg_drop_6 : signImage.code.drop 583 = CODE_ms_base ++ (CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 13) sg_drop_5 (by decide +kernel)

theorem codeAt_SG_ms_base : CodeAt signImage SG_PC_ms_base CODE_ms_base := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_base <+: signImage.code.drop 583
  rw [sg_drop_6]
  exact List.prefix_append _ _

abbrev SG_PC_ms_kids : BitVec 64 := 0x1930#64

private theorem sg_drop_7 : signImage.code.drop 588 = CODE_ms_kids ++ (CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 5) sg_drop_6 (by decide +kernel)

theorem codeAt_SG_ms_kids : CodeAt signImage SG_PC_ms_kids CODE_ms_kids := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_kids <+: signImage.code.drop 588
  rw [sg_drop_7]
  exact List.prefix_append _ _

abbrev SG_PC_ms_hjoin : BitVec 64 := 0x196c#64

private theorem sg_drop_8 : signImage.code.drop 603 = CODE_ms_hjoin ++ (CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 15) sg_drop_7 (by decide +kernel)

theorem codeAt_SG_ms_hjoin : CodeAt signImage SG_PC_ms_hjoin CODE_ms_hjoin := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_hjoin <+: signImage.code.drop 603
  rw [sg_drop_8]
  exact List.prefix_append _ _

abbrev SG_PC_ms_htip : BitVec 64 := 0x19a8#64

theorem sg_drop_9 : signImage.code.drop 618 = CODE_ms_htip ++ (CODE_ms_append ++ (CODE_ms_link ++ (CODE_ms_mark ++ (CODE_ms_twins ++ (CODE_ms_pair ++ (CODE_ms_next_pair ++ (CODE_ms_read ++ (CODE_hout_node_c1 ++ (CODE_hout_nodem ++ (CODE_hash_merge_m ++ (CODE_run_chain ++ (CODE_sg_mt_pad ++ (CODE_mulmod ++ (CODE_coefs ++ (CODE_poly_at ++ (CODE_leaf_pos ++ (CODE_SG_ht_leaf ++ (CODE_ht_tree ++ (CODE_sg_ro_pad ++ (CODE_divmod_128_64 ++ (CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))))))))))))))))))))))))) :=
  sg_drop_next (n := 15) sg_drop_8 (by decide +kernel)

theorem codeAt_SG_ms_htip : CodeAt signImage SG_PC_ms_htip CODE_ms_htip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ms_htip <+: signImage.code.drop 618
  rw [sg_drop_9]
  exact List.prefix_append _ _

end ShrincsGolfCandidate.S2769.Machine
