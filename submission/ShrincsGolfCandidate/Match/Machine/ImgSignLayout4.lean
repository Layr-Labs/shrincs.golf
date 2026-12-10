import ShrincsGolfCandidate.Match.Machine.ImgSignLayout3

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8192

abbrev SG_PC_unrank_cw : BitVec 64 := 0x2544#64

private theorem sg_drop_30 : signImage.code.drop 1361 = CODE_unrank_cw ++ (CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))))) :=
  sg_drop_next (n := 18) sg_drop_29 (by decide +kernel)

theorem codeAt_SG_unrank_cw : CodeAt signImage SG_PC_unrank_cw CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_unrank_cw <+: signImage.code.drop 1361
  rw [sg_drop_30]
  exact List.prefix_append _ _

abbrev SG_PC_check_hmsg : BitVec 64 := 0x25c4#64

private theorem sg_drop_31 : signImage.code.drop 1393 = CODE_check_hmsg ++ (CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))))) :=
  sg_drop_next (n := 32) sg_drop_30 (by decide +kernel)

theorem codeAt_SG_check_hmsg : CodeAt signImage SG_PC_check_hmsg CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_check_hmsg <+: signImage.code.drop 1393
  rw [sg_drop_31]
  exact List.prefix_append _ _

abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x2690#64

private theorem sg_drop_32 : signImage.code.drop 1444 = CODE_decode_hmsg_fields ++ (CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))))) :=
  sg_drop_next (n := 51) sg_drop_31 (by decide +kernel)

theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage SG_PC_decode_hmsg_fields CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_decode_hmsg_fields <+: signImage.code.drop 1444
  rw [sg_drop_32]
  exact List.prefix_append _ _

abbrev SG_PC_build_dp0_only : BitVec 64 := 0x286c#64

private theorem sg_drop_33 : signImage.code.drop 1563 = CODE_build_dp0_only ++ (CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))))) :=
  sg_drop_next (n := 119) sg_drop_32 (by decide +kernel)

theorem codeAt_SG_build_dp0_only : CodeAt signImage SG_PC_build_dp0_only CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_build_dp0_only <+: signImage.code.drop 1563
  rw [sg_drop_33]
  exact List.prefix_append _ _

abbrev SG_PC_unrank_wots : BitVec 64 := 0x2928#64

private theorem sg_drop_34 : signImage.code.drop 1610 = CODE_unrank_wots ++ (CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))))) :=
  sg_drop_next (n := 47) sg_drop_33 (by decide +kernel)

theorem codeAt_SG_unrank_wots : CodeAt signImage SG_PC_unrank_wots CODE_unrank_wots := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_unrank_wots <+: signImage.code.drop 1610
  rw [sg_drop_34]
  exact List.prefix_append _ _

abbrev SG_PC_unrank_half : BitVec 64 := 0x29fc#64

private theorem sg_drop_35 : signImage.code.drop 1663 = CODE_unrank_half ++ (CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))))) :=
  sg_drop_next (n := 53) sg_drop_34 (by decide +kernel)

theorem codeAt_SG_unrank_half : CodeAt signImage SG_PC_unrank_half CODE_unrank_half := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_unrank_half <+: signImage.code.drop 1663
  rw [sg_drop_35]
  exact List.prefix_append _ _

abbrev SG_PC_store_le_bytes : BitVec 64 := 0x2a38#64

private theorem sg_drop_36 : signImage.code.drop 1678 = CODE_store_le_bytes ++ (CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))))) :=
  sg_drop_next (n := 15) sg_drop_35 (by decide +kernel)

theorem codeAt_SG_store_le_bytes : CodeAt signImage SG_PC_store_le_bytes CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_store_le_bytes <+: signImage.code.drop 1678
  rw [sg_drop_36]
  exact List.prefix_append _ _

abbrev SG_PC_muladd_limbs32 : BitVec 64 := 0x2a50#64

private theorem sg_drop_37 : signImage.code.drop 1684 = CODE_muladd_limbs32 ++ (CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))))) :=
  sg_drop_next (n := 6) sg_drop_36 (by decide +kernel)

theorem codeAt_SG_muladd_limbs32 : CodeAt signImage SG_PC_muladd_limbs32 CODE_muladd_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_muladd_limbs32 <+: signImage.code.drop 1684
  rw [sg_drop_37]
  exact List.prefix_append _ _

abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x2a8c#64

private theorem sg_drop_38 : signImage.code.drop 1699 = CODE_bgs_build_owner ++ (CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))))) :=
  sg_drop_next (n := 15) sg_drop_37 (by decide +kernel)

theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_bgs_build_owner <+: signImage.code.drop 1699
  rw [sg_drop_38]
  exact List.prefix_append _ _

abbrev SG_PC_bgs_sign : BitVec 64 := 0x2eb0#64

theorem sg_drop_39 : signImage.code.drop 1964 = CODE_bgs_sign ++ (CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))))) :=
  sg_drop_next (n := 265) sg_drop_38 (by decide +kernel)

theorem codeAt_SG_bgs_sign : CodeAt signImage SG_PC_bgs_sign CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_bgs_sign <+: signImage.code.drop 1964
  rw [sg_drop_39]
  exact List.prefix_append _ _

end ShrincsGolfCandidate.S2769.Machine
