import ShrincsGolfCandidate.Match.Machine.ImgSignLayout4

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8192

abbrev SG_PC_sg_pad : BitVec 64 := 0x3044#64

private theorem sg_drop_40 : signImage.code.drop 2065 = CODE_sg_pad ++ (CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))))) :=
  sg_drop_next (n := 101) sg_drop_39 (by decide +kernel)

theorem codeAt_SG_sg_pad : CodeAt signImage SG_PC_sg_pad CODE_sg_pad := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_sg_pad <+: signImage.code.drop 2065
  rw [sg_drop_40]
  exact List.prefix_append _ _

abbrev SG_PC_restore : BitVec 64 := 0x3134#64

private theorem sg_drop_41 : signImage.code.drop 2125 = CODE_restore ++ (CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))))) :=
  sg_drop_next (n := 60) sg_drop_40 (by decide +kernel)

theorem codeAt_SG_restore : CodeAt signImage SG_PC_restore CODE_restore := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_restore <+: signImage.code.drop 2125
  rw [sg_drop_41]
  exact List.prefix_append _ _

abbrev SG_PC_ht_open3 : BitVec 64 := 0x3170#64

private theorem sg_drop_42 : signImage.code.drop 2140 = CODE_ht_open3 ++ (CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))))) :=
  sg_drop_next (n := 15) sg_drop_41 (by decide +kernel)

theorem codeAt_SG_ht_open3 : CodeAt signImage SG_PC_ht_open3 CODE_ht_open3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ht_open3 <+: signImage.code.drop 2140
  rw [sg_drop_42]
  exact List.prefix_append _ _

abbrev SG_PC_open_pad : BitVec 64 := 0x3194#64

private theorem sg_drop_43 : signImage.code.drop 2149 = CODE_open_pad ++ (CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))))) :=
  sg_drop_next (n := 9) sg_drop_42 (by decide +kernel)

theorem codeAt_SG_open_pad : CodeAt signImage SG_PC_open_pad CODE_open_pad := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_open_pad <+: signImage.code.drop 2149
  rw [sg_drop_43]
  exact List.prefix_append _ _

abbrev SG_PC_ht_sign : BitVec 64 := 0x3224#64

private theorem sg_drop_44 : signImage.code.drop 2185 = CODE_ht_sign ++ (CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))))) :=
  sg_drop_next (n := 36) sg_drop_43 (by decide +kernel)

theorem codeAt_SG_ht_sign : CodeAt signImage SG_PC_ht_sign CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_ht_sign <+: signImage.code.drop 2185
  rw [sg_drop_44]
  exact List.prefix_append _ _

abbrev SG_PC_hs_again : BitVec 64 := 0x34a0#64
theorem codeAt_SG_hs_again : CodeAt signImage SG_PC_hs_again CODE_hs_again := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hs_again <+: signImage.code.drop (2185 + 159)
  rw [← List.drop_drop, sg_drop_44,
    List.drop_append_of_le_length (by decide +kernel : 159 ≤ CODE_ht_sign.length)]
  have slice : (CODE_ht_sign.drop 159).take 23 = CODE_hs_again := by decide +kernel
  exact (slice ▸ List.take_prefix 23 (CODE_ht_sign.drop 159)).trans (List.prefix_append _ _)

abbrev SG_PC_u_stop : BitVec 64 := 0x34fc#64
theorem codeAt_SG_u_stop : CodeAt signImage SG_PC_u_stop CODE_u_stop := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u_stop <+: signImage.code.drop (2185 + 182)
  rw [← List.drop_drop, sg_drop_44,
    List.drop_append_of_le_length (by decide +kernel : 182 ≤ CODE_ht_sign.length)]
  have slice : (CODE_ht_sign.drop 182).take 18 = CODE_u_stop := by decide +kernel
  exact (slice ▸ List.take_prefix 18 (CODE_ht_sign.drop 182)).trans (List.prefix_append _ _)

abbrev SG_PC_hs_path : BitVec 64 := 0x35f8#64

private theorem sg_drop_45 : signImage.code.drop 2430 = CODE_hs_path ++ (CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))))) :=
  sg_drop_next (n := 245) sg_drop_44 (by decide +kernel)

theorem codeAt_SG_hs_path : CodeAt signImage SG_PC_hs_path CODE_hs_path := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hs_path <+: signImage.code.drop 2430
  rw [sg_drop_45]
  exact List.prefix_append _ _

abbrev SG_PC_hs_coefs : BitVec 64 := 0x3654#64

private theorem sg_drop_46 : signImage.code.drop 2453 = CODE_hs_coefs ++ (CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))))) :=
  sg_drop_next (n := 23) sg_drop_45 (by decide +kernel)

theorem codeAt_SG_hs_coefs : CodeAt signImage SG_PC_hs_coefs CODE_hs_coefs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hs_coefs <+: signImage.code.drop 2453
  rw [sg_drop_46]
  exact List.prefix_append _ _

abbrev SG_PC_pack_sig : BitVec 64 := 0x3668#64

private theorem sg_drop_47 : signImage.code.drop 2458 = CODE_pack_sig ++ (CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))))) :=
  sg_drop_next (n := 5) sg_drop_46 (by decide +kernel)

theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_pack_sig <+: signImage.code.drop 2458
  rw [sg_drop_47]
  exact List.prefix_append _ _

abbrev SG_PC_fold_buf : BitVec 64 := 0x3a40#64

private theorem sg_drop_48 : signImage.code.drop 2704 = CODE_fold_buf ++ (CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))))) :=
  sg_drop_next (n := 246) sg_drop_47 (by decide +kernel)

theorem codeAt_SG_fold_buf : CodeAt signImage SG_PC_fold_buf CODE_fold_buf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_fold_buf <+: signImage.code.drop 2704
  rw [sg_drop_48]
  exact List.prefix_append _ _

abbrev SG_PC_run_fold : BitVec 64 := 0x3a5c#64

theorem sg_drop_49 : signImage.code.drop 2711 = CODE_run_fold ++ (CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))))) :=
  sg_drop_next (n := 7) sg_drop_48 (by decide +kernel)

theorem codeAt_SG_run_fold : CodeAt signImage SG_PC_run_fold CODE_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_run_fold <+: signImage.code.drop 2711
  rw [sg_drop_49]
  exact List.prefix_append _ _

end ShrincsGolfCandidate.S2769.Machine
