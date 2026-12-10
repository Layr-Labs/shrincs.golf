import ShrincsGolfCandidate.Match.Machine.ImgSignLayout5

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8192

abbrev SG_PC_fold_go : BitVec 64 := 0x3b98#64

private theorem sg_drop_50 : signImage.code.drop 2790 = CODE_SG_fold_go ++ (CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))))) :=
  sg_drop_next (n := 79) sg_drop_49 (by decide +kernel)

theorem codeAt_SG_fold_go : CodeAt signImage SG_PC_fold_go CODE_SG_fold_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_SG_fold_go <+: signImage.code.drop 2790
  rw [sg_drop_50]
  exact List.prefix_append _ _

abbrev SG_PC_fold_ok : BitVec 64 := 0x3b9c#64

private theorem sg_drop_51 : signImage.code.drop 2791 = CODE_fold_ok ++ (CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))))) :=
  sg_drop_next (n := 1) sg_drop_50 (by decide +kernel)

theorem codeAt_SG_fold_ok : CodeAt signImage SG_PC_fold_ok CODE_fold_ok := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_fold_ok <+: signImage.code.drop 2791
  rw [sg_drop_51]
  exact List.prefix_append _ _

abbrev SG_PC_u1_offers : BitVec 64 := 0x3bd0#64

private theorem sg_drop_52 : signImage.code.drop 2804 = CODE_u1_offers ++ (CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))))) :=
  sg_drop_next (n := 13) sg_drop_51 (by decide +kernel)

theorem codeAt_SG_u1_offers : CodeAt signImage SG_PC_u1_offers CODE_u1_offers := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u1_offers <+: signImage.code.drop 2804
  rw [sg_drop_52]
  exact List.prefix_append _ _

abbrev SG_PC_u_offer : BitVec 64 := 0x3c84#64

private theorem sg_drop_53 : signImage.code.drop 2849 = CODE_u_offer ++ (CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)))) :=
  sg_drop_next (n := 45) sg_drop_52 (by decide +kernel)

theorem codeAt_SG_u_offer : CodeAt signImage SG_PC_u_offer CODE_u_offer := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u_offer <+: signImage.code.drop 2849
  rw [sg_drop_53]
  exact List.prefix_append _ _

abbrev SG_PC_u_word : BitVec 64 := 0x3d0c#64

private theorem sg_drop_54 : signImage.code.drop 2883 = CODE_u_word ++ (CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0))) :=
  sg_drop_next (n := 34) sg_drop_53 (by decide +kernel)

theorem codeAt_SG_u_word : CodeAt signImage SG_PC_u_word CODE_u_word := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u_word <+: signImage.code.drop 2883
  rw [sg_drop_54]
  exact List.prefix_append _ _

abbrev SG_PC_u_hit : BitVec 64 := 0x3d78#64

private theorem sg_drop_55 : signImage.code.drop 2910 = CODE_u_hit ++ (CODE_u2_root ++ (CODE_hs_pre0)) :=
  sg_drop_next (n := 27) sg_drop_54 (by decide +kernel)

theorem codeAt_SG_u_hit : CodeAt signImage SG_PC_u_hit CODE_u_hit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u_hit <+: signImage.code.drop 2910
  rw [sg_drop_55]
  exact List.prefix_append _ _

abbrev SG_PC_u2_root : BitVec 64 := 0x3dd8#64

private theorem sg_drop_56 : signImage.code.drop 2934 = CODE_u2_root ++ (CODE_hs_pre0) :=
  sg_drop_next (n := 24) sg_drop_55 (by decide +kernel)

theorem codeAt_SG_u2_root : CodeAt signImage SG_PC_u2_root CODE_u2_root := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_u2_root <+: signImage.code.drop 2934
  rw [sg_drop_56]
  exact List.prefix_append _ _

abbrev SG_PC_hs_pre0 : BitVec 64 := 0x3efc#64

theorem sg_drop_57 : signImage.code.drop 3007 = CODE_hs_pre0 :=
  sg_drop_next (n := 73) sg_drop_56 (by decide +kernel)

theorem codeAt_SG_hs_pre0 : CodeAt signImage SG_PC_hs_pre0 CODE_hs_pre0 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change CODE_hs_pre0 <+: signImage.code.drop 3007
  rw [sg_drop_57]

end ShrincsGolfCandidate.S2769.Machine
