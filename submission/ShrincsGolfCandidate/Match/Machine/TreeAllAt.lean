import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeFrameSG

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

/-- A piece of code under another spelling of its address and of its words. -/
theorem codeAt_cast {image : Image} {a b : Word} {c c' : List (BitVec 32)} (h : CodeAt image a c) (ha : a = b) (hc : c = c') : CodeAt image b c' := by
  subst ha; subst hc; exact h

/-- Keygen: `KG_tree` has a two-word entry and a two-word exit, so its body base is 0x28 below the routine (as in sign, where the
shared save block makes the entry short). -/
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf - 12#64, KG_PC_ht_tree - 0x2c#64, KG_PC_ms_search + 24#64,
  KG_PC_ht_leaf, KG_PC_ht_tree, false⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, TreeT.leafFoldSetup_call
    (codeAt_KG_ht_leaf.piece 74 1 (by decide))
    ⟨0xff4ff0ef#32, _, codeAt_KG_ht_leaf.piece 75 1 (by decide), rfl, by decide⟩
    foldBuf_KG (codeAt_KG_ht_leaf.piece 76 3 (by decide))⟩, codeAt_KG_hout_nodem, ⟨codeAt_KG_mulmod,
    codeAt_cast (codeAt_KG_coefs.piece 2 59 (by decide)) (by decide) (by decide +kernel),
    TreeT.coefsPro_at (first := 4) (pcS := KG_PC_field_save - 16#64) (codeAt_cast codeAt_KG_field_save (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_KG_coefs.piece 0 2 (by decide)) (by decide) rfl) 0x4f4#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    TreeT.coefsEpi_at (first := 4) (pcR := KG_PC_field_restore - 16#64) (codeAt_cast codeAt_KG_field_restore (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_KG_coefs.piece 61 2 (by decide)) (by decide) rfl) 0x428#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    codeAt_cast (codeAt_KG_poly_at.piece 2 12 (by decide)) (by decide) (by decide +kernel),
    TreeT.polyPro_at (first := 4) (pcS := KG_PC_field_save - 16#64) (codeAt_cast codeAt_KG_field_save (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_KG_poly_at.piece 0 2 (by decide)) (by decide) rfl) 0x410#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    TreeT.polyEpi_at (first := 4) (pcR := KG_PC_field_restore - 16#64) (codeAt_cast codeAt_KG_field_restore (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_KG_poly_at.piece 14 2 (by decide)) (by decide) rfl) 0x400#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)⟩, codeAt_KG_leaf_pos,
  (by
    have h := codeAt_KG_ht_leaf.piece 8 21 (by decide +kernel)
    exact h),
  ⟨0xf4dff0ef#32, _, codeAt_KG_ht_leaf.piece 29 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 30 17 (by decide +kernel)
    exact h),
  ⟨0x1cc000ef#32, _, codeAt_KG_ht_leaf.piece 47 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 48 10 (by decide +kernel)
    exact h),
  ⟨0x1a0000ef#32, _, codeAt_KG_ht_leaf.piece 58 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 59 5 (by decide +kernel)
    exact h),
  ⟨0x188000ef#32, _, codeAt_KG_ht_leaf.piece 64 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 65 9 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_leaf.piece 79 11 (by decide +kernel)
    exact h),
  ⟨0xc19ff0ef#32, _, codeAt_KG_ht_leaf.piece 90 1 (by decide +kernel), rfl, by decide⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 1 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xce1ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 21 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 22 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xdd9ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 38 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 39 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x988ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 44 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 45 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x978ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 61 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_old (codeAt_cast (codeAt_KG_ht_leaf.piece 0 8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) rfl,
  TreeT.leafEpi_old (codeAt_cast (codeAt_KG_ht_leaf.piece 91 8 (by decide +kernel)) (by decide +kernel) (by decide +kernel))
    ⟨0x0a00006f#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 99 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩ rfl⟩

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := (SG_PC_ht_leaf - 36#64)
abbrev SG_PV_ht_tree : BitVec 64 := (SG_PC_ht_tree - 40#64)
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, 0#64, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, TreeT.leafFoldSetup_inline (codeAt_SG_ht_leaf.piece 68 5 (by decide))⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod,
    codeAt_cast (codeAt_SG_coefs.piece 2 59 (by decide)) (by decide) (by decide +kernel),
    TreeT.coefsPro_at (first := 0) (pcS := SG_PC_save) (codeAt_cast codeAt_SG_save (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_coefs.piece 0 2 (by decide)) (by decide) rfl) 0x124c#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    TreeT.coefsEpi_at (first := 0) (pcR := SG_PC_restore) (codeAt_cast codeAt_SG_restore (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_coefs.piece 61 2 (by decide)) (by decide) rfl) 0xe2c#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    codeAt_cast (codeAt_SG_poly_at.piece 2 12 (by decide)) (by decide) (by decide +kernel),
    TreeT.polyPro_at (first := 0) (pcS := SG_PC_save) (codeAt_cast codeAt_SG_save (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_poly_at.piece 0 2 (by decide)) (by decide) rfl) 0x1168#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    TreeT.polyEpi_at (first := 0) (pcR := SG_PC_restore) (codeAt_cast codeAt_SG_restore (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_poly_at.piece 14 2 (by decide)) (by decide) rfl) 0xe04#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 2 21 (by decide +kernel)
    exact h),
  ⟨0xf65ff0ef#32, _, codeAt_SG_ht_leaf.piece 23 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 24 17 (by decide +kernel)
    exact h),
  ⟨0x4c4010ef#32, _, codeAt_SG_ht_leaf.piece 41 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 42 10 (by decide +kernel)
    exact h),
  ⟨0x498010ef#32, _, codeAt_SG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 53 5 (by decide +kernel)
    exact h),
  ⟨0x480010ef#32, _, codeAt_SG_ht_leaf.piece 58 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 59 9 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_ht_leaf.piece 73 11 (by decide +kernel)
    exact h),
  ⟨0xb39ff0ef#32, _, codeAt_SG_ht_leaf.piece 84 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 2 20 (by decide +kernel)
    exact h),
  ⟨0xd11ff0ef#32, _, codeAt_SG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 23 16 (by decide +kernel)
    exact h),
  ⟨0xe09ff0ef#32, _, codeAt_SG_ht_tree.piece 39 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 40 5 (by decide +kernel)
    exact h),
  ⟨0x8c0ff0ef#32, _, codeAt_SG_ht_tree.piece 45 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 46 16 (by decide +kernel)
    exact h),
  ⟨0x8acff0ef#32, _, codeAt_SG_ht_tree.piece 62 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign, `ra` only in keygen. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)
theorem treePK_KG : TreeProK keygenImage entKG :=
  TreeT.treeProK_old (codeAt_cast (codeAt_KG_ht_tree.piece 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end ShrincsGolfCandidate.S2769.Machine
