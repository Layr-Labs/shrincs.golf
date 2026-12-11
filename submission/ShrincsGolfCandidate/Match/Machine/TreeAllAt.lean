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

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := (SG_PC_ht_leaf - 36#64)
abbrev SG_PV_ht_tree : BitVec 64 := (SG_PC_ht_tree - 40#64)
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, 0#64, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, TreeT.leafFoldSetup_inline (codeAt_SG_ht_leaf.piece 68 5 (by decide))⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod,
    codeAt_cast (codeAt_SG_coefs.piece 2 59 (by decide)) (by decide) (by decide +kernel),
    TreeT.coefsPro_at (first := 0) (pcS := SG_PC_save) (codeAt_cast codeAt_SG_save (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_coefs.piece 0 2 (by decide)) (by decide) rfl) 0x11e8#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    TreeT.coefsEpi_at (first := 0) (pcR := SG_PC_restore) (codeAt_cast codeAt_SG_restore (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_coefs.piece 61 2 (by decide)) (by decide) rfl) 0xde4#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    codeAt_cast (codeAt_SG_poly_at.piece 2 12 (by decide)) (by decide) (by decide +kernel),
    TreeT.polyPro_at (first := 0) (pcS := SG_PC_save) (codeAt_cast codeAt_SG_save (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_poly_at.piece 0 2 (by decide)) (by decide) rfl) 0x1104#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
    TreeT.polyEpi_at (first := 0) (pcR := SG_PC_restore) (codeAt_cast codeAt_SG_restore (by decide) (by decide +kernel)) (by decide)
      (codeAt_cast (codeAt_SG_poly_at.piece 14 2 (by decide)) (by decide) rfl) 0xdbc#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 2 21 (by decide +kernel)
    exact h),
  ⟨0xf65ff0ef#32, _, codeAt_SG_ht_leaf.piece 23 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 24 17 (by decide +kernel)
    exact h),
  ⟨0x41c010ef#32, _, codeAt_SG_ht_leaf.piece 41 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 42 10 (by decide +kernel)
    exact h),
  ⟨0x3f0010ef#32, _, codeAt_SG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 53 5 (by decide +kernel)
    exact h),
  ⟨0x3d8010ef#32, _, codeAt_SG_ht_leaf.piece 58 1 (by decide +kernel), rfl, by decide⟩,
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
  ⟨0x904ff0ef#32, _, codeAt_SG_ht_tree.piece 45 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 46 16 (by decide +kernel)
    exact h),
  ⟨0x8f0ff0ef#32, _, codeAt_SG_ht_tree.piece 62 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)

end ShrincsGolfCandidate.S2769.Machine
