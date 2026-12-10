import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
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
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf, KG_PC_ht_tree - 0x28#64, KG_PC_ms_search + 20#64,
  KG_PC_ht_leaf, KG_PC_ht_tree, false⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem, ⟨codeAt_KG_mulmod, codeAt_KG_coefs, codeAt_KG_poly_at⟩, codeAt_KG_leaf_pos,
  (by
    have h := codeAt_KG_ht_leaf.piece 11 21 (by decide +kernel)
    exact h),
  ⟨0xf2dff0ef#32, _, codeAt_KG_ht_leaf.piece 32 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 33 17 (by decide +kernel)
    exact h),
  ⟨0x1e4000ef#32, _, codeAt_KG_ht_leaf.piece 50 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 51 10 (by decide +kernel)
    exact h),
  ⟨0x1b8000ef#32, _, codeAt_KG_ht_leaf.piece 61 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 62 5 (by decide +kernel)
    exact h),
  ⟨0x1a0000ef#32, _, codeAt_KG_ht_leaf.piece 67 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 68 10 (by decide +kernel)
    exact h),
  ⟨0xef4ff0ef#32, _, codeAt_KG_ht_leaf.piece 78 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 79 14 (by decide +kernel)
    exact h),
  ⟨0xb19ff0ef#32, _, codeAt_KG_ht_leaf.piece 93 1 (by decide +kernel), rfl, by decide⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 2 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xc7dff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 22 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 23 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xdbdff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 39 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 40 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x878ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 45 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 46 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x864ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 62 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_old (by have h := codeAt_KG_ht_leaf.piece 0 11 (by decide +kernel); exact h) rfl rfl,
  TreeT.leafEpi_old (by have h := codeAt_KG_ht_leaf.piece 94 12 (by decide +kernel); exact h)⟩

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := 0x2020#64
abbrev SG_PV_ht_tree : BitVec 64 := 0x2178#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 2 21 (by decide +kernel)
    exact h),
  ⟨0xf35ff0ef#32, _, codeAt_SG_ht_leaf.piece 23 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 24 17 (by decide +kernel)
    exact h),
  ⟨0x484010ef#32, _, codeAt_SG_ht_leaf.piece 41 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 42 10 (by decide +kernel)
    exact h),
  ⟨0x458010ef#32, _, codeAt_SG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 53 5 (by decide +kernel)
    exact h),
  ⟨0x440010ef#32, _, codeAt_SG_ht_leaf.piece 58 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 59 10 (by decide +kernel)
    exact h),
  ⟨0x958ff0ef#32, _, codeAt_SG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 70 14 (by decide +kernel)
    exact h),
  ⟨0xad5ff0ef#32, _, codeAt_SG_ht_leaf.piece 84 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 2 20 (by decide +kernel)
    exact h),
  ⟨0xcadff0ef#32, _, codeAt_SG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 23 16 (by decide +kernel)
    exact h),
  ⟨0xe09ff0ef#32, _, codeAt_SG_ht_tree.piece 39 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 40 5 (by decide +kernel)
    exact h),
  ⟨0xdd5ff0ef#32, _, codeAt_SG_ht_tree.piece 45 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 46 16 (by decide +kernel)
    exact h),
  ⟨0x848ff0ef#32, _, codeAt_SG_ht_tree.piece 62 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign, `ra` only in keygen. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)
theorem treePK_KG : TreeProK keygenImage entKG :=
  TreeT.treeProK_old (codeAt_cast (codeAt_KG_ht_tree.piece 0 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem treeXK_KG : TreeEpiK keygenImage entKG :=
  TreeT.treeEpiK_old (codeAt_cast (codeAt_KG_ht_tree.piece 63 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.S2769.Machine
