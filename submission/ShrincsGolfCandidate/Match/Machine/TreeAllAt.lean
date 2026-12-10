import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.TreeFrameOld

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

/-- A piece of code under another spelling of its address and of its words. -/
theorem codeAt_cast {image : Image} {a b : Word} {c c' : List (BitVec 32)} (h : CodeAt image a c) (ha : a = b) (hc : c = c') : CodeAt image b c' := by
  subst ha; subst hc; exact h

/-- Keygen: `KG_tree` has a two-word entry and a two-word exit, so its body base is 0x28 below the routine. -/
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf, KG_PC_ht_tree - 0x28#64, KG_PC_ms_search,
  KG_PC_ht_leaf, KG_PC_ht_tree, false⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem, ⟨codeAt_KG_mulmod, codeAt_KG_coefs, codeAt_KG_poly_at⟩, codeAt_KG_leaf_pos,
  (by
    have h := codeAt_KG_ht_leaf.piece 11 22 (by decide +kernel)
    exact h),
  ⟨0xf29ff0ef#32, _, codeAt_KG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 34 18 (by decide +kernel)
    exact h),
  ⟨0x1ec000ef#32, _, codeAt_KG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 53 10 (by decide +kernel)
    exact h),
  ⟨0x1c0000ef#32, _, codeAt_KG_ht_leaf.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 64 5 (by decide +kernel)
    exact h),
  ⟨0x1a8000ef#32, _, codeAt_KG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0xea4ff0ef#32, _, codeAt_KG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 82 14 (by decide +kernel)
    exact h),
  ⟨0xaedff0ef#32, _, codeAt_KG_ht_leaf.piece 96 1 (by decide +kernel), rfl, by decide⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 2 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xc61ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 22 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 23 17 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xdadff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 40 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 41 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xff5fe0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 46 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 47 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xfcdfe0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 63 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_old (by have h := codeAt_KG_ht_leaf.piece 0 11 (by decide +kernel); exact h) rfl rfl,
  TreeT.leafEpi_old (by have h := codeAt_KG_ht_leaf.piece 97 12 (by decide +kernel); exact h)⟩

def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, false⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 11 22 (by decide +kernel)
    exact h),
  ⟨0xf0dff0ef#32, _, codeAt_SG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 34 18 (by decide +kernel)
    exact h),
  ⟨0x005010ef#32, _, codeAt_SG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 53 10 (by decide +kernel)
    exact h),
  ⟨0x7d8010ef#32, _, codeAt_SG_ht_leaf.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 64 5 (by decide +kernel)
    exact h),
  ⟨0x7c0010ef#32, _, codeAt_SG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0x774010ef#32, _, codeAt_SG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 82 14 (by decide +kernel)
    exact h),
  ⟨0xa7dff0ef#32, _, codeAt_SG_ht_leaf.piece 96 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 12 20 (by decide +kernel)
    exact h),
  ⟨0xc1dff0ef#32, _, codeAt_SG_ht_tree.piece 32 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 33 17 (by decide +kernel)
    exact h),
  ⟨0xd85ff0ef#32, _, codeAt_SG_ht_tree.piece 50 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 51 5 (by decide +kernel)
    exact h),
  ⟨0xd51ff0ef#32, _, codeAt_SG_ht_tree.piece 56 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 57 16 (by decide +kernel)
    exact h),
  ⟨0xf19fe0ef#32, _, codeAt_SG_ht_tree.piece 73 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_old (by have h := codeAt_SG_ht_leaf.piece 0 11 (by decide +kernel); exact h) rfl rfl,
  TreeT.leafEpi_old (by have h := codeAt_SG_ht_leaf.piece 97 12 (by decide +kernel); exact h)⟩

/-- Entry and exit of `ht_tree`: all saved registers in sign, `ra` only in keygen. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_old (by have h := codeAt_SG_ht_tree.piece 0 12 (by decide +kernel); exact h) rfl
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_old (by have h := codeAt_SG_ht_tree.piece 74 13 (by decide +kernel); exact h)
theorem treePK_KG : TreeProK keygenImage entKG :=
  TreeT.treeProK_old (codeAt_cast (codeAt_KG_ht_tree.piece 0 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem treeXK_KG : TreeEpiK keygenImage entKG :=
  TreeT.treeEpiK_old (codeAt_cast (codeAt_KG_ht_tree.piece 64 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.S2769.Machine
