import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf, KG_PC_ht_tree, KG_PC_ms_search, KG_PC_dbl⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem, ⟨codeAt_KG_mulmod, codeAt_KG_coefs, codeAt_KG_poly_at⟩, codeAt_KG_leaf_pos,
  (by
    have h := codeAt_KG_ht_leaf.piece 0 33 (by decide +kernel)
    exact h),
  ⟨0xf0dff0ef#32, _, codeAt_KG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 34 18 (by decide +kernel)
    exact h),
  ⟨0x25c000ef#32, _, codeAt_KG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 53 10 (by decide +kernel)
    exact h),
  ⟨0x230000ef#32, _, codeAt_KG_ht_leaf.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 64 5 (by decide +kernel)
    exact h),
  ⟨0x218000ef#32, _, codeAt_KG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0x1cc000ef#32, _, codeAt_KG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 82 14 (by decide +kernel)
    exact h),
  ⟨0x2ec000ef#32, _, codeAt_KG_ht_leaf.piece 96 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 97 12 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_tree.piece 0 32 (by decide +kernel)
    exact h),
  ⟨0xc1dff0ef#32, _, codeAt_KG_ht_tree.piece 32 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_tree.piece 33 17 (by decide +kernel)
    exact h),
  ⟨0xd85ff0ef#32, _, codeAt_KG_ht_tree.piece 50 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_tree.piece 51 5 (by decide +kernel)
    exact h),
  ⟨0xd51ff0ef#32, _, codeAt_KG_ht_tree.piece 56 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_tree.piece 57 16 (by decide +kernel)
    exact h),
  ⟨0xf19fe0ef#32, _, codeAt_KG_ht_tree.piece 73 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_tree.piece 74 13 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_dbl.piece 0 4 (by decide +kernel)
    exact h),
  ⟨0xf80ff06f#32, _, codeAt_KG_dbl.piece 4 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_dbl.piece 5 24 (by decide +kernel)
    exact h),
  ⟨0xf1cff0ef#32, _, codeAt_KG_dbl.piece 29 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_dbl.piece 30 6 (by decide +kernel)
    exact h)⟩

def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree, SG_PC_ms_search, SG_PC_dbl⟩
theorem treeAt_SG : TreeLayout signImage entSG SG_PC_open_pad := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 0 33 (by decide +kernel)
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
  SparseAt.calls.1,
  (by
    have h := codeAt_SG_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0x774010ef#32, _, codeAt_SG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 82 14 (by decide +kernel)
    exact h),
  ⟨0x5c1010ef#32, _, codeAt_SG_ht_leaf.piece 96 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 97 12 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_ht_tree.piece 0 32 (by decide +kernel)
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
  (by
    have h := codeAt_SG_ht_tree.piece 74 13 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_dbl.piece 0 4 (by decide +kernel)
    exact h),
  ⟨0xcadfd06f#32, _, codeAt_SG_dbl.piece 4 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_dbl.piece 5 24 (by decide +kernel)
    exact h),
  ⟨0xc49fd0ef#32, _, codeAt_SG_dbl.piece 29 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_dbl.piece 30 6 (by decide +kernel)
    exact h)⟩

end ShrincsGolfCandidate.S2769.Machine
