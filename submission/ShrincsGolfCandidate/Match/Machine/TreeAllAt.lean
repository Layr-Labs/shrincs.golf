import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf, KG_PC_ht_tree, KG_PC_ms_search⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem, ⟨codeAt_KG_mulmod, codeAt_KG_coefs, codeAt_KG_poly_at⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 0 33 (by decide +kernel)
    exact h),
  ⟨0xf11ff0ef#32, _, codeAt_KG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 34 6 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_leaf.piece 65 4 (by decide +kernel)
    exact h),
  ⟨0x16c000ef#32, _, codeAt_KG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0x120000ef#32, _, codeAt_KG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 82 15 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_leaf.piece 97 12 (by decide +kernel)
    exact h)⟩

def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree, SG_PC_ms_search⟩
theorem treeAt_SG : TreeLayout signImage entSG SG_PC_open_pad := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 0 33 (by decide +kernel)
    exact h),
  ⟨0xf0dff0ef#32, _, codeAt_SG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 34 6 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_ht_leaf.piece 65 4 (by decide +kernel)
    exact h),
  SparseAt.calls.1,
  (by
    have h := codeAt_SG_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0x6fc010ef#32, _, codeAt_SG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 82 15 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_ht_leaf.piece 97 12 (by decide +kernel)
    exact h)⟩

/-- The routine `ht_tree` of the signer. -/
instance treeCode_SG : TreeCode signImage entSG := ⟨
  (by
    have h := codeAt_SG_ht_tree.piece 0 30 (by decide +kernel)
    exact h),
  ⟨0xc25ff0ef#32, _, codeAt_SG_ht_tree.piece 30 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 31 10 (by decide +kernel)
    exact h),
  ⟨0xda9ff0ef#32, _, codeAt_SG_ht_tree.piece 41 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 42 1 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_ht_tree.piece 58 6 (by decide +kernel)
    exact h),
  ⟨0xf6dfe0ef#32, _, codeAt_SG_ht_tree.piece 64 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 65 13 (by decide +kernel)
    exact h)⟩

end ShrincsGolfCandidate.S2769.Machine
