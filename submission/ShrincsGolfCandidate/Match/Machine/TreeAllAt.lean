import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

def entSG : TreeEnt := ⟨SgVm.NAT_PC_run_chain, SgVm.NAT_PC_run_fold, SgVm.NAT_PC_fold_buf, SgVm.NAT_PC_hout_nodem, SgVm.NAT_PC_mulmod, SgVm.NAT_PC_leaf_pos, SgVm.NAT_PC_ht_leaf, SgVm.NAT_PC_ht_tree, SgVm.NAT_PC_ms_search, SgVm.NAT_PC_dbl⟩
theorem treeAt_SG : TreeLayout SgVm.emuSignImage entSG SgVm.NAT_PC_open_pad := ⟨SgVm.codeAt_NAT_run_chain, ⟨SgNat.runFoldLow_nat, SgNat.runFoldHigh_nat, SgNat.foldBuf_nat⟩, SgVm.codeAt_NAT_hout_nodem, SgNat.fieldAt_nat, SgVm.codeAt_NAT_leaf_pos,
  rfl,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 0 33 (by decide +kernel)
    exact h),
  ⟨0xf0dff0ef#32, _, SgVm.codeAt_NAT_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 34 18 (by decide +kernel)
    exact h),
  ⟨0x611000ef#32, _, SgVm.codeAt_NAT_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 53 10 (by decide +kernel)
    exact h),
  ⟨0x5e5000ef#32, _, SgVm.codeAt_NAT_ht_leaf.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 64 5 (by decide +kernel)
    exact h),
  SparseAt.calls.1,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 70 11 (by decide +kernel)
    exact h),
  ⟨0x6fc000ef#32, _, SgVm.codeAt_NAT_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 82 14 (by decide +kernel)
    exact h),
  ⟨0x720000ef#32, _, SgVm.codeAt_NAT_ht_leaf.piece 96 1 (by decide +kernel) , rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_leaf.piece 97 12 (by decide +kernel)
    exact h),
  rfl, SgVm.codeAt_NAT_saveTen,
  (by
    have h := SgVm.codeAt_NAT_ht_tree.piece 0 32 (by decide +kernel)
    exact h),
  ⟨0xc1dff0ef#32, _, SgVm.codeAt_NAT_ht_tree.piece 32 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_tree.piece 33 17 (by decide +kernel)
    exact h),
  ⟨0xd85ff0ef#32, _, SgVm.codeAt_NAT_ht_tree.piece 50 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_tree.piece 51 5 (by decide +kernel)
    exact h),
  ⟨0xd51ff0ef#32, _, SgVm.codeAt_NAT_ht_tree.piece 56 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_tree.piece 57 16 (by decide +kernel)
    exact h),
  ⟨0xf19fe0ef#32, _, SgVm.codeAt_NAT_ht_tree.piece 73 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := SgVm.codeAt_NAT_ht_tree.piece 74 13 (by decide +kernel)
    exact h),
  (by
    have h := SgVm.codeAt_NAT_dbl.piece 0 18 (by decide +kernel)
    exact h),
  ⟨0xb0cff06f#32, _, SgVm.codeAt_NAT_dbl.piece 18 1 (by decide +kernel), rfl, by decide⟩,
  SgVm.codeAt_NAT_dblExit.piece 0 1 (by decide +kernel),
  ⟨0x0080006f#32, _, SgVm.codeAt_NAT_dblExit.piece 1 1 (by decide +kernel), rfl, by decide⟩⟩

end ShrincsGolfCandidate.S2769.Machine
