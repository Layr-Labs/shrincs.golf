import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.TreeFrameSG

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

/-- A piece of code under another spelling of its address and of its words. -/
theorem codeAt_cast {image : Image} {a b : Word} {c c' : List (BitVec 32)} (h : CodeAt image a c) (ha : a = b) (hc : c = c') : CodeAt image b c' := by
  subst ha; subst hc; exact h

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := SG_PC_ht_leaf - 36#64
abbrev SG_PV_ht_tree : BitVec 64 := SG_PC_ht_tree - 40#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true, SG_PC_SG_dbl⟩
theorem treeAt_SG : TreeAt hybridSignImage entSG := ⟨codeAt_HYB_run_chain, ⟨runFoldLow_HYB, runFoldHigh_HYB, foldBuf_HYB, by decide⟩, codeAt_HYB_hout_nodem,
  ⟨⟨rfl, rfl⟩, codeAt_HYB_mulmod, codeAt_cold codeAt_SG_coefs, codeAt_HYB_poly_at⟩, codeAt_cold codeAt_SG_leaf_pos,
  (by
    have h := (codeAt_cold codeAt_SG_ht_leaf).piece 2 23 (by decide +kernel)
    exact h),
  ⟨0x9cdff0ef#32, _, (codeAt_cold codeAt_SG_ht_leaf).piece 25 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_leaf).piece 26 12 (by decide +kernel)
    exact h),
  ⟨0xabcff0ef#32, _, (codeAt_cold codeAt_SG_ht_leaf).piece 38 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_leaf).piece 39 11 (by decide +kernel)
    exact h),
  ⟨0xa8cff0ef#32, _, (codeAt_cold codeAt_SG_ht_leaf).piece 50 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_leaf).piece 51 9 (by decide +kernel)
    exact h),
  ⟨0xc51fe0ef#32, _, (codeAt_cold codeAt_SG_ht_leaf).piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_leaf).piece 61 9 (by decide +kernel)
    exact h),
  ⟨0x6cd000ef#32, _, (codeAt_cold codeAt_SG_ht_leaf).piece 70 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_tree).piece 2 20 (by decide +kernel)
    exact h),
  ⟨0xd9dff0ef#32, _, (codeAt_cold codeAt_SG_ht_tree).piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_tree).piece 23 15 (by decide +kernel)
    exact h),
  ⟨0xe45ff0ef#32, _, (codeAt_cold codeAt_SG_ht_tree).piece 38 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_tree).piece 39 5 (by decide +kernel)
    exact h),
  ⟨0xd0dff0ef#32, _, (codeAt_cold codeAt_SG_ht_tree).piece 44 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := (codeAt_cold codeAt_SG_ht_tree).piece 45 16 (by decide +kernel)
    exact h),
  ⟨0xe34fe0ef#32, _, (codeAt_cold codeAt_SG_ht_tree).piece 61 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl,
  rfl,
  (codeAt_cold codeAt_SG_SG_dbl).piece 0 4 (by decide),
  ⟨0x974fe06f#32, _, (codeAt_cold codeAt_SG_SG_dbl).piece 4 1 (by decide), rfl, by decide⟩,
  (codeAt_cold codeAt_SG_SG_dbl).piece 5 24 (by decide),
  ⟨0x910fe0ef#32, _, (codeAt_cold codeAt_SG_SG_dbl).piece 29 1 (by decide), rfl, by decide⟩,
  (codeAt_cold codeAt_SG_SG_dbl).piece 30 6 (by decide)⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign (cold VM). -/
theorem treeP_SG : TreePro entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi entSG := TreeT.treeEpi_SG (by decide)

end ShrincsGolfCandidate.S2769.Machine
