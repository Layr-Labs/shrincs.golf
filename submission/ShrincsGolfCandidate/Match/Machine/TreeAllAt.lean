import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.TreeFrameSG

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

abbrev KG_PV_ht_leaf : BitVec 64 := 0x1e34#64
abbrev KG_PV_ht_tree : BitVec 64 := 0x1f98#64
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PV_ht_leaf, KG_PV_ht_tree, KG_PC_ms_search,
  KG_PC_ht_leaf, KG_PC_ht_tree, true⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem,
  ⟨(by exact (by decide +kernel : CODE_mulmod = mulmodC) ▸ codeAt_KG_mulmod), codeAt_KG_coefs, codeAt_KG_poly_at, codeAt_KG_save, codeAt_KG_restore⟩,
  codeAt_KG_leaf_pos,
  (by have h := codeAt_KG_ht_leaf.piece 2 22 (by decide +kernel); exact h),
  ⟨0xf05ff0ef#32, _, codeAt_KG_ht_leaf.piece 24 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_leaf.piece 25 18 (by decide +kernel); exact h),
  ⟨0x1e0000ef#32, _, codeAt_KG_ht_leaf.piece 43 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_leaf.piece 44 10 (by decide +kernel); exact h),
  ⟨0x1b4000ef#32, _, codeAt_KG_ht_leaf.piece 54 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_leaf.piece 55 5 (by decide +kernel); exact h),
  ⟨0x19c000ef#32, _, codeAt_KG_ht_leaf.piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_leaf.piece 61 11 (by decide +kernel); exact h),
  ⟨0x150000ef#32, _, codeAt_KG_ht_leaf.piece 72 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_leaf.piece 73 14 (by decide +kernel); exact h),
  ⟨0xb05ff0ef#32, _, codeAt_KG_ht_leaf.piece 87 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_tree.piece 2 20 (by decide +kernel); exact h),
  ⟨0xca1ff0ef#32, _, codeAt_KG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_tree.piece 23 17 (by decide +kernel); exact h),
  ⟨0xdf9ff0ef#32, _, codeAt_KG_ht_tree.piece 40 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_tree.piece 41 5 (by decide +kernel); exact h),
  ⟨0xdc5ff0ef#32, _, codeAt_KG_ht_tree.piece 46 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_KG_ht_tree.piece 47 16 (by decide +kernel); exact h),
  ⟨0x820ff0ef#32, _, codeAt_KG_ht_tree.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_KG rfl (by decide) rfl,
  TreeT.leafEpi_KG (by decide) rfl,
  TreeT.treePro_KG rfl (by decide),
  TreeT.treeEpi_KG (by decide)⟩

abbrev SG_PV_ht_leaf : BitVec 64 := 0x2110#64
abbrev SG_PV_ht_tree : BitVec 64 := 0x2274#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem,
  ⟨(by exact (by decide +kernel : CODE_mulmod = mulmodC) ▸ codeAt_SG_mulmod), codeAt_SG_coefs, codeAt_SG_poly_at, codeAt_SG_save, codeAt_SG_restore⟩,
  codeAt_SG_leaf_pos,
  (by have h := codeAt_SG_ht_leaf.piece 2 22 (by decide +kernel); exact h),
  ⟨0xeb1ff0ef#32, _, codeAt_SG_ht_leaf.piece 24 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_leaf.piece 25 18 (by decide +kernel); exact h),
  ⟨0x0f1010ef#32, _, codeAt_SG_ht_leaf.piece 43 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_leaf.piece 44 10 (by decide +kernel); exact h),
  ⟨0x0c5010ef#32, _, codeAt_SG_ht_leaf.piece 54 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_leaf.piece 55 5 (by decide +kernel); exact h),
  ⟨0x0ad010ef#32, _, codeAt_SG_ht_leaf.piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_leaf.piece 61 11 (by decide +kernel); exact h),
  ⟨0x434010ef#32, _, codeAt_SG_ht_leaf.piece 72 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_leaf.piece 73 14 (by decide +kernel); exact h),
  ⟨0xab1ff0ef#32, _, codeAt_SG_ht_leaf.piece 87 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_tree.piece 2 20 (by decide +kernel); exact h),
  ⟨0xc4dff0ef#32, _, codeAt_SG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_tree.piece 23 17 (by decide +kernel); exact h),
  ⟨0xdf9ff0ef#32, _, codeAt_SG_ht_tree.piece 40 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_tree.piece 41 5 (by decide +kernel); exact h),
  ⟨0xdc5ff0ef#32, _, codeAt_SG_ht_tree.piece 46 1 (by decide +kernel), rfl, by decide⟩,
  (by have h := codeAt_SG_ht_tree.piece 47 16 (by decide +kernel); exact h),
  ⟨0xfcdfe0ef#32, _, codeAt_SG_ht_tree.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl,
  TreeT.treePro_SG rfl (by decide),
  TreeT.treeEpi_SG (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine
