import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # The guest tree routines in the hybrid sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

def entSG : TreeEnt :=
  ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod,
   SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree, SG_PC_ms_search, SG_PC_dbl⟩

/-! ### Cold guest PC ranges for tree routines -/

theorem leafPos_cold_all : ∀ j < CODE_leaf_pos.length, ColdPC (SG_PC_leaf_pos + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_leaf_pos) (n := CODE_leaf_pos.length) (by decide +kernel)

theorem foldBuf_cold_all : ∀ j < CODE_fold_buf.length, ColdPC (SG_PC_fold_buf + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_fold_buf) (n := CODE_fold_buf.length) (by decide +kernel)

theorem htLeaf_cold_all : ∀ j < CODE_SG_ht_leaf.length, ColdPC (SG_PC_ht_leaf + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_ht_leaf) (n := CODE_SG_ht_leaf.length) (by decide +kernel)

theorem htTree_cold_all : ∀ j < CODE_ht_tree.length, ColdPC (SG_PC_ht_tree + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_ht_tree) (n := CODE_ht_tree.length) (by decide +kernel)

theorem openPad_cold_all : ∀ j < 30, ColdPC (SG_PC_open_pad + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_open_pad) (n := 30) (by decide +kernel)

theorem dbl_cold_all : ∀ j < 19, ColdPC (SG_PC_dbl + BitVec.ofNat 64 (4 * j)) :=
  coldRangeBool_spec (pc := SG_PC_dbl) (n := 19) (by decide +kernel)

/-! ### Code slices and calls in `signImage` for `ht_leaf`, `ht_tree`, and `dbl` -/

theorem sg_leaf_s0_init : CodeAt signImage SG_PC_ht_leaf (CODE_ht_leaf.take 22) := by
  have h := codeAt_SG_ht_leaf.piece 0 22 (by decide +kernel)
  rw [BitVec.add_zero] at h
  have eq : (CODE_SG_ht_leaf.drop 0).take 22 = CODE_ht_leaf.take 22 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_s0_zero : CodeAt signImage (SG_PC_ht_leaf + 0x58#64) CODE_zeroLoop := by
  have h := codeAt_SG_ht_leaf.piece 22 3 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 22).take 3 = CODE_zeroLoop := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_s0_z : CodeAt signImage (SG_PC_ht_leaf + 0x64#64) ((CODE_ht_leaf_s0.drop 26).take 1) := by
  have h := codeAt_SG_ht_leaf.piece 25 1 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 25).take 1 = (CODE_ht_leaf_s0.drop 26).take 1 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_s0_arg : CodeAt signImage (SG_PC_ht_leaf + 0x68#64) ((CODE_ht_leaf.drop 26).take 7) := by
  have h := codeAt_SG_ht_leaf.piece 26 7 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 26).take 7 = (CODE_ht_leaf.drop 26).take 7 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_c0 : CallAt signImage (SG_PC_ht_leaf + 0x84#64) (SG_PC_mulmod + FIELD_poly_at) :=
  ⟨0xf0dff0ef#32, _, codeAt_SG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩

theorem sg_leaf_s1 : CodeAt signImage (SG_PC_ht_leaf + 0x88#64) CODE_ht_leaf_s1 := by
  have h := codeAt_SG_ht_leaf.piece 34 18 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 34).take 18 = CODE_ht_leaf_s1 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_c1 : CallAt signImage (SG_PC_ht_leaf + 0xd0#64) SG_PC_run_fold :=
  ⟨0x005010ef#32, _, codeAt_SG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩

theorem sg_leaf_s2 : CodeAt signImage (SG_PC_ht_leaf + 0xd4#64) CODE_ht_leaf_s2 := by
  have h := codeAt_SG_ht_leaf.piece 53 10 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 53).take 10 = CODE_ht_leaf_s2 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_c2 : CallAt signImage (SG_PC_ht_leaf + 0xfc#64) SG_PC_run_fold :=
  ⟨0x7d8010ef#32, _, codeAt_SG_ht_leaf.piece 63 1 (by decide +kernel), rfl, by decide⟩

theorem sg_leaf_s3 : CodeAt signImage (SG_PC_ht_leaf + 0x100#64) CODE_ht_leaf_s3 := by
  have h := codeAt_SG_ht_leaf.piece 64 5 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 64).take 5 = CODE_ht_leaf_s3 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_c3 : CallAt signImage (SG_PC_ht_leaf + 0x114#64) SG_PC_open_pad :=
  SparseAt.calls.1

theorem sg_leaf_s4 : CodeAt signImage (SG_PC_ht_leaf + 0x118#64) leafC4 := by
  have h := codeAt_SG_ht_leaf.piece 70 11 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 70).take 11 = leafC4 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_c5 : CallAt signImage (SG_PC_ht_leaf + 0x144#64) SG_PC_fold_buf :=
  ⟨0x774010ef#32, _, codeAt_SG_ht_leaf.piece 81 1 (by decide +kernel), rfl, by decide⟩

theorem sg_leaf_s6 : CodeAt signImage (SG_PC_ht_leaf + 0x148#64) leafC5 := by
  have h := codeAt_SG_ht_leaf.piece 82 14 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 82).take 14 = leafC5 := by decide +kernel
  rwa [eq] at h

theorem sg_leaf_c4 : CallAt signImage (SG_PC_ht_leaf + 0x180#64) SG_PC_dbl :=
  ⟨0x5c1010ef#32, _, codeAt_SG_ht_leaf.piece 96 1 (by decide +kernel), rfl, by decide⟩

theorem sg_leaf_s5 : CodeAt signImage (SG_PC_ht_leaf + 0x184#64) CODE_ht_leaf_s5 := by
  have h := codeAt_SG_ht_leaf.piece 97 12 (by decide +kernel)
  have eq : (CODE_SG_ht_leaf.drop 97).take 12 = CODE_ht_leaf_s5 := by decide +kernel
  rwa [eq] at h

theorem sg_tree_s0 : CodeAt signImage SG_PC_ht_tree (CODE_ht_tree.take 32) := by
  have h := codeAt_SG_ht_tree.piece 0 32 (by decide +kernel)
  rw [BitVec.add_zero] at h
  exact h

theorem sg_tree_c0 : CallAt signImage (SG_PC_ht_tree + 0x80#64) (SG_PC_mulmod + FIELD_coefs) :=
  ⟨0xc1dff0ef#32, _, codeAt_SG_ht_tree.piece 32 1 (by decide +kernel), rfl, by decide⟩

theorem sg_tree_s1 : CodeAt signImage (SG_PC_ht_tree + 0x84#64) treeC1 := by
  have h := codeAt_SG_ht_tree.piece 33 17 (by decide +kernel)
  have eq : (CODE_ht_tree.drop 33).take 17 = treeC1 := by decide +kernel
  rwa [eq] at h

theorem sg_tree_c1 : CallAt signImage (SG_PC_ht_tree + 0xc8#64) SG_PC_ht_leaf :=
  ⟨0xd85ff0ef#32, _, codeAt_SG_ht_tree.piece 50 1 (by decide +kernel), rfl, by decide⟩

theorem sg_tree_s2 : CodeAt signImage (SG_PC_ht_tree + 0xcc#64) treeC2 := by
  have h := codeAt_SG_ht_tree.piece 51 5 (by decide +kernel)
  have eq : (CODE_ht_tree.drop 51).take 5 = treeC2 := by decide +kernel
  rwa [eq] at h

theorem sg_tree_c2 : CallAt signImage (SG_PC_ht_tree + 0xe0#64) SG_PC_leaf_pos :=
  ⟨0xd51ff0ef#32, _, codeAt_SG_ht_tree.piece 56 1 (by decide +kernel), rfl, by decide⟩

theorem sg_tree_s3 : CodeAt signImage (SG_PC_ht_tree + 0xe4#64) treeC3 := by
  have h := codeAt_SG_ht_tree.piece 57 16 (by decide +kernel)
  have eq : (CODE_ht_tree.drop 57).take 16 = treeC3 := by decide +kernel
  rwa [eq] at h

theorem sg_tree_c3 : CallAt signImage (SG_PC_ht_tree + 0x124#64) SG_PC_ms_search :=
  ⟨0xf19fe0ef#32, _, codeAt_SG_ht_tree.piece 73 1 (by decide +kernel), rfl, by decide⟩

theorem sg_tree_s4 : CodeAt signImage (SG_PC_ht_tree + 0x128#64) (CODE_ht_tree.drop 74) := by
  have h := codeAt_SG_ht_tree.piece 74 13 (by decide +kernel)
  have eq : (CODE_ht_tree.drop 74).take 13 = CODE_ht_tree.drop 74 := by decide +kernel
  rwa [eq] at h

theorem sg_dbl_s1 : CodeAt signImage SG_PC_dbl dblC1 := by
  have h := codeAt_SG_dbl.piece 0 18 (by decide +kernel)
  rw [BitVec.add_zero] at h
  have eq : (CODE_SG_dbl.drop 0).take 18 = dblC1 := by decide +kernel
  rwa [eq] at h

theorem sg_dbl_c1 : LeafJmpAt signImage (SG_PC_dbl + 0x48#64) 0x1d7c#64 :=
  ⟨0xc6dfd06f#32, _, codeAt_SG_dbl.piece 18 1 (by decide +kernel), rfl, by decide⟩

end ShrincsGolfCandidate.S2769.Machine
