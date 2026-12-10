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

/-- Keygen: `KG_tree` has a one-word entry and a two-word exit (`lui t0`, a jump to the top-level program), so its body base is 0x2c below the routine; `ht_leaf` does not
save `ra`, `s8` and `s11`, so its body base is three words below the routine. -/
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf - 12#64, KG_PC_ht_tree - 0x2c#64, KG_PC_ms_search + 24#64,
  KG_PC_ht_leaf, KG_PC_ht_tree, false⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem, ⟨codeAt_KG_mulmod, codeAt_KG_coefs, codeAt_KG_poly_at⟩, codeAt_KG_leaf_pos,
  codeAt_cast (codeAt_KG_ht_leaf.piece 8 22 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xf35ff0ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 30 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 31 18 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x0d8000ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 49 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 50 10 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x0ac000ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 60 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 61 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x094000ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 66 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 67 11 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xeb0ff0ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 78 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 79 14 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xaf9ff0ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 93 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 1 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x4f5000ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 21 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 22 17 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x641000ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 39 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 40 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x088000ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 45 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 46 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x078000ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 62 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_old (codeAt_cast (codeAt_KG_ht_leaf.piece 0 8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) rfl,
  TreeT.leafEpi_old (codeAt_cast (codeAt_KG_ht_leaf.piece 94 8 (by decide +kernel)) (by decide +kernel) (by decide +kernel))
    ⟨0x82cff06f#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 102 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩ rfl⟩


/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := 0x207c#64
abbrev SG_PV_ht_tree : BitVec 64 := 0x21e0#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem, ⟨codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 2 22 (by decide +kernel)
    exact h),
  ⟨0xf4dff0ef#32, _, codeAt_SG_ht_leaf.piece 24 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 25 18 (by decide +kernel)
    exact h),
  ⟨0x6fc010ef#32, _, codeAt_SG_ht_leaf.piece 43 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 44 10 (by decide +kernel)
    exact h),
  ⟨0x6d0010ef#32, _, codeAt_SG_ht_leaf.piece 54 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 55 5 (by decide +kernel)
    exact h),
  ⟨0x6b8010ef#32, _, codeAt_SG_ht_leaf.piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 61 11 (by decide +kernel)
    exact h),
  ⟨0xc69ff0ef#32, _, codeAt_SG_ht_leaf.piece 72 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 73 14 (by decide +kernel)
    exact h),
  ⟨0xac1ff0ef#32, _, codeAt_SG_ht_leaf.piece 87 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 2 20 (by decide +kernel)
    exact h),
  ⟨0xcadff0ef#32, _, codeAt_SG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 23 17 (by decide +kernel)
    exact h),
  ⟨0xdf9ff0ef#32, _, codeAt_SG_ht_tree.piece 40 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 41 5 (by decide +kernel)
    exact h),
  ⟨0x804ff0ef#32, _, codeAt_SG_ht_tree.piece 46 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 47 16 (by decide +kernel)
    exact h),
  ⟨0xfddfe0ef#32, _, codeAt_SG_ht_tree.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign, `ra` only in keygen. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)
theorem treePK_KG : TreeProK keygenImage entKG :=
  TreeT.treeProK_old (codeAt_cast (codeAt_KG_ht_tree.piece 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end ShrincsGolfCandidate.S2769.Machine
