import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.TreeFrameSG

/-! # The tree routines in the keygen image and in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

/-- A piece of code under another spelling of its address and of its words. -/
theorem codeAt_cast {image : Image} {a b : Word} {c c' : List (BitVec 32)} (h : CodeAt image a c) (ha : a = b) (hc : c = c') : CodeAt image b c' := by
  subst ha; subst hc; exact h

/-- Keygen: `ht_leaf` uses the shared save/restore blocks (body base 0x24 below entry, `lx := true`);
`ht_tree` has a two-word entry and exit (body base 0x28 below entry). -/
abbrev KG_PV_ht_leaf : BitVec 64 := 0x1e04#64
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, KG_PC_leaf_pos, KG_PV_ht_leaf, KG_PC_ht_tree - 0x28#64, KG_PC_ms_search,
  KG_PC_ht_leaf, KG_PC_ht_tree, true⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem,
  ⟨codeAt_KG_mulmod,
   codeAt_cast (codeAt_KG_coefs.piece 2 61 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   TreeT.coefsPro_at codeAt_KG_save (codeAt_cast (CodeAt.sub codeAt_KG_coefs 0 2 (by decide +kernel)) (by decide +kernel) rfl) 0x4f4#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
   TreeT.coefsEpi_at codeAt_KG_restore (codeAt_cast (CodeAt.sub codeAt_KG_coefs 63 2 (by decide +kernel)) (by decide +kernel) rfl) 0x430#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
   codeAt_cast (codeAt_KG_poly_at.piece 2 12 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   TreeT.polyPro_at codeAt_KG_save (codeAt_cast (CodeAt.sub codeAt_KG_poly_at 0 2 (by decide +kernel)) (by decide +kernel) rfl) 0x408#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
   TreeT.polyEpi_at codeAt_KG_restore (codeAt_cast (CodeAt.sub codeAt_KG_poly_at 14 2 (by decide +kernel)) (by decide +kernel) rfl) 0x408#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)⟩,
  codeAt_KG_leaf_pos,
  (by
    have h := codeAt_KG_ht_leaf.piece 2 22 (by decide +kernel)
    exact h),
  ⟨0xf61ff0ef#32, _, codeAt_KG_ht_leaf.piece 24 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 25 18 (by decide +kernel)
    exact h),
  ⟨0x1c4000ef#32, _, codeAt_KG_ht_leaf.piece 43 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 44 10 (by decide +kernel)
    exact h),
  ⟨0x198000ef#32, _, codeAt_KG_ht_leaf.piece 54 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 55 5 (by decide +kernel)
    exact h),
  ⟨0x180000ef#32, _, codeAt_KG_ht_leaf.piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 61 11 (by decide +kernel)
    exact h),
  ⟨0xf48ff0ef#32, _, codeAt_KG_ht_leaf.piece 72 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_leaf.piece 73 14 (by decide +kernel)
    exact h),
  ⟨0xb61ff0ef#32, _, codeAt_KG_ht_leaf.piece 87 1 (by decide +kernel), rfl, by decide⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 2 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xcfdff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 22 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 23 17 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xdf9ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 40 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 41 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x8c0ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 46 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 47 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x898ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 63 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_KG rfl (by decide) rfl,
  TreeT.leafEpi_KG (by decide) rfl⟩

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := 0x20a4#64
abbrev SG_PV_ht_tree : BitVec 64 := 0x2208#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem,
  ⟨codeAt_SG_mulmod,
   codeAt_cast (codeAt_SG_coefs.piece 2 61 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   TreeT.coefsPro_at codeAt_SG_save (codeAt_cast (CodeAt.sub codeAt_SG_coefs 0 2 (by decide +kernel)) (by decide +kernel) rfl) 0x1cbc#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
   TreeT.coefsEpi_at codeAt_SG_restore (codeAt_cast (CodeAt.sub codeAt_SG_coefs 63 2 (by decide +kernel)) (by decide +kernel) rfl) 0xf48#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
   codeAt_cast (codeAt_SG_poly_at.piece 2 12 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   TreeT.polyPro_at codeAt_SG_save (codeAt_cast (CodeAt.sub codeAt_SG_poly_at 0 2 (by decide +kernel)) (by decide +kernel) rfl) 0x1bd0#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide),
   TreeT.polyEpi_at codeAt_SG_restore (codeAt_cast (CodeAt.sub codeAt_SG_poly_at 14 2 (by decide +kernel)) (by decide +kernel) rfl) 0xf20#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)⟩,
  codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 2 22 (by decide +kernel)
    exact h),
  ⟨0xf45ff0ef#32, _, codeAt_SG_ht_leaf.piece 24 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 25 18 (by decide +kernel)
    exact h),
  ⟨0x568010ef#32, _, codeAt_SG_ht_leaf.piece 43 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 44 10 (by decide +kernel)
    exact h),
  ⟨0x53c010ef#32, _, codeAt_SG_ht_leaf.piece 54 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 55 5 (by decide +kernel)
    exact h),
  ⟨0x524010ef#32, _, codeAt_SG_ht_leaf.piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 61 11 (by decide +kernel)
    exact h),
  ⟨0x974ff0ef#32, _, codeAt_SG_ht_leaf.piece 72 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 73 14 (by decide +kernel)
    exact h),
  ⟨0xb15ff0ef#32, _, codeAt_SG_ht_leaf.piece 87 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 2 20 (by decide +kernel)
    exact h),
  ⟨0xce1ff0ef#32, _, codeAt_SG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 23 17 (by decide +kernel)
    exact h),
  ⟨0xdf9ff0ef#32, _, codeAt_SG_ht_tree.piece 40 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 41 5 (by decide +kernel)
    exact h),
  ⟨0xdc5ff0ef#32, _, codeAt_SG_ht_tree.piece 46 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 47 16 (by decide +kernel)
    exact h),
  ⟨0x860ff0ef#32, _, codeAt_SG_ht_tree.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign, `ra` only in keygen. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)
theorem treePK_KG : TreeProK keygenImage entKG :=
  TreeT.treeProK_old (codeAt_cast (codeAt_KG_ht_tree.piece 0 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem treeXK_KG : TreeEpiK keygenImage entKG :=
  TreeT.treeEpiK_old (codeAt_cast (codeAt_KG_ht_tree.piece 64 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.S2769.Machine
