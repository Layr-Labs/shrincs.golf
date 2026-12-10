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

/-- Keygen: `KG_tree` uses `treeK0`/`treeK4`, `ht_leaf` has inline frames, and `KG_coefs`/`KG_poly_at` use inline frames. -/
def entKG : TreeEnt := ⟨KG_PC_run_chain, KG_PC_run_fold, KG_PC_fold_buf, KG_PC_hout_nodem, KG_PC_mulmod, 0x1f4#64, KG_PC_leaf_pos, KG_PC_ht_leaf, KG_PC_ht_tree - 0x28#64, KG_PC_ms_search + 20#64,
  KG_PC_ht_leaf, KG_PC_ht_tree, false⟩
theorem treeAt_KG : TreeAt keygenImage entKG := ⟨codeAt_KG_run_chain, ⟨runFoldLow_KG, runFoldHigh_KG, foldBuf_KG⟩, codeAt_KG_hout_nodem,
  ⟨codeAt_KG_mulmod,
    ⟨false, KG_PC_coefs + 0x20#64,
      ⟨codeAt_cast (codeAt_KG_coefs.piece 8 45 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
       ⟨0xe65ff0ef#32, _, codeAt_cast (codeAt_KG_coefs.piece 53 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
       codeAt_cast (codeAt_KG_coefs.piece 54 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
       ⟨0xe59ff0ef#32, _, codeAt_cast (codeAt_KG_coefs.piece 56 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
       codeAt_cast (codeAt_KG_coefs.piece 57 9 (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩,
      TreeT.coefsPro_KG, TreeT.coefsEpi_KG⟩,
    ⟨KG_PC_poly_at + 0x10#64,
      ⟨codeAt_cast (codeAt_KG_poly_at.piece 4 9 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
       ⟨0xdd9ff0ef#32, _, codeAt_cast (codeAt_KG_poly_at.piece 13 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
       codeAt_cast (codeAt_KG_poly_at.piece 14 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩,
      TreeT.polyPro_KG, TreeT.polyEpi_KG⟩⟩,
  codeAt_KG_leaf_pos,
  codeAt_cast (codeAt_KG_ht_leaf.piece 11 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xf31ff0ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 31 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 32 17 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x1dc000ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 49 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 50 10 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x1b0000ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 60 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 61 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x198000ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 66 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 67 10 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xee8ff0ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 77 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_leaf.piece 78 13 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xb25ff0ef#32, _, codeAt_cast (codeAt_KG_ht_leaf.piece 91 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 2 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xc89ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 22 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 23 15 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xdc9ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 38 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 39 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x874ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 44 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_KG_ht_tree.piece 45 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x860ff0ef#32, _, codeAt_cast (codeAt_KG_ht_tree.piece 61 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_old (by have h := codeAt_KG_ht_leaf.piece 0 11 (by decide +kernel); exact h) rfl rfl,
  TreeT.leafEpi_old (by have h := codeAt_KG_ht_leaf.piece 92 12 (by decide +kernel); exact h)⟩

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := 0x1ff0#64
abbrev SG_PV_ht_tree : BitVec 64 := 0x2140#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_mulmod, 0x1c0#64, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem,
  ⟨codeAt_SG_mulmod,
    ⟨true, SG_PC_coefs + 8#64,
      ⟨codeAt_cast (codeAt_SG_coefs.piece 2 45 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
       ⟨0xe7dff0ef#32, _, codeAt_cast (codeAt_SG_coefs.piece 47 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
       codeAt_cast (codeAt_SG_coefs.piece 48 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
       ⟨0xe71ff0ef#32, _, codeAt_cast (codeAt_SG_coefs.piece 50 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
       codeAt_cast (codeAt_SG_coefs.piece 51 9 (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩,
      by dsimp only [entSG]; rw [show SG_PC_mulmod + FIELD_coefs = SG_PC_coefs from by decide]; exact TreeT.coefsPro_SG,
      TreeT.coefsEpi_SG⟩,
    ⟨SG_PC_poly_at + 8#64,
      ⟨codeAt_cast (codeAt_SG_poly_at.piece 2 9 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
       ⟨0xe15ff0ef#32, _, codeAt_cast (codeAt_SG_poly_at.piece 11 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
       codeAt_cast (codeAt_SG_poly_at.piece 12 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩,
      by dsimp only [entSG]; rw [show SG_PC_mulmod + 0x1c0#64 = SG_PC_poly_at from by decide]; exact TreeT.polyPro_SG,
      TreeT.polyEpi_SG⟩⟩,
  codeAt_SG_leaf_pos,
  codeAt_cast (codeAt_SG_ht_leaf.piece 2 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xf4dff0ef#32, _, codeAt_cast (codeAt_SG_ht_leaf.piece 22 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_leaf.piece 23 17 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x4b0010ef#32, _, codeAt_cast (codeAt_SG_ht_leaf.piece 40 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_leaf.piece 41 10 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x484010ef#32, _, codeAt_cast (codeAt_SG_ht_leaf.piece 51 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_leaf.piece 52 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x46c010ef#32, _, codeAt_cast (codeAt_SG_ht_leaf.piece 57 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_leaf.piece 58 10 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x994ff0ef#32, _, codeAt_cast (codeAt_SG_ht_leaf.piece 68 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_leaf.piece 69 13 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xb29ff0ef#32, _, codeAt_cast (codeAt_SG_ht_leaf.piece 82 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_tree.piece 2 20 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xd01ff0ef#32, _, codeAt_cast (codeAt_SG_ht_tree.piece 22 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_tree.piece 23 15 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xe15ff0ef#32, _, codeAt_cast (codeAt_SG_ht_tree.piece 38 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_tree.piece 39 5 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0xde1ff0ef#32, _, codeAt_cast (codeAt_SG_ht_tree.piece 44 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  codeAt_cast (codeAt_SG_ht_tree.piece 45 16 (by decide +kernel)) (by decide +kernel) (by decide +kernel),
  ⟨0x88cff0ef#32, _, codeAt_cast (codeAt_SG_ht_tree.piece 61 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel), rfl, by decide +kernel⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign, `ra` only in keygen. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)
theorem treePK_KG : TreeProK keygenImage entKG :=
  TreeT.treeProK_old (codeAt_cast (codeAt_KG_ht_tree.piece 0 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem treeXK_KG : TreeEpiK keygenImage entKG :=
  TreeT.treeEpiK_old (codeAt_cast (codeAt_KG_ht_tree.piece 62 2 (by decide +kernel)) (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.S2769.Machine
