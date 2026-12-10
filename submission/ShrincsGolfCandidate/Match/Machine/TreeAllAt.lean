import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # The field routines (keygen and sign) and tree routines (sign) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

theorem fieldAt_KG : FieldAt keygenImage KG_PC_mulmod KG_PC_save KG_PC_restore :=
  ⟨codeAt_KG_mulmod, codeAt_KG_save, codeAt_KG_restore,
   codeAt_KG_coefs.piece 0 1 (by decide +kernel),
   ⟨0xdbdff2ef#32, _, codeAt_KG_coefs.piece 1 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_KG_coefs.piece 2 61 (by decide +kernel),
   codeAt_KG_coefs.piece 63 1 (by decide +kernel),
   ⟨0xcf9ff06f#32, _, codeAt_KG_coefs.piece 64 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_KG_poly_at.piece 0 1 (by decide +kernel),
   ⟨0xcd1ff2ef#32, _, codeAt_KG_poly_at.piece 1 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_KG_poly_at.piece 2 12 (by decide +kernel),
   codeAt_KG_poly_at.piece 14 1 (by decide +kernel),
   ⟨0xcd1ff06f#32, _, codeAt_KG_poly_at.piece 15 1 (by decide +kernel), rfl, by decide⟩⟩

theorem fieldAt_SG : FieldAt signImage SG_PC_mulmod SG_PC_save SG_PC_restore :=
  ⟨codeAt_SG_mulmod, codeAt_SG_save, codeAt_SG_restore,
   codeAt_SG_coefs.piece 0 1 (by decide +kernel),
   ⟨0xd99ff2ef#32, _, codeAt_SG_coefs.piece 1 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_coefs.piece 2 61 (by decide +kernel),
   codeAt_SG_coefs.piece 63 1 (by decide +kernel),
   ⟨0xcd5ff06f#32, _, codeAt_SG_coefs.piece 64 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_poly_at.piece 0 1 (by decide +kernel),
   ⟨0xcadff2ef#32, _, codeAt_SG_poly_at.piece 1 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_poly_at.piece 2 12 (by decide +kernel),
   codeAt_SG_poly_at.piece 14 1 (by decide +kernel),
   ⟨0xcadff06f#32, _, codeAt_SG_poly_at.piece 15 1 (by decide +kernel), rfl, by decide⟩⟩

def entSG : TreeEnt :=
  ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_save, SG_PC_restore,
   SG_PC_mulmod, SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree, SG_PC_ms_search⟩

theorem treeAt_SG : TreeAt signImage entSG :=
  ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem,
   codeAt_SG_save, codeAt_SG_restore, fieldAt_SG, codeAt_SG_leaf_pos,
   codeAt_SG_ht_leaf.piece 0 1 (by decide +kernel),
   ⟨0xc29ff2ef#32, _, codeAt_SG_ht_leaf.piece 1 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 2 20 (by decide +kernel),
   ⟨0xf4dff0ef#32, _, codeAt_SG_ht_leaf.piece 22 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 23 17 (by decide +kernel),
   ⟨0x1d9010ef#32, _, codeAt_SG_ht_leaf.piece 40 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 41 10 (by decide +kernel),
   ⟨0x1ad010ef#32, _, codeAt_SG_ht_leaf.piece 51 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 52 5 (by decide +kernel),
   ⟨0x195010ef#32, _, codeAt_SG_ht_leaf.piece 57 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 58 10 (by decide +kernel),
   ⟨0x4e0010ef#32, _, codeAt_SG_ht_leaf.piece 68 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 69 13 (by decide +kernel),
   ⟨0xa69ff0ef#32, _, codeAt_SG_ht_leaf.piece 82 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_leaf.piece 83 1 (by decide +kernel),
   ⟨0xb15ff06f#32, _, codeAt_SG_ht_leaf.piece 84 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_tree.piece 0 1 (by decide +kernel),
   ⟨0xaddff2ef#32, _, codeAt_SG_ht_tree.piece 1 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_tree.piece 2 19 (by decide +kernel),
   ⟨0xcf9ff0ef#32, _, codeAt_SG_ht_tree.piece 21 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_tree.piece 22 16 (by decide +kernel),
   ⟨0xe15ff0ef#32, _, codeAt_SG_ht_tree.piece 38 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_tree.piece 39 5 (by decide +kernel),
   ⟨0xde1ff0ef#32, _, codeAt_SG_ht_tree.piece 44 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_tree.piece 45 16 (by decide +kernel),
   ⟨0xfc1fe0ef#32, _, codeAt_SG_ht_tree.piece 61 1 (by decide +kernel), rfl, by decide⟩,
   codeAt_SG_ht_tree.piece 62 1 (by decide +kernel),
   ⟨0xa1dff06f#32, _, codeAt_SG_ht_tree.piece 63 1 (by decide +kernel), rfl, by decide⟩⟩

end ShrincsGolfCandidate.S2769.Machine
