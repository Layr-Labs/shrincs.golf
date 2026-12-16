-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # Signer checkpoint addresses and calls in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine.SparseAt

open ShrincsGolfCandidate.S2795.Machine.Img

def addr (lf c k : Nat) := 0xde0000 + 224 * (22 * lf + c) + 32 * k

theorem bounds {lf c k : Nat} (hl : lf < htN 3) (hc : c < htL 3) (hk : k < 7) :
    addr lf c k % 32 = 0 ∧ MS_TAB_END ≤ addr lf c k ∧
    addr lf c k + 32 ≤ 0xfcfb00 ∧ 0xfcfb00 + 528 ≤ RO_R0 := by
  change lf < 412 at hl
  change c < 22 at hc
  unfold addr MS_TAB_END RO_R0
  omega

theorem disjoint {lf c k lf' c' k' : Nat}
    (hc : c < htL 3) (hk : k < 7) (hc' : c' < htL 3) (hk' : k' < 7)
    (hne : (lf, c, k) ≠ (lf', c', k')) :
    addr lf c k + 32 ≤ addr lf' c' k' ∨ addr lf' c' k' + 32 ≤ addr lf c k := by
  change c < 22 at hc
  change c' < 22 at hc'
  simp only [ne_eq, Prod.mk.injEq] at hne
  unfold addr
  omega

theorem resume_offset (lf c t : Nat) (ht : t ≤ 42) :
    addr lf c 0 + (8 * (t / 8)) * 4 = addr lf c (t / 8) ∧ t / 8 < 6 := by
  unfold addr
  omega

set_option maxRecDepth 8000

theorem calls :
    CallAt signImage (SG_PC_ht_leaf + 0x114#64) SG_PC_open_pad ∧
    LeafJmpAt signImage (SG_PC_open_pad + 8#64) SG_PC_run_fold ∧
    CallAt signImage (SG_PC_open_pad + 0x74#64) SG_PC_run_fold ∧
    LeafJmpAt signImage (SG_PC_ht_sign + 0x3a0#64) (SG_PC_ht_sign + 0x3ac#64) ∧
    LeafJmpAt signImage (SG_PC_ht_open3 + 0x20#64) SG_PC_sg_pad ∧
    CallAt signImage (SG_PC_sg_pad + 0xac#64) SG_PC_run_fold :=
  ⟨⟨0x6f9000ef#32, _, codeAt_SG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
   ⟨0x0c10006f#32, _, codeAt_SG_open_pad.piece 2 1 (by decide +kernel), rfl, by decide⟩,
   ⟨0x055000ef#32, _, codeAt_SG_open_pad.piece 29 1 (by decide +kernel), rfl, by decide⟩,
   ⟨0x00c0006f#32, _, codeAt_SG_ht_sign.piece 232 1 (by decide +kernel), rfl, by decide⟩,
   ⟨0xeb5ff06f#32, _, codeAt_SG_ht_open3.piece 8 1 (by decide +kernel), rfl, by decide⟩,
   ⟨0x16d000ef#32, _, codeAt_SG_sg_pad.piece 43 1 (by decide +kernel), rfl, by decide⟩⟩

end ShrincsGolfCandidate.S2769.Machine.SparseAt
