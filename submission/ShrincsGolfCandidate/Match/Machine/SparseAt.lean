import ShrincsGolfCandidate.Match.Machine.SgVmSpec

/-! # Signer checkpoint addresses in the hybrid sign image -/

namespace ShrincsGolfCandidate.S2769.Machine.SparseAt

open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Machine.SgVm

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

end ShrincsGolfCandidate.S2769.Machine.SparseAt
