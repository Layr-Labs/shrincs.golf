import ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeMath

open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative
open BigOperators

/-- Each term includes the inverse for the varying factorial argument.
    The fixed inverse is applied once after accumulation. -/
def term (w k s j : Nat) : BitVec 128 :=
  if j * w ≤ s then
    let r := s - j * w
    let n := r + k
    let shift := valuation n - valuation r - valuation k
    let x := BitVec.ofNat 128 (oddFactorial n) * inverse r *
      BitVec.ofNat 128 (Nat.choose k j) * BitVec.ofNat 128 (2 ^ shift)
    if j % 2 = 0 then x else -x
  else 0

def accumulate (w k s : Nat) : Nat → BitVec 128
  | 0 => 0
  | m + 1 => accumulate w k s m + term w k s m

private def binomialTerm (w k s j : Nat) : Int :=
  if j * w ≤ s then
    (-1 : Int) ^ j * (Nat.choose k j : Int) * (Nat.choose (s - j * w + k) k : Int)
  else 0

private theorem paritySign (j : Nat) : (-1 : Int) ^ j = if j % 2 = 0 then 1 else -1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, ih]
    by_cases hj : j % 2 = 0
    · simp [hj, show (j + 1) % 2 ≠ 0 by omega]
    · simp [hj, show (j + 1) % 2 = 0 by omega]

private theorem term_eq (w k s j : Nat) (hn : s + k ≤ 526) :
    term w k s j * inverse k = BitVec.ofInt 128 (binomialTerm w k s j) := by
  unfold term binomialTerm
  by_cases h : j * w ≤ s
  · rw [if_pos h, if_pos h]
    let r := s - j * w
    let n := r + k
    let shift := valuation n - valuation r - valuation k
    let x := BitVec.ofNat 128 (oddFactorial n) * inverse r *
      BitVec.ofNat 128 (Nat.choose k j) * BitVec.ofNat 128 (2 ^ shift)
    have hBin := binomial n k (by dsimp [n]; omega) (by dsimp [n, r]; omega)
    rw [show n - k = r by dsimp [n]; omega] at hBin
    have hx : x * inverse k = BitVec.ofNat 128 (Nat.choose k j * Nat.choose n k) := by
      calc
        _ = BitVec.ofNat 128 (Nat.choose k j) *
          (BitVec.ofNat 128 (oddFactorial n) * inverse r * BitVec.ofNat 128 (2 ^ shift) * inverse k) := by
            dsimp only [x]
            ac_rfl
        _ = _ := by rw [hBin, BitVec.ofNat_mul]
    change (if j % 2 = 0 then x else -x) * inverse k =
      BitVec.ofInt 128 ((-1 : Int) ^ j * (Nat.choose k j : Int) * (Nat.choose n k : Int))
    rw [paritySign]
    by_cases hEven : j % 2 = 0
    · simp only [if_pos hEven, one_mul, hx, ← Int.natCast_mul]
      rfl
    · simp only [if_neg hEven, neg_one_mul, neg_mul, one_mul, hx, ← Int.natCast_mul, BitVec.ofInt_neg]
      rfl
  · simp [h]

private theorem partial_eq (w k s m : Nat) (hn : s + k ≤ 526) :
    accumulate w k s m * inverse k = BitVec.ofInt 128 (∑ j ∈ Finset.range m, binomialTerm w k s j) := by
  induction m with
  | zero => simp [accumulate]
  | succ m ih =>
    rw [accumulate, add_mul, ih, term_eq _ _ _ _ hn, Finset.sum_range_succ, BitVec.ofInt_add]

/-- At the loop exit all omitted inclusion-exclusion terms are zero, so
    the fixed inverse produces the required cumulative count. -/
theorem finish_eq (w bound k s m : Nat) (hw : 0 < w) (hk : 1 ≤ k)
    (hs : s ≤ bound) (hn : s + k ≤ 526)
    (hm : m ≤ k + 1) (hDone : k + 1 = m ∨ s < m * w) :
    accumulate w k s m * inverse k = BitVec.ofNat 128 (cumulative w bound k s) := by
  rw [partial_eq _ _ _ _ hn]
  have hSum : (∑ j ∈ Finset.range m, binomialTerm w k s j) = inclusionExclusion w k s := by
    unfold inclusionExclusion
    change (∑ j ∈ Finset.range m, binomialTerm w k s j) =
      ∑ j ∈ Finset.range (k + 1), binomialTerm w k s j
    apply Finset.sum_subset (Finset.range_mono hm)
    intro j hj hnot
    have hjk := Finset.mem_range.mp hj
    have hjm : m ≤ j := Nat.le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h))
    have hjw : s < j * w := by
      rcases hDone with h | h
      · omega
      · exact h.trans_le (Nat.mul_le_mul_right w hjm)
    simp [binomialTerm, Nat.not_le.mpr hjw]
  rw [hSum, inclusionExclusion_eq w bound k s hw hk hs]
  rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeMath
