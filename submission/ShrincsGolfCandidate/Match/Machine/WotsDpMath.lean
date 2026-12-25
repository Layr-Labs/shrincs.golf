-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Prove row selection and the single transition to the common prefix. Derive tight support and digit-complement symmetry from the cut recurrence.
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.S2795.WotsProof
import ShrincsGolfCandidate.Match.Machine.Rod
set_option debug.skipKernelTC true

/-! # Lane W: arithmetic of the counting tables -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

theorem cnt_le (w : Nat) : ∀ k s, cntW w k s ≤ w ^ k
  | 0, s => by simp only [cntW]; split_ifs <;> simp
  | k + 1, s => by
    rw [cntW, pow_succ, Nat.mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ (w ^ k) fun d _ => ?_).trans (by simp)
    split_ifs
    · exact cnt_le w k _
    · exact Nat.zero_le _

/-- The right half: 10 digits below 54 or 11 digits below 43. -/
theorem cnt_right_lt {l : Nat} (hl : l < 4) (s : Nat) : cntW (htW l) (htRight l) s < 2 ^ 63 := by
  refine (cnt_le _ _ s).trans_lt ?_
  interval_cases l <;> decide


theorem cnt_zero (w : Nat) : ∀ k s, k * (w - 1) < s → cntW w k s = 0
  | 0, s, h => by rw [cntW, if_neg (by omega)]
  | k + 1, s, h => by
    rw [cntW]
    refine Finset.sum_eq_zero fun d hd => ?_
    have := Finset.mem_range.1 hd
    rw [Nat.succ_mul] at h
    rw [if_pos (by omega), cnt_zero w k _ (by omega)]

/-- One step of the sliding window. -/
theorem cnt_step (w k s : Nat) : cntW w (k + 1) (s + 1) + (if w ≤ s + 1 then cntW w k (s + 1 - w) else 0) = cntW w (k + 1) s + cntW w k (s + 1) := by
  have h := Finset.sum_range_succ (fun d => if d ≤ s + 1 then cntW w k (s + 1 - d) else 0) w
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right, Nat.zero_le, if_true, Nat.sub_zero] at h
  rw [cntW, cntW]
  exact h.symm

theorem cnt_first {w : Nat} (hw : 0 < w) (k : Nat) : cntW w (k + 1) 0 = cntW w k 0 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [cntW, Finset.sum_range_succ', Finset.sum_eq_zero fun d _ => if_neg (by omega)]
  simp

/-- Row k counts the last k digits. The final plain digits have full width. -/
def count (w plain k : Nat) := cntCut w (k - plain) k
def digits (w plain k : Nat) := unrankCut w (k - plain) k
def widthAt (w plain k : Nat) := if k < plain then w else w - 1
def dc (w plain k sm d : Nat) := if d ≤ sm then count w plain k (sm - d) else 0
def choice (w plain k sm r : Nat) := find (dc w plain k sm) (widthAt w plain k) 0 r

theorem count_succ (w plain k sm : Nat) :
    count w plain (k+1) sm = ∑ d ∈ Finset.range (widthAt w plain k), dc w plain k sm d := by
  unfold count widthAt dc
  unfold count
  split_ifs with h
  · rw [show k+1-plain = 0 by omega, show k-plain = 0 by omega]
    simp only [cntCut, cntW]
  · rw [show k+1-plain = k-plain+1 by omega, cntCut]

theorem digits_succ (w plain k sm r : Nat) :
    digits w plain (k+1) sm r =
      (choice w plain k sm r).1 :: digits w plain k (sm - (choice w plain k sm r).1) (choice w plain k sm r).2 := by
  unfold digits choice widthAt dc count
  split_ifs with h
  · rw [show k+1-plain = 0 by omega, show k-plain = 0 by omega]
    simp only [unrankCut, unrankHalf, digFind_eq, cntCut]
  · rw [show k+1-plain = k-plain+1 by omega]
    simp only [unrankCut, Bud.findCut_eq]

theorem count_le (w plain : Nat) : ∀ k s, count w plain k s ≤ w ^ k
  | 0, s => by rw [count, Nat.zero_sub, cntCut]; exact cnt_le w 0 s
  | k+1, s => by
    rw [count_succ, pow_succ, Nat.mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ (w ^ k) fun d _ => ?_).trans ?_
    · unfold dc
      split_ifs
      · exact count_le w plain k _
      · omega
    · simp only [Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by unfold widthAt; split <;> omega)

theorem count_lt64 {w k : Nat} (hw : w ≤ 54) (hk : k ≤ 11) (plain s : Nat) :
    count w plain k s < 2 ^ 64 :=
  calc _ ≤ w ^ k := count_le w plain k s
    _ ≤ 54 ^ k := Nat.pow_le_pow_left hw k
    _ ≤ 54 ^ 11 := Nat.pow_le_pow_right (by decide) hk
    _ < _ := by decide

theorem dc_le {w plain k sm fuel d r : Nat} (h : r < ∑ j ∈ Finset.range fuel, dc w plain k sm (d + j)) : d ≤ sm := by
  by_contra hd
  have h0 : ∑ j ∈ Finset.range fuel, dc w plain k sm (d + j) = 0 := Finset.sum_eq_zero fun j _ => if_neg (by omega)
  omega

theorem sum_shift {c : Nat → Nat} {fuel d r : Nat} (h : r < ∑ j ∈ Finset.range (fuel + 1), c (d + j)) (hr : ¬ r < c d) :
    r - c d < ∑ j ∈ Finset.range fuel, c (d + 1 + j) := by
  rw [Finset.sum_range_succ', Nat.add_zero, Finset.sum_congr rfl fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega]] at h
  omega


open Survive (dpDegree dpStart dpSpan)

/-- The maximum sum increases by one less than the new digit width. -/
theorem degree_succ {w : Nat} (hw : 1 < w) (plain k : Nat) :
    dpDegree w plain (k+1) = dpDegree w plain k + (widthAt w plain k - 1) := by
  have bound := Nat.mul_le_mul_left k (show 1 ≤ w-1 by omega)
  rw [Nat.mul_one] at bound
  unfold dpDegree widthAt
  rw [Nat.succ_mul]
  split <;> omega

theorem count_outside {w : Nat} (hw : 1 < w) (plain : Nat) :
    ∀ k sm, dpDegree w plain k < sm → count w plain k sm = 0
  | 0, sm, hs => by
    simp only [count, Nat.zero_sub, cntCut, cntW]
    split_ifs <;> omega
  | k+1, sm, hs => by
    rw [degree_succ hw] at hs
    rw [count_succ]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd' := Finset.mem_range.mp hd
    rw [dc, if_pos (by omega), count_outside hw plain k _ (by omega)]

/-- Complement the next digit in its own width. The remaining sum is
complemented about the degree of the preceding row, even at a cut. -/
theorem count_reflect {w : Nat} (hw : 1 < w) (plain : Nat) :
    ∀ k sm, sm ≤ dpDegree w plain k →
      count w plain k sm = count w plain k (dpDegree w plain k - sm)
  | 0, sm, hs => by
    simp only [dpDegree, Nat.zero_mul, Nat.zero_sub] at hs
    obtain rfl : sm = 0 := by omega
    simp [dpDegree]
  | k+1, sm, hs => by
    rw [degree_succ hw] at hs ⊢
    rw [count_succ, count_succ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_range.mp hd
    unfold dc
    split_ifs with h1 h2
    · rw [count_reflect hw plain k _ (by omega)]
      congr 1
      omega
    · exact count_outside hw plain k _ (by omega)
    · exact (count_outside hw plain k _ (by omega)).symm
    · rfl

theorem start_bound {w k : Nat} (hw : w ≤ 54) (plain : Nat) (hk : k ≤ 11) :
    dpStart w plain k ≤ 1644 := by
  have aux (j : Nat) (hj : j ≤ 10) : dpSpan w plain j ≤ dpSpan 54 10 j := by
    have h := Nat.mul_le_mul_left j (show w-1 ≤ 53 by omega)
    by_cases e : j = 10
    · subst j
      exact (show dpSpan w plain 10 ≤ 444 from min_le_left ..)
    simp only [dpSpan, if_neg (show j ≠ 11 by omega), e, and_false, if_false]
    apply min_le_min le_rfl
    unfold dpDegree
    rw [show 54 - 1 = 53 by decide]
    omega
  have h : dpStart w plain k ≤ dpStart 54 10 k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [dpStart, dpStart]
      exact Nat.add_le_add (ih (by omega)) (aux k (by omega))
  exact h.trans (by interval_cases k <;> decide)

/-- Select the physical base of the row, retaining the row index. -/
def page (tbl k : Nat) := Survive.dpPage tbl (764 * k)

/-- The saved offset is consumed exactly once, on transition from
row 10 to the shared rows. Other tables always have zero offset. -/
def slide (tbl k : Nat) := if k = 10 then Survive.dpSlide tbl else 0

theorem page_bounds (tbl k : Nat) :
    page tbl k ≤ tbl ∧ (tbl % 8 = 0 → page tbl k % 8 = 0) ∧
      (0x10000 ≤ tbl → 0x10000 ≤ page tbl k) := by
  unfold page Survive.dpPage
  split
  · rename_i h
    rw [h.2]
    decide
  · exact ⟨le_rfl, id, id⟩

theorem page_high {k : Nat} (tbl : Nat) (h : 10 ≤ k) : page tbl k = tbl := by
  rw [page, Survive.dpPage, if_neg (fun t => by have := t.1; omega)]

theorem page_plain {tbl : Nat} (h : tbl ≠ Survive.RO_DP_43_CUT2) (k : Nat) : page tbl k = tbl := by
  rw [page, Survive.dpPage, if_neg (fun t => h t.2)]

theorem page_step (tbl k : Nat) : page tbl k = page tbl (k-1) + slide tbl k := by
  by_cases h : tbl = Survive.RO_DP_43_CUT2
  · subst tbl
    unfold page slide Survive.dpPage Survive.dpSlide Survive.RO_DP_43_CUT2 Survive.RO_DP_43
    split_ifs <;> omega
  · rw [page_plain h, page_plain h]
    simp [slide, Survive.dpSlide, h]

/-- Address relative to the selected physical base. -/
def ent (w plain tbl k x : Nat) : Nat := tbl + 8 * Survive.dpStart w plain k + 8 * x

def Table (s : MachineState) (tbl w plain n V : Nat) : Prop :=
  ∀ k ≤ n, ∀ x ≤ V, k = n ∨ 2*x ≤ Survive.dpDegree w plain k →
    s.getMem (BitVec.ofNat 64 (ent w plain (page tbl k) k x)) = BitVec.ofNat 64 (count w plain k x)

def Fits (tbl _n : Nat) : Prop :=
  tbl % 8 = 0 ∧ Survive.RO_FOLD_ODD ≤ tbl ∧ tbl + 16704 ≤ MEMORY_BYTES

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add ..).symm

theorem sub_imm (x k k' : Word) (h : k' = -k) : x + k' = x - k := by rw [h, BitVec.sub_eq_add_neg]

/-- The address after a conditional branch that ends a relocated block. -/
theorem br_pc {b off x y dx dy : Word} {C C' : Bool} (hC : C = C') (hx : off + (x - 0x1000#64) = dx) (hy : off + (y - 0x1000#64) = dy) :
    (if C = true then x else y) + (b + off - 0x1000#64) = if C' = true then b + dx else b + dy := by
  subst hC
  cases C
  · exact bv_reloc_off b _ _ _ hy
  · exact bv_reloc_off b _ _ _ hx

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 a) 8 = true := by
  have : a < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  exact accessValid_of_nat _ 8 (by rwa [bv_ofNat_toNat_of_lt this]) (by rwa [bv_ofNat_toNat_of_lt this])

theorem ofNat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

end ShrincsGolfCandidate.S2769.Machine.WDp
