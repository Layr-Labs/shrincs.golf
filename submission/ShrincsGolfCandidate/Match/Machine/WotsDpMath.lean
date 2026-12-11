import ShrincsGolfCandidate.S2795.WotsProof
import ShrincsGolfCandidate.Match.Machine.Rod

/-! # Lane W: arithmetic of the counting tables -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

theorem N_HTX_eq {l : Nat} (hl : l < 4) :
    N_HTX l = ∑ j ∈ Finset.range (htV l + 1), cntW (htW l) (htLeft l) j * cntW (htW l) (htRight l) (htV l - j) := by
  have h : ∀ l < 4, N_HTX l = S2795.Scheme.Counts.totRow (htW l) (htV l) (htLeft l) (htRight l) := by decide +kernel
  rw [h l hl, S2795.Scheme.Counts.totRow_eq (by interval_cases l <;> decide)]

theorem cnt_le (w : Nat) : ∀ k s, cntW w k s ≤ w ^ k
  | 0, s => by simp only [cntW]; split_ifs <;> simp
  | k + 1, s => by
    rw [cntW, pow_succ, Nat.mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ (w ^ k) fun d _ => ?_).trans (by simp)
    split_ifs
    · exact cnt_le w k _
    · exact Nat.zero_le _

theorem cnt_lt63 {w k : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (s : Nat) : cntW w k s < 2 ^ 63 :=
  calc _ ≤ w ^ k := cnt_le w k s
    _ ≤ 54 ^ k := Nat.pow_le_pow_left hw k
    _ ≤ 54 ^ 10 := Nat.pow_le_pow_right (by decide) hk
    _ < _ := by decide

theorem cnt_lt64 {w k : Nat} (hw : w ≤ 54) (hk : k ≤ 11) (s : Nat) : cntW w k s < 2 ^ 64 :=
  calc _ ≤ w ^ k := cnt_le w k s
    _ ≤ 54 ^ k := Nat.pow_le_pow_left hw k
    _ ≤ 54 ^ 11 := Nat.pow_le_pow_right (by decide) hk
    _ < _ := by decide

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

/-- Ranks of the digit `d` after the digits before it. -/
def dc (w k sm d : Nat) : Nat := if d ≤ sm then cntW w k (sm - d) else 0

theorem dc_le {w k sm fuel d r : Nat} (h : r < ∑ j ∈ Finset.range fuel, dc w k sm (d + j)) : d ≤ sm := by
  by_contra hd
  have h0 : ∑ j ∈ Finset.range fuel, dc w k sm (d + j) = 0 := Finset.sum_eq_zero fun j _ => if_neg (by omega)
  omega

theorem sum_shift {c : Nat → Nat} {fuel d r : Nat} (h : r < ∑ j ∈ Finset.range (fuel + 1), c (d + j)) (hr : ¬ r < c d) :
    r - c d < ∑ j ∈ Finset.range fuel, c (d + 1 + j) := by
  rw [Finset.sum_range_succ', Nat.add_zero, Finset.sum_congr rfl fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega]] at h
  omega

/-- Entry `x` of row `k`. -/
def ent (tbl k x : Nat) : Nat := tbl + 8192 * k + 512 + 8 * x

theorem layer_facts {l : Nat} (hl : l < 4) : (htW l = 54 ∧ htV l = 444 ∧ htRight l = 10 ∧ htL l = 21 ∧ dpA l = 0x28000) ∨
    (htW l = 43 ∧ (htV l = 400 ∨ htV l = 399) ∧ htRight l = 11 ∧ htL l = 22 ∧ dpA l = 0x10000) := by
  interval_cases l <;> decide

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
