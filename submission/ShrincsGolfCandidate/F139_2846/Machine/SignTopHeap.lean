import ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame
import ShrincsGolfCandidate.F139_2846.Machine.SignTreeCache

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopHeap

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame

/-- At distance `d` from heap index `i`, the subtree owns one contiguous row. -/
def RowContains (i d a : Nat) : Prop :=
  0x4000 + 16 * (i * 2 ^ d) ≤ a ∧ a < 0x4000 + 16 * ((i + 1) * 2 ^ d)

def Contains (k i a : Nat) : Prop := ∃ d ≤ k, RowContains i d a

def CacheAt (s : MachineState) (k i : Nat) (tree : SignTreeCache.Tree) : Prop :=
  ∀ d ≤ k, ∀ j < 2 ^ (k - d), SignTargets.NodeAt s (i * 2 ^ (k - d) + j) (tree.node d j)

theorem own (k i a : Nat) (hl : (cacheRange i).1 ≤ a) (hh : a < (cacheRange i).2) :
    Contains k i a := by
  change 0x4000 + 16 * i ≤ a at hl
  change a < 0x4010 + 16 * i at hh
  exact ⟨0, Nat.zero_le _, by simp [RowContains]; omega⟩

private theorem nextRow (i d : Nat) :
    (2 * i) * 2 ^ d = i * 2 ^ (d + 1) ∧
      (2 * i + 1) * 2 ^ d = i * 2 ^ (d + 1) + 2 ^ d ∧
      (2 * i + 1 + 1) * 2 ^ d = (i + 1) * 2 ^ (d + 1) := by
  simp only [pow_succ]
  constructor
  · ring
  · constructor <;> ring

private theorem row_child {i d a : Nat} (right : Bool)
    (h : RowContains (2 * i + right.toNat) d a) : RowContains i (d + 1) a := by
  have ⟨h0, h1, h2⟩ := nextRow i d
  unfold RowContains at *
  obtain ⟨hl, hh⟩ := h
  cases right <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hl hh
  · rw [h0] at hl
    rw [h1] at hh
    have hle : i * 2 ^ (d + 1) + 2 ^ d ≤ (i + 1) * 2 ^ (d + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (by rw [pow_succ]; omega) _
    exact ⟨hl, hh.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hle) _)⟩
  · rw [h1] at hl
    rw [h2] at hh
    exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) _).trans hl, hh⟩

theorem child (k i a : Nat) (right : Bool) :
    Contains k (2 * i + right.toNat) a → Contains (k + 1) i a := by
  rintro ⟨d, hd, h⟩
  exact ⟨d + 1, by omega, row_child right h⟩

private theorem row_disjoint {i d e a : Nat} (hi : 0 < i) (hde : d < e)
    (hrow : RowContains i d a) : ¬RowContains i e a := by
  intro hnext
  have hip : i + 1 ≤ i * 2 := by omega
  have hp := Nat.mul_le_mul_right (2 ^ d) hip
  have hpow : 2 ^ (d + 1) ≤ (2 : Nat) ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  have he := Nat.mul_le_mul_left i hpow
  rw [Nat.mul_assoc, Nat.mul_comm 2, ← pow_succ] at hp
  obtain ⟨_, hh⟩ := hrow
  obtain ⟨hl, _⟩ := hnext
  omega

theorem outside_children {k i a : Nat} (hi : 0 < i) (hrow : RowContains i 0 a)
    (right : Bool) : ¬Contains k (2 * i + right.toNat) a := by
  rintro ⟨d, _, h⟩
  exact row_disjoint hi (by omega) hrow (row_child right h)

theorem left_outside_right {k i d a : Nat} (hi : 0 < i) (h : RowContains (2 * i) d a) :
    ¬Contains k (2 * i + 1) a := by
  rintro ⟨e, _, he⟩
  have hl := row_child (i := i) false h
  have hr := row_child (i := i) true he
  rcases Nat.lt_trichotomy d e with hlt | rfl | hgt
  · exact row_disjoint hi (by omega) hl hr
  · exact Nat.not_lt_of_ge he.1 h.2
  · exact row_disjoint hi (by omega) hr hl

theorem row_in_cache {i d a : Nat} (h : RowContains i d a)
    (hb : (i + 1) * 2 ^ d ≤ 512) : 0x4000 ≤ a ∧ a < 0x6000 := by
  obtain ⟨hl, hh⟩ := h
  omega

theorem cache_contains {i d j : Nat} (h : j < 2 ^ d) (n : Nat) (hn : n < 16) :
    RowContains i d (0x4000 + 16 * (i * 2 ^ d + j) + n) := by
  unfold RowContains
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem bound_row {k i d : Nat} (hd : d ≤ k) (hb : (i + 1) * 2 ^ k ≤ 512) :
    (i + 1) * 2 ^ d ≤ 512 :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)).trans hb

theorem cacheAddress_toNat {i : Nat} (hi : i < 512) (n : Nat) (hn : n < 16) :
    (BitVec.ofNat 64 (0x4000 + 16 * i + n)).toNat = 0x4000 + 16 * i + n :=
  bv_ofNat_toNat_of_lt (by omega)

theorem node_at_of_frame {s t : MachineState} {i : Nat} {node : NodeM}
    (h : SignTargets.NodeAt s i node)
    (hm : ∀ n : Nat, n = 0 ∨ n = 8 →
      t.getMem (BitVec.ofNat 64 (0x4000 + 16 * i + n)) =
        s.getMem (BitVec.ofNat 64 (0x4000 + 16 * i + n))) :
    SignTargets.NodeAt t i node := by
  have h0 := hm 0 (Or.inl rfl)
  have h8 := hm 8 (Or.inr rfl)
  refine ⟨h0.trans h.1, ?_⟩
  have haddr : 0x4008 + 16 * i = 0x4000 + 16 * i + 8 := by omega
  rw [haddr, h8, ← haddr]
  exact h.2

theorem outside_parent {i d a : Nat} (hi : 0 < i) (right : Bool)
    (hrow : RowContains (2 * i + right.toNat) d a) : ¬RowContains i 0 a := by
  intro h
  exact row_disjoint hi (by omega) h (row_child right hrow)

abbrev join (k : Nat) (left right : SignTreeCache.Tree) (root : NodeM) : SignTreeCache.Tree :=
  ⟨root, fun d j =>
    if d = k + 1 then root
    else if j < 2 ^ (k - d) then left.node d j else right.node d (j - 2 ^ (k - d))⟩

theorem cache_join (s : MachineState) (k i : Nat) (left right : SignTreeCache.Tree) (root : NodeM)
    (hl : CacheAt s k (2 * i) left) (hr : CacheAt s k (2 * i + 1) right)
    (hroot : SignTargets.NodeAt s i root) : CacheAt s (k + 1) i (join k left right root) := by
  intro d hd j hj
  by_cases h : d = k + 1
  · subst d
    have hj₀ : j = 0 := by simpa using hj
    subst j
    simpa using hroot
  · have hd' : d ≤ k := by omega
    have he : k + 1 - d = (k - d) + 1 := by omega
    rw [he, pow_succ] at hj ⊢
    change SignTargets.NodeAt s (i * (2 ^ (k - d) * 2) + j)
      (if d = k + 1 then root
        else if j < 2 ^ (k - d) then left.node d j else right.node d (j - 2 ^ (k - d)))
    by_cases hj' : j < 2 ^ (k - d)
    · rw [if_neg h, if_pos hj']
      convert hl d hd' j hj' using 1
      ring
    · rw [if_neg h, if_neg hj']
      convert hr d hd' (j - 2 ^ (k - d)) (by omega) using 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt hj')]
      ring

end ShrincsGolfCandidate.F139_2846.Machine.SignTopHeap
