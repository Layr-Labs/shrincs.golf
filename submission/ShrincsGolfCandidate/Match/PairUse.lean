import ShrincsGolfCandidate.Match.PairTab
import ShrincsGolfCandidate.Match.PairTab5

/-! The pair law for 4, 8, 16 and 32 residues, in the form the cost recursion needs. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Pair

/-- Table for `2 ^ b` residues. -/
def tab : ℕ → List ℕ
  | 2 => tab2 | 3 => tab3 | 4 => tab4 | 5 => tab5 | _ => []

/-- Number of packed thresholds for a residue space of size `c`. -/
def thresholds (c : ℕ) : ℕ := cond (Nat.beq c 32) 160 80

theorem tab_len : (tab 2).length = 41 ∧ (tab 3).length = 61 ∧ (tab 4).length = 91 := by decide +kernel

section
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Pair law.** Lists of `(t + 1) / 2` and `t / 2` uniform residues have at most `T` equal pairs with at most
the chance in the table, the exact value rounded up to a multiple of `2 ^ -20`. -/
theorem pair_law {b : ℕ} (hR : Fintype.card R = 2 ^ b) {t : ℕ} (ht : t < (tab b).length) {T : ℕ} (hT : T < thresholds (2 ^ b)) :
    pT R ((t + 1) / 2) (t / 2) (T + 1) ≤ (ent (tab b)[t] T : ℝ) / 2 ^ 20 := by
  rw [pT_congr (S := Fin (2 ^ b)) (by simpa using hR)]
  match b, ht, hT with
  | 0, h, _ | 1, h, _ | _ + 6, h, _ => simp [tab] at h
  | 2, h, hT => exact check_sound tab_ok 1 (by simp) t h T hT
  | 3, h, hT => exact check_sound tab_ok 2 (by simp) t h T hT
  | 4, h, hT => exact check_sound tab_ok 3 (by simp) t h T hT
  | 5, h, hT => exact pair_law5 (by simp) h hT

/-- Longer lists have fewer than `T` pairs less often: the last row of a table covers all later lengths. -/
theorem pT_anti [Nonempty R] {s t : ℕ} (h : s ≤ t) (T : ℕ) :
    pT R ((t + 1) / 2) (t / 2) T ≤ pT R ((s + 1) / 2) (s / 2) T := by
  rw [← pr_cntP (n := (t + 1) / 2) (m := t / 2) le_rfl le_rfl,
    ← pr_cntP (n := (t + 1) / 2) (m := t / 2) (t := s) (by omega) (by omega)]
  exact pr_mono fun p hp => (cntP_mono h _ _).trans_lt hp

end
end ShrincsGolfCandidate.Match.Pair
