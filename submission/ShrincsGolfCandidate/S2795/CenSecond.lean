-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenStrong
import ShrincsGolfCandidate.S2795.CenCount

/-!
# Second moment of the coverage, and the weak tier (`CenSecond.lean`)

`cross` is what coverage that is not direct adds to the second moment at one position. The firewall fact alone gives `m2F`, at most `m2N`; the smaller number
`m2S` of `Security.lean` needs `CrossFact`.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

/-! ### Coverage that is not direct, at one position -/

open Classical in
/-- Share of the targets that are covered, but not directly. -/
noncomputable def ndL (U : Nat) (l : List Choice) : ℚ := umean Choice fun t => if covered U (lst l) t ∧ ¬ coveredD U (lst l) t then 1 else 0

theorem ndL_nonneg (U : Nat) (l : List Choice) : 0 ≤ ndL U l := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem sum_le_one (U : Nat) (l : List Choice) : covDir U (lst l) + ndL U l ≤ 1 := by
  unfold covDir ndL; rw [← umean_add]
  refine (umean_mono (g := fun _ => 1) fun t => ?_).trans (umean_const _ 1).le
  by_cases h1 : covered U (lst l) t <;> by_cases h2 : coveredD U (lst l) t <;> simp [h1, h2]

/-- What coverage that is not direct adds to the square. -/
noncomputable def cross (k : Nat) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then ndL (Sheet.own k) l * (2 * covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l) else 0

theorem fr_nums : (∀ j ≤ 128, Sheet.fr j ≤ 2 ^ 39) ∧ (∀ j ≤ 80, Sheet.fr j ≤ Sheet.fr 80) ∧ (∀ j ≤ 96, Sheet.fr j ≤ Sheet.fr 96) ∧
    ∀ j ≤ 128, Sheet.fr j ≤ Sheet.fr 128 := by decide +kernel

theorem covDir_fr {k : Nat} (hk : k < 3) (l : List Choice) : covDir (Sheet.own k) (lst l) ≤ Sheet.fr l.length / 2 ^ 45 := by
  have h : covDir (Sheet.own k) (lst l) ≤ (l.length * (l.length + 8 * (l.length / 8)) ^ 4 : Nat) / 2 ^ 45 :=
    covDir_le _ (Sheet.own k / 2) ((by decide : ∀ k < 3, 2 * (Sheet.own k / 2) = Sheet.own k) k hk) l
  unfold Sheet.fr
  rw [Nat.cast_min, ← min_div_div_right (by positivity)]
  refine le_min ((covDir_le_one _ _).trans (le_of_eq ?_)) h
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

theorem cross_le {k : Nat} (hk : k < 3) (l : List Choice) : cross k l ≤ 65 / 64 * ndL (Sheet.own k) l := by
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  unfold cross; split_ifs with h
  · have h3 : covDir (Sheet.own k) (lst l) ≤ 1 / 64 := by
      refine (covDir_fr hk l).trans ?_
      have : (Sheet.fr l.length : ℚ) ≤ 2 ^ 39 := by exact_mod_cast fr_nums.1 _ h
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [sum_le_one (Sheet.own k) l]) h2
  · exact mul_nonneg (by norm_num) h2

/-! ### Sums of the sheet -/

/-- Mean direct coverage, and its second moment at one position. -/
def mt (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * 1) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)
/-! ### Moments -/

/-- What coverage that is not direct adds to the second moment, over all positions. -/
noncomputable def crossSum (S : Finset HTPos) (P : Prm Salt GoodDigest) : ℝ≥0∞ := ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (cross p.sh (chs p t)))

/-! ### What follows -/

/-- Missing for `strong_second` and `weak_facts` as they stand in `Security.lean`. -/
def CrossFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S → crossSum S P ≤ ofQ (1 / 2 ^ 168)

/-! Without the additional fact: the same two theorems for the larger number `m2N` in place of `m2S`. -/

end ShrincsGolfCandidate.S2795.Cen
