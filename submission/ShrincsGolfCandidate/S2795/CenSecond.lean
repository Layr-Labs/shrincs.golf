-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenStrong
import ShrincsGolfCandidate.S2795.CenCount

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

open Classical in
noncomputable def ndL (U : Nat) (l : List Choice) : ℚ := umean Choice fun t => if covered U (lst l) t ∧ ¬ coveredD U (lst l) t then 1 else 0

theorem ndL_nonneg (U : Nat) (l : List Choice) : 0 ≤ ndL U l := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem ndL_nil (U : Nat) : ndL U [] = 0 := by
  unfold ndL
  refine (umean_congr fun t => if_neg fun h => ?_).trans (umean_const _ 0)
  have e : lst [] = ∅ := by ext c; simp
  rw [e] at h; exact not_covered_empty h.1
theorem sum_le_one (U : Nat) (l : List Choice) : covDir U (lst l) + ndL U l ≤ 1 := by
  unfold covDir ndL; rw [← umean_add]
  refine (umean_mono (g := fun _ => 1) fun t => ?_).trans (umean_const _ 1).le
  by_cases h1 : covered U (lst l) t <;> by_cases h2 : coveredD U (lst l) t <;> simp [h1, h2]

noncomputable def covT (k : Nat) (l : List Choice) : ℚ := if l.length ≤ 128 then covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l else 0
noncomputable def cross (k : Nat) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then ndL (Sheet.own k) l * (2 * covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l) else 0

theorem covT_nonneg (k : Nat) (l : List Choice) : 0 ≤ covT k l := by
  unfold covT; split_ifs; exacts [add_nonneg (covDir_nonneg _ _) (ndL_nonneg _ _), le_rfl]
theorem cross_nonneg (k : Nat) (l : List Choice) : 0 ≤ cross k l := by
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  unfold cross; split_ifs; exacts [mul_nonneg h2 (add_nonneg (mul_nonneg (by norm_num) h1) h2), le_rfl]

theorem fr_nums : (∀ j ≤ 128, Sheet.fr j ≤ 2 ^ 39) ∧ (∀ j ≤ 80, Sheet.fr j ≤ Sheet.fr 80) ∧ (∀ j ≤ 96, Sheet.fr j ≤ Sheet.fr 96) ∧
    ∀ j ≤ 128, Sheet.fr j ≤ Sheet.fr 128 := by decide +kernel

theorem covDir_fr {k : Nat} (hk : k < 3) (l : List Choice) : covDir (Sheet.own k) (lst l) ≤ Sheet.fr l.length / 2 ^ 45 := by
  have h : covDir (Sheet.own k) (lst l) ≤ (l.length * (l.length + 8 * (l.length / 8)) ^ 4 : Nat) / 2 ^ 45 :=
    covDir_le _ (Sheet.own k / 2) ((by decide : ∀ k < 3, 2 * (Sheet.own k / 2) = Sheet.own k) k hk) l
  unfold Sheet.fr
  rw [Nat.cast_min, ← min_div_div_right (by positivity)]
  refine le_min ((covDir_le_one _ _).trans (le_of_eq ?_)) h
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

noncomputable def sqD (k : Nat) (l : List Choice) : ℚ := covR 0 k l * (Sheet.fr l.length / 2 ^ 45)

theorem sqD_nonneg (k : Nat) (l : List Choice) : 0 ≤ sqD k l := mul_nonneg (covR_nonneg 0 k l) (by positivity)

theorem covR_zero (k : Nat) (l : List Choice) (h : l.length ≤ 128) : covR 0 k l = covDir (Sheet.own k) (lst l) := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [List.length_eq_zero_iff.mp h0, covR_nil, show lst [] = ∅ by ext c; simp, covDir_empty]
  · exact if_pos ⟨h0, h⟩

theorem covT_sq {k : Nat} (hk : k < 3) (l : List Choice) : covT k l ^ 2 ≤ sqD k l + cross k l := by
  unfold covT cross sqD
  split_ifs with h
  · rw [covR_zero k l h]
    have h1 := mul_le_mul_of_nonneg_left (covDir_fr hk l) (covDir_nonneg (Sheet.own k) (lst l))
    nlinarith
  · have := covR_nonneg 0 k l; positivity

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

def mt (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * 1) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)
def dg (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * Sheet.fr (i + 1)) + Sheet.far (wy y) Sheet.fr k : Nat) : ℚ) / 2 ^ 365))

def ld (i : Nat) : Nat := if i ≤ 64 then i else if i ≤ 80 then 80 else if i ≤ 96 then 96 else 128

noncomputable def crossSum (S : Finset HTPos) (P : Prm Salt GoodDigest) : ℝ≥0∞ := ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (cross p.sh (chs p t)))

def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1 / 10 ^ 6) * (mt y + Sheet.fire / Sheet.acc) ^ 2 + 2 * Sheet.last y + (dg y + x)

def CrossFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S → crossSum S P ≤ ofQ (1 / 2 ^ 168)

theorem qle {a b : ℚ} (h : a ≤ b) {x : ℝ≥0∞} (hx : x ≤ ofQ a) : x ≤ ofQ b := hx.trans (qmono h)

end ShrincsGolfCandidate.S2795.Cen
