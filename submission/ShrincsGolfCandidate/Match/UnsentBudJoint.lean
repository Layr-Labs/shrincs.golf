import ShrincsGolfCandidate.Match.CostRoot
import ShrincsGolfCandidate.Match.Unsent3
import ShrincsGolfCandidate.Match.UnsentBudGen

/-!
# From the cost tables to the joint search (`UnsentBudJoint.lean`)

`MoU_tab`: `MoU_le` for two halves that have tables `A`, `B` in the form of `Cost.kind_ok`. `mean_acc`: its success chance. `joint_tab` (`UnsentTab2.lean`) goes on to
whole calls, the field `joint` of `Tables`.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp Cost

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}

theorem MoU_tab [Nonempty V] {x z y M : ℝ} (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) {b C : ℕ}
    {l r : Shp} (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) {A B : List ℕ} (mA : Mon A) (mB : Mon B) (lA : l.cap < A.length) (lB : l.cap < B.length) (bA : Bd π res z l A)
    (bB : Bd π res z r B) (q : ℕ → ℝ) (hq : ∀ s < l.cap + l.cap, sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hM : x * z / y * (cost z A B 0 + ∑ s ∈ range (l.cap + l.cap), q s * (cost z A B (s + 1) - cost z A B s)) ≤ M) : MoU π res Acc z (join b C l r) ≤ M := by
  refine (MoU_le π res Acc hx hx0 hx1 hz hy y0 b C l r hb hc (fun j => (A.getD j 0 : ℝ) / S) (fun j => (B.getD j 0 : ℝ) / S) bA (fun j hj => bB j (hc ▸ hj)) q hq
    fun s hs => cost_mono hz mA mB lA lB s (by omega)).trans (le_trans (le_of_eq ?_) hM)
  simp only [cost, pow_zero, one_mul, Nat.zero_add, show (0 + 1) / 2 = 0 from rfl]
end
end ShrincsGolfCandidate.Match

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V RCache)
open ShrincsGolfCandidate.Match (MoU errG)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le)
open scoped ENNReal BigOperators

theorem mean_acc {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) : (𝔼 v : BitVec 256, if accU (skipOK l) l t v then (1 : ℝ) else 0) = (hit l : ℝ) := by
  classical
  have h := card_target hl ht (fun v => skipOK l v = true)
  rw [ranks_skip hl] at h
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_congr fun u _ => accU_iff l t u, h, Fintype.card_bitVec, hit]
  generalize K_HIT_144 * N_SKIP l = B
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The signing rate as a real number. -/
noncomputable def zr : ℝ := (2 : ℝ) ^ ((16 : ℝ) / 3744996)
theorem zr_one : 1 ≤ zr := Real.one_le_rpow (by norm_num) (by positivity)
theorem zr_pow : zr ^ 3744996 = 2 ^ 16 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
theorem zr_eq : zSign = ENNReal.ofReal zr := by rw [ShrincsGolfCandidate.S2795.Budgets.zSign_eq_ofReal, zr]; norm_num [BUDGET_SIGN]

end ShrincsGolfCandidate.S2769.BudU
