-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CostRoot
import ShrincsGolfCandidate.Match.Unsent3
import ShrincsGolfCandidate.Match.UnsentBud60Sign
import ShrincsGolfCandidate.Match.Unsent0Law
set_option debug.skipKernelTC true

/-! The joint moment combines two bounded half lists with the acceptance probability. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp Cost

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (bins b)} {Acc : V → Bool}

theorem MoU_tab [Nonempty V] {x z y M : ℝ} (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) {b C : ℕ}
    {l r : Shp} (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) {A B : List ℕ} (mA : Mon A) (mB : Mon B) (lA : l.cap < A.length) (lB : l.cap < B.length) (bA : Bd π res z l A)
    (bB : Bd π res z r B) (q : ℕ → ℝ) (hq : ∀ s < l.cap + l.cap, sv (Fin (bins b)) y ((s + 1) / 2) (s / 2) ≤ q s)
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

namespace ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolf Scheme BudU

/-- Apply the per-tree fresh estimate at the actual cache of the attempt. -/
theorem fresh_laws : Laws where
  ht l hl p ends cr hcr ch fr := by
    unfold RowLaw Next60.failRate Match2769.Offers.layer
    rw [if_pos hl]
    exact CapU.unsent_row_le hl hcr (ht_offer_law _ _ hl (tree_lt l p) ends _ _ cr hcr ch fr)
  fts p tops ds hd cr hcr ch fr := by
    have low : 4 ≤ p.uLog := Nat.le_add_right _ _
    have high : p.uLog < 7 := by have := sh_lt p; unfold HTPos.uLog; omega
    unfold RowLaw Next60.failRate Match2769.Offers.layer
    rw [if_neg (by omega : ¬p.uLog < 3)]
    have e := CapU.law_le high (by omega)
      (if_neg (by omega : ¬p.uLog < 3) : Match2769.Offers.layer p.uLog = 0) hcr
    rw [Match2769.Offers.search, if_neg (by omega : ¬p.uLog < 4)] at e
    exact (fts_paired_offer_law p.nat _ low high tops ds hd _ _ cr hcr ch fr).trans e

end ShrincsGolfCandidate.S2769.BudU60

namespace Next60.Cost
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.BudU
open ShrincsGolfCandidate.Match.Cost (S)
open Match2769.Offers (listErr layer issue penalty)
open ShrincsGolfCandidate.S2795.Budgets (zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)

/-- The hard cost before the winning word is read again. -/
def hc60 (i : Nat) := CR (layer i) + 100 + HB i
theorem row60 : (∀ i < 3, hc60 i = mT i + HB i) ∧
    ∀ s < 3, hc60 (4+s) = mF + FB s := by decide +kernel

/-- Root and offer factors before charging exceptional outcomes. -/
noncomputable def limit (i : Nat) : ℝ :=
  bound * ((rootN i : ℝ) / S) * Match2769.geom (layer i)

theorem power_le (n : Nat) : zr ^ n ≤ (zpow n : ℝ) := by
  have h := Bud.sign_pow n
  rw [zr_eq, ← ENNReal.ofReal_pow (zero_le_one.trans zr_one)] at h
  have hn : 0 ≤ zpow n := by unfold zpow pw; positivity
  exact (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hn : (0 : ℝ) ≤ zpow n)).mp h

theorem rare_guard {i : Nat} (hi : i < 7) (h : i ≠ 3) :
    (bound * ((listErr i : ℝ) + 1 / 2^86) + bound * (1 / 2^86)) * zr ^ hc60 i ≤
      (reserveN i : ℝ) / S := by
  have hp := (Rat.cast_le (K := ℝ)).2 (reserve_ok i hi h)
  rw [Rat.cast_mul, Rat.cast_mul, CapU.penalty_cast, issue] at hp
  push_cast at hp
  have he : hc60 i ≤ costCap i := by unfold hc60 costCap; omega
  have h0 : 0 ≤ (listErr i : ℝ) := by unfold listErr; positivity
  have hb : 0 ≤ bound := by norm_num [bound]
  rw [← mul_add, add_assoc, show (1:ℝ)/2^86 + 1/2^86 = 1/2^85 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ zr_one he).trans (power_le _))
    (by positivity)).trans ?_
  rw [show (S : ℝ) = 2^64 by norm_num [S]]
  exact hp

theorem charge_le {i : Nat} (hi : i < 7) (h : i ≠ 3) :
    ENNReal.ofReal (limit i + (reserveN i : ℝ) / S) ≤ qE (direct i) := by
  have hd := (Rat.cast_le (K := ℝ)).2 (direct_ok i hi h).1
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, CapU.penalty_cast] at hd
  push_cast at hd
  rw [limit, show (S : ℝ) = 2^64 by norm_num [S]]
  exact ENNReal.ofReal_le_ofReal hd

end Next60.Cost
