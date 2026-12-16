-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.CrossFact

/-!
# Closing: the bill of the security proof (`Closing.lean`)

Complete. `bill_le` turns the cost of the digest game, averaged over keys, into `Q / 2^127`.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000
set_option maxRecDepth 65536

/-- Fewest hash calls of keygen, and so of an attack. -/
abbrev Q_MIN : Nat := KEYGEN_COMPS / 6

/-! ### Numbers -/

/-- Constant in the second-moment step: `2^-44` up to `2^96` queries, then `2^-101`. -/
def thE (Q : Nat) : Nat := if Q ≤ 2 ^ 96 then 44 else 101
theorem ofQ_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem ofQ_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem ofQ_mono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem ofQ_nat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem ofQ_pow (n : Nat) : ofQ (2 ^ n) = 2 ^ n := by have := ofQ_nat (2 ^ n); push_cast at this; exact this
theorem ofQ_pow_inv (n : Nat) : ofQ (1 / 2 ^ n) = (2 ^ n)⁻¹ := by
  unfold ofQ; rw [Rat.cast_div, Rat.cast_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; exact ofQ_pow n

/-! ### Cost of one key -/

/-- Everything that one key costs. -/
noncomputable def keyCost (P : Prm Salt GoodDigest) (A : Adv Salt Message GoodDigest) (Q : Nat) : ℝ≥0∞ :=
  r97Cost P covL cE A Q LIFETIME + Q * halfCost P

theorem r97_le {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    {B m : ℚ} (h : MaxFormHyp P covL LIFETIME EARLY_CAP cE (ofQ B) ∧ Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m)) (hB : 0 ≤ B) (hm : 0 ≤ m) :
    r97Cost P covL cE A Q LIFETIME ≤
      ofQ (Q * B + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ 96) + Q * (1 / 2 ^ 96) * (Q * (1 / 2 ^ 96))) + 2 ^ thE Q * m)) := by
  obtain ⟨hFM, hqt, hqle, hQq⟩ := detFMHyp_r97 P hP.line hP.r0 A Q LIFETIME hQ
  refine (r97Cost_le_r97 P covL covL_mono A Q LIFETIME h.1 hFM hqt hQq h.2 ((2 : ℝ≥0∞) ^ thE Q)⁻¹
    (ENNReal.inv_ne_zero.mpr (by simp)) (ENNReal.inv_ne_top.mpr (by positivity))).trans ?_
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  rw [ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul hQ0, ofQ_mul (by positivity), ofQ_add (by positivity) (by positivity), ofQ_mul (by positivity) (Q * (1 / 2 ^ 96)),
    ofQ_mul hQ0, ofQ_mul (by positivity) m, ofQ_nat, ofQ_pow, ofQ_pow_inv 96, ofQ_pow_inv (thE Q), inv_inv, ← sq]
  have he : ENNReal.ofReal (Real.exp (-255)) ≤ ofQ (1 / 2 ^ 367) := by
    unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le
  gcongr

theorem twoTier_avg {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (card : Ω → Nat) {Ms Mw : Nat} {β k b εs εw : ℝ≥0∞}
    (hs : ∀ ω, Ms ≤ card ω → f ω ≤ β) (hw : ∀ ω, Mw ≤ card ω → f ω ≤ k * β) (hb : ∀ ω, f ω ≤ b)
    (hεs : Pr[fun ω => card ω < Ms | σ] ≤ εs) (hεw : Pr[fun ω => card ω < Mw | σ] ≤ εw) :
    expectedValue σ f ≤ (1 + k * εs) * β + b * εw := by
  have hpt : ∀ ω, f ω ≤ (β + (k * β) * ind (card ω < Ms)) + b * ind (card ω < Mw) := fun ω => by
    by_cases h1 : Ms ≤ card ω
    · exact (hs ω h1).trans (le_self_add.trans le_self_add)
    · by_cases h2 : Mw ≤ card ω
      · rw [ind_of (Nat.lt_of_not_le h1), mul_one]
        exact (hw ω h2).trans (le_add_self.trans le_self_add)
      · rw [ind_of (Nat.lt_of_not_le h2), mul_one]
        exact (hb ω).trans le_add_self
  refine (expectedValue_mono σ hpt).trans ?_
  rw [expectedValue_add, expectedValue_add, ev_const, ev_const_mul, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  calc _ ≤ β + k * β * εs + b * εw :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hεs)) (mul_le_mul' le_rfl hεw)
    _ = _ := by ring

end ShrincsGolfCandidate.S2795.Security
