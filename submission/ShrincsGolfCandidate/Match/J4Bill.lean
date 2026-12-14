import ShrincsGolfCandidate.Match.J4Early
import ShrincsGolfCandidate.Match.J4RunY
import ShrincsGolfCandidate.Match.J8GuessR1

/-! Average over the external hash table before averaging over the two
digest tapes. The guess floor is already included in the survival term. -/
namespace ShrincsGolfCandidate.J4
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Security (cE covL ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono halfCost halfCost_le numbers)
open KeyW.Security (alive_tail halfBad_le rootBad_le)
open J3 (FibTab eager_lazy hq_hazard real_Ycov_lt_one EarlyException tagFlag Player CCore CState)
open J8 (priceR1 pricedPlayerR1 lazy_J_le_R1)
open J8.Shared (Opening billed)
open scoped ENNReal

theorem halfCost_le_strong {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : S2769.Security.IsKey S P)
    (hS : KeyW.Sheet.Zm ≤ KeyW.wgt S) : halfCost P ≤ ofQ Match2769.half := by
  obtain ⟨-, -, -, n4, n5, -, -, n8⟩ := numbers
  rw [← n8, ofQ_mul n5, ofQ_add (by positivity) (by positivity)]
  unfold halfCost cE
  refine mul_le_mul' le_rfl (add_le_add ?_ (rootBad_le S P hP hS))
  have : ofQ (Match2769.hb / 2) = ofQ Match2769.hb / 2 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]
  exact ENNReal.div_le_div_right (halfBad_le S P hP hS) 2


theorem halfCost_mean_le_explicit {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (hF : S2769.Security.FailLaw σ fails) (hP : ∀ e, S2769.Security.IsKey (S2769.Security.alive (fails e)) (P e))
    (Q : ℕ) :
    expectedValue σ (fun e => (Q : ℝ≥0∞) * halfCost (P e)) ≤
      (Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) := by
  obtain ⟨hts, -⟩ := alive_tail σ fails hF
  rw [ev_const_mul]
  refine mul_le_mul' le_rfl ?_
  have hpt : ∀ e : Env, halfCost (P e) ≤
      ofQ Match2769.half + ofQ (3 / 2 * Match2769.c) * ind (KeyW.wgt (KeyW.Security.alive (fails e)) < KeyW.Sheet.Zm) := by
    intro e
    by_cases hM : KeyW.Sheet.Zm ≤ KeyW.wgt (KeyW.Security.alive (fails e))
    · exact (halfCost_le_strong (hP e) hM).trans le_self_add
    · rw [ind_of (Nat.lt_of_not_le hM), mul_one]
      exact (halfCost_le (P e)).trans le_add_self
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, ev_const, ev_const_mul, ← probEvent_eq_ev_ind, mul_comm (ofQ (3 / 2 * Match2769.c))]
  exact add_le_add le_rfl (mul_le_mul' hts le_rfl)


theorem cE_lt_one : cE < 1 := by
  have h : Match2769.c < 1 := by decide +kernel
  change ENNReal.ofReal ((Match2769.c : ℚ) : ℝ) < 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast h)

/-- Bernoulli's inequality in `ℝ≥0∞`: `1 - (1 - x)^Q ≤ Q * x`. -/
theorem one_sub_pow_le_mul (x : ℝ≥0∞) (Q : ℕ) : 1 - (1 - x) ^ Q ≤ (Q : ℝ≥0∞) * x := by
  have h1 : ∀ n : ℕ, 1 ≤ (1 - x) ^ n + (n : ℝ≥0∞) * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases le_total x 1 with hx | hx
      · have hstep : (1 - x) ^ n ≤ (1 - x) ^ (n + 1) + x := by
          have hp : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
          calc (1 - x) ^ n = (1 - x) ^ n * ((1 - x) + x) := by rw [tsub_add_cancel_of_le hx, mul_one]
            _ = (1 - x) ^ (n + 1) + (1 - x) ^ n * x := by rw [mul_add, pow_succ]
            _ ≤ (1 - x) ^ (n + 1) + x := add_le_add le_rfl (mul_le_of_le_one_left' hp)
        calc 1 ≤ (1 - x) ^ n + (n : ℝ≥0∞) * x := ih
          _ ≤ ((1 - x) ^ (n + 1) + x) + (n : ℝ≥0∞) * x := add_le_add hstep le_rfl
          _ = (1 - x) ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * x := by push_cast; ring
      · have hnx : 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞) * x := by
          calc 1 = 1 * 1 := (one_mul 1).symm
            _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * x := mul_le_mul' (by exact_mod_cast Nat.succ_pos n) hx
        exact hnx.trans le_add_self
  exact tsub_le_iff_left.2 (h1 Q)

abbrev Params := Prm Salt GoodDigest

noncomputable def survival (P : Params) (Q : ℕ) (t : List GoodDigest) : ℝ≥0∞ :=
  PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov P covL t) - PkE.nS)) ^ Q)

noncomputable def tapeMean (Q cap : ℕ) (P : Params) :=
  expectedValue (sampleList P.dist (ShrincsGolf.LIFETIME + cap)) (survival P Q)

noncomputable def markedCost (x : CCore × Bool × ℝ≥0∞) :=
  ind (x.2.1 = true ∨ detBadH covL x.1) + x.2.2

noncomputable def earlyMean (Q cap : ℕ) (P : Params) (A : Adv Salt Message GoodDigest) :=
  expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) fun b =>
    expectedValue (sampleList P.dist cap) fun e =>
      Pr[fun s => EarlyException covL b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)]

section
variable (ans : Opening) (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab)
  (fib : FibTab) (tp : Tape) (P : Params) {S : Finset HTPos}
  (key : S2769.Security.IsKey S P) (skip : ∀ s : CState, otherStep P s = pure s)
  (D : Finset Query) (Q : ℕ)

local notation "A" => pricedPlayerR1 ans billed adv w raw fib tp
local notation "L" => ShrincsGolf.LIFETIME

include key skip

theorem fixed_tape (hf : J3.Fresh ∅ A) (hi : J3.Inside D A)
    (b e : List GoodDigest) (hl : L ≤ b.length) :
    expectedValue (tableDraw D) (fun t =>
      expectedValue (runY P (extend D ∅ t) A Q L (initSt b e)) (fun p => markedCost (p.1.core,p.2))) ≤
      survival P Q (b ++ e) + expectedValue (tableDraw D) (fun t =>
        Pr[fun s => EarlyException covL b e s.core |
          run P (J3.toAdv (extend D ∅ t) A) Q L (initSt b e)]) := by
  let f : CState → CState → Bool := tagFlag covL (b ++ e)
  let s : CState := initSt b e
  let h := max cE (Ycov P covL (b ++ e)) - PkE.nS
  have he : PkE.nS + h = max cE (Ycov P covL (b ++ e)) :=
    add_tsub_cancel_of_le (nS_le_cE.trans (le_max_left _ _))
  have hh : h ≠ ⊤ := ne_top_of_le_ne_top
    (ne_top_of_lt (max_lt cE_lt_one (real_Ycov_lt_one key (b ++ e)))) tsub_le_self
  refine (expectedValue_mono (tableDraw D)
    (fun t => blind_bill_Y P skip A (extend D ∅ t) Q L b e hl)).trans ?_
  rw [expectedValue_add]
  refine add_le_add ?_ le_rfl
  let := tableSampler D
  change expectedValue ($ᵗ (D → BitVec 256)) (fun t =>
    expectedValue (SpikeJ.play (J3.eagerTree P f (extend D ∅ t) A L s) Q) SpikeJ.J) ≤ _
  rw [eager_lazy P f D (extend D ∅) (fun t q => by simp [extend,q.2])
    (fun _ _ q hq => by simp [extend,hq]) A ∅ hf hi]
  exact lazy_J_le_R1 ans w raw fib tp P f hh (by rw [he]; exact le_max_left _ _)
    (fun r m st => (hq_hazard P covL (b ++ e) r m st).trans
      (by rw [he]; exact le_max_right _ _)) adv L Q s

theorem table_mean (cap : ℕ) (hf : J3.Fresh ∅ A) (hi : J3.Inside D A) :
    expectedValue (tableDraw D) (fun t =>
      expectedValue (detGameY P (extend D ∅ t) A Q L) markedCost) ≤
      tapeMean Q cap P + expectedValue (tableDraw D) (fun t =>
        earlyMean Q cap P (J3.toAdv (extend D ∅ t) A)) := by
  have ht (t : D → BitVec 256) := ev_congr_S (detGameY_eq_blind P (extend D ∅ t) A Q L cap) markedCost
  simp only [expectedValue_bind,expectedValue_pure] at ht
  simp_rw [ht]
  unfold tapeMean earlyMean
  rw [← ev_cat P L cap, S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (tableDraw D),
    ← expectedValue_add]
  refine expectedValue_mono_of_support fun b hb => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (tableDraw D), ← expectedValue_add]
  exact expectedValue_mono _ fun e => fixed_tape ans adv w raw fib tp P key skip D Q hf hi b e
    (sampleList_length_of_mem _ _ b hb).ge

end
end ShrincsGolfCandidate.J4
