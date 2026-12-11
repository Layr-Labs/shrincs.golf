import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMLazyEager
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTailBridge2899
import ShrincsGolf.Parameters

/-!
# EXT-14 · `DetFMHyp` from EXT-2 (`DetFMBridge2899.lean`)

EXT-10 §3.4, step 4. `main_rep` (`DetFMLazyEager.lean`) writes every functional of the early-hit
count of the detached game as an average over the digest stream `ρ ← sampleList dist Q` of EXT-2's
eager sum `∑_ξ P0(ξ) · F(earlyHitsL d T univ (toG … ρ) ξ)`. For each fixed `ρ`, `toG … ρ` is a `GTree`
with `qb ≤ Q` (`qb_toG`), so `AdaptivePoissonDom.adaptiveEarlyHitBound_game` (`n = 1`, `L = univ`)
bounds its factorial moments by `C(Q, j)·((2 − p)/|G|)^j`. Averaging over `ρ` in `ℝ≥0∞` gives
`R97.DetFMHyp` (no `Fintype D` is needed: the digest stream is only ever averaged).

Exports:
* `R97.detFMHyp_of_adaptiveEarlyHit`: for any finite group `G`, counter-mode line `line r i = r + i•d`,
  uniform `r0Dist`, `p = P.accProb` (any value) and finite `Msg`:
  `DetFMHyp P adv Q L ((2 − p)/|G|)`.
* `R97.detFMHyp_2899`: `G = ZMod 2^97`, `d = 1`, `Msg = Message = Bytes 32`, `Q ≤ 2^127`: the
  hypothesis at `q = (2 − p)/2^97`, `q ≠ ⊤`, and `Q·q ≤ 2^31` (via EXT-2's `Qq_le_design`).
* `R97.ideal_secure_maxform_r97_avg_2899`: EXT-10's `ideal_secure_maxform_r97_avg` with `DetFMHyp`,
  `q ≠ ⊤` and `Q·q ≤ 2^31` discharged (O1 closed: no early-hit hypothesis remains).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
  (GTree Kc qb hitL accA fA Smp Ans earlyHitsL P0 νA adaptiveEarlyHitBound_game Qq_le_design mu)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive (bw)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-! ### 1. Real/extended-real conversions -/

theorem ofReal_νA (p : ℝ≥0∞) (hp : p ≤ 1) (ω : Ans 1) :
    ENNReal.ofReal (νA p.toReal 1 ω) = wNu p ω := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  unfold νA bw wNu
  rw [Nat.cast_one, div_one]
  by_cases h : ω.1 = true
  · rw [if_pos h, if_pos h, ENNReal.ofReal_toReal hpt]
  · rw [if_neg h, if_neg h, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hpt]

theorem νA_nonneg (p : ℝ≥0∞) (hp : p ≤ 1) (ω : Ans 1) : 0 ≤ νA p.toReal 1 ω := by
  unfold νA bw
  rw [Nat.cast_one, div_one]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · have : p.toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hp
      simpa using this
    linarith

variable {G Msg D : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Msg] [DecidableEq Msg]

theorem P0_nonneg' (p : ℝ≥0∞) (hp : p ≤ 1) (ξ : Msg → Smp G (Ans 1)) : 0 ≤ P0 (νA p.toReal 1) ξ :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Finset.prod_nonneg fun _ _ => νA_nonneg p hp _) (Nat.cast_nonneg _)

/-- The initial conditional weight is EXT-2's product law `P0`. -/
theorem wAll_empty_eq (p : ℝ≥0∞) (hp : p ≤ 1) (g : Msg → G) (ξ : Msg → Smp G (Ans 1)) :
    wAll p (emptyCore : Core G Msg D) g ξ = ENNReal.ofReal (P0 (νA p.toReal 1) ξ) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold wAll P0
  rw [ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun m _ => ?_
    have hU : ((emptyCore : Core G Msg D).mst m).isU = true := rfl
    unfold wMsg
    rw [if_pos hU, ENNReal.ofReal_div_of_pos hG, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
    congr 1
    simp only [mu]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl fun y _ => (ofReal_νA p hp _).symm
    · intro y _; exact νA_nonneg p hp _
  · intro m _
    exact div_nonneg (Finset.prod_nonneg fun y _ => νA_nonneg p hp _) (Nat.cast_nonneg _)

theorem ofReal_rate (p : ℝ≥0∞) (hp : p ≤ 1) :
    ENNReal.ofReal ((2 - p.toReal) * ((Finset.univ : Finset (Fin 1)).card : ℝ) /
      (((1 : ℕ) : ℝ) * (Fintype.card G : ℝ))) = (2 - p) / (Fintype.card G : ℝ≥0∞) := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_one, mul_one, one_mul,
    ENNReal.ofReal_div_of_pos hG, ENNReal.ofReal_natCast, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hpt, ENNReal.ofReal_ofNat]

/-! ### 2. Steps 1–3 assembled: the detached game as a stream average of EXT-2 sums -/

/-- **Lazy = eager for the detached game.** For every functional `F` of the early-hit count,
    `E_detGame[F(K)] = E_ρ[∑_ξ wAll(empty) ξ · F(earlyHitsL d T univ (toG … ρ) ξ)]`. -/
theorem detGame_ev_eq (P : Prm G D) (d : G) (hline : ∀ r i, P.line r i = r + i • d)
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = (Fintype.card G : ℝ≥0∞)⁻¹) (adv : Adv G Msg D) (Q L : ℕ)
    (F : ℕ → ℝ≥0∞) :
    expectedValue (detGame P adv Q L) (fun c => F c.early.length) =
      expectedValue (sampleList P.dist Q) (fun ρ => ∑ ξ, wAll P.accProb (emptyCore : Core G Msg D) (fun _ => 0) ξ *
        F (earlyHitsL d P.T (Finset.univ : Finset (Fin 1))
          (toG (Finset.univ : Finset Msg).toList adv Q L (fun _ => none) ρ) ξ)) := by
  have hall : ∀ m : Msg, m ∈ (Finset.univ : Finset Msg).toList :=
    fun m => Finset.mem_toList.mpr (Finset.mem_univ m)
  have h := main_rep F P d (Finset.univ : Finset Msg).toList hall hline hr0 adv Q L emptyCore
    (fun _ => 0) Q (lzInv_empty d P.T _) le_rfl
  unfold detGame
  rw [expectedValue_bind]
  simp only [expectedValue_pure]
  rw [show (initSt [] [] : St G Msg D) = ⟨emptyCore, [], []⟩ from rfl, h]
  have hmem : memOf (emptyCore : Core G Msg D) = fun _ => none := by
    funext z; simp [memOf, emptyCore, MState.hon]
  have hdone : doneSet (emptyCore : Core G Msg D) = ∅ := by
    ext m; simp [mem_doneSet, emptyCore, MState.isDone]
  unfold Psi
  simp_rw [← ev_const_mul]
  rw [← ev_sum]
  rw [hmem, hdone]
  simp only [show (emptyCore : Core G Msg D).early.length = 0 from rfl, Nat.zero_add]
  rfl

/-! ### 3. Step 4: EXT-2 per stream, averaged over the stream -/

/-- EXT-2's factorial-moment bound for one projected tree, in `ℝ≥0∞`. -/
theorem perStream_le (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) (d : G) (T : ℕ)
    (t : GTree Msg G (Ans 1)) (Q : ℕ) (hq : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, ENNReal.ofReal (P0 (νA p.toReal 1) ξ) *
        ((earlyHitsL d T (Finset.univ : Finset (Fin 1)) t ξ).choose j : ℝ≥0∞) ≤
      (Q.choose j : ℝ≥0∞) * ((2 - p) / (Fintype.card G : ℝ≥0∞)) ^ j := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpR0 : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hpt
  have hpR1 : p.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hp1
    simpa using this
  have hB := (adaptiveEarlyHitBound_game d T (Finset.univ : Finset (Fin 1)) Nat.one_pos hpR0 hpR1 t hq).factorial_moment j
  have hq0 : 0 ≤ (2 - p.toReal) * ((Finset.univ : Finset (Fin 1)).card : ℝ) /
      (((1 : ℕ) : ℝ) * (Fintype.card G : ℝ)) := by
    apply div_nonneg
    · apply mul_nonneg (by linarith) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ∑ ξ, ENNReal.ofReal (P0 (νA p.toReal 1) ξ) *
          ((earlyHitsL d T (Finset.univ : Finset (Fin 1)) t ξ).choose j : ℝ≥0∞)
      = ENNReal.ofReal (∑ ξ, P0 (νA p.toReal 1) ξ *
          ((earlyHitsL d T (Finset.univ : Finset (Fin 1)) t ξ).choose j : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun ξ _ => mul_nonneg (P0_nonneg' p hp1 ξ) (Nat.cast_nonneg _))]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [ENNReal.ofReal_mul (P0_nonneg' p hp1 ξ), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((Q.choose j : ℝ) * ((2 - p.toReal) * ((Finset.univ : Finset (Fin 1)).card : ℝ) /
          (((1 : ℕ) : ℝ) * (Fintype.card G : ℝ))) ^ j) := ENNReal.ofReal_le_ofReal hB
    _ = (Q.choose j : ℝ≥0∞) * ((2 - p) / (Fintype.card G : ℝ≥0∞)) ^ j := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hq0,
          ofReal_rate p hp1]

/-! ### 3b. The degenerate rate `p = 0` (no point is ever accepted) -/

theorem honOf_none_of_rej (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (m : Msg)
    (h : ∀ y, ((ξ m).1 y).1 = false) : honOf d T ξ m = none := by
  unfold honOf fA ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR.firstAccepted
  rw [List.find?_eq_none.mpr (fun i _ => by simp [accA, h])]
  rfl

theorem KC_zero_of_noHon (d : G) (T : ℕ) (ξ : Msg → Smp G (Ans 1)) (h : ∀ m, honOf d T ξ m = none) :
    ∀ (t : GTree Msg G (Ans 1)) (S : Msg → Finset G) (Dn : Finset Msg), KC d T t S Dn ξ = 0 := by
  classical
  intro t
  induction t with
  | leaf => intro _ _; rfl
  | query m x k ih => intro S Dn; rw [KC_query]; exact ih _ _ _
  | sign m k ih =>
    intro S Dn
    rw [KC_sign, ih, hitN_eq, if_neg]
    rintro ⟨_, r, hr, _⟩
    rw [h m] at hr; cases hr

theorem rej_of_wAll_zero (g : Msg → G) (ξ : Msg → Smp G (Ans 1))
    (hW : wAll 0 (emptyCore : Core G Msg D) g ξ ≠ 0) : ∀ m y, ((ξ m).1 y).1 = false := by
  intro m y
  have h1 : wMsg 0 (emptyCore : Core G Msg D) g m (ξ m) ≠ 0 := by
    intro h0; apply hW; unfold wAll; exact Finset.prod_eq_zero (Finset.mem_univ m) h0
  have hU : ((emptyCore : Core G Msg D).mst m).isU = true := rfl
  unfold wMsg at h1
  rw [if_pos hU] at h1
  have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) y (Finset.mem_univ y)
  unfold wNu at h2
  by_contra hc
  have : ((ξ m).1 y).1 = true := by simpa using hc
  simp [this] at h2

theorem choose_zero_le (Q j : ℕ) (q : ℝ≥0∞) : ((Nat.choose 0 j : ℕ) : ℝ≥0∞) ≤ (Q.choose j : ℝ≥0∞) * q ^ j := by
  cases j with
  | zero => simp
  | succ j => simp

/-- **`DetFMHyp` from EXT-2** (EXT-10 §3.4 closed). For any finite group `G` with counter-mode line
    `line r i = r + i • d`, uniform `r0Dist`, acceptance probability `p = P.accProb` and finitely many
    messages, the detached game's early-hit count has factorial moments dominated by
    `Bin(Q, (2 − p)/|G|)`, for every adaptive adversary `adv`. (`p > 0` is EXT-2's theorem per digest
    stream; `p = 0` is the degenerate case where nothing is ever accepted.) -/
theorem detFMHyp_of_adaptiveEarlyHit (P : Prm G D) (d : G) (hline : ∀ r i, P.line r i = r + i • d)
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = (Fintype.card G : ℝ≥0∞)⁻¹)
    (adv : Adv G Msg D) (Q L : ℕ) :
    DetFMHyp P adv Q L ((2 - P.accProb) / (Fintype.card G : ℝ≥0∞)) := by
  have hp1 : P.accProb ≤ 1 := accProb_le_one P
  unfold DetFMHyp EarlyTail.FMHyp
  intro j
  rw [detGame_ev_eq P d hline hr0 adv Q L (fun K => (K.choose j : ℝ≥0∞))]
  rcases eq_or_lt_of_le (show (0 : ℝ≥0∞) ≤ P.accProb from zero_le) with hp0 | hp0
  · -- `p = 0`: on the support of the initial weight no answer is accepted, so `K = 0`
    rw [← hp0]
    calc expectedValue (sampleList P.dist Q) (fun ρ => ∑ ξ, wAll 0 (emptyCore : Core G Msg D) (fun _ => 0) ξ *
            ((earlyHitsL d P.T (Finset.univ : Finset (Fin 1))
              (toG (Finset.univ : Finset Msg).toList adv Q L (fun _ => none) ρ) ξ).choose j : ℝ≥0∞))
        = expectedValue (sampleList P.dist Q) (fun _ => ((Nat.choose 0 j : ℕ) : ℝ≥0∞)) := by
          congr 1; funext ρ
          rw [sum_congr_supp _ _ (fun _ => ((Nat.choose 0 j : ℕ) : ℝ≥0∞)) (fun ξ hW => by
            rw [show earlyHitsL d P.T (Finset.univ : Finset (Fin 1))
                (toG (Finset.univ : Finset Msg).toList adv Q L (fun _ => none) ρ) ξ = 0 from
              KC_zero_of_noHon d P.T ξ (fun m => honOf_none_of_rej d P.T ξ m
                (rej_of_wAll_zero (D := D) (fun _ => 0) ξ hW m)) _ _ _])]
          rw [← Finset.sum_mul, sum_wAll 0 (zero_le_one) _ _, one_mul]
      _ = ((Nat.choose 0 j : ℕ) : ℝ≥0∞) := ev_const _ _
      _ ≤ (Q.choose j : ℝ≥0∞) * ((2 - 0) / (Fintype.card G : ℝ≥0∞)) ^ j := choose_zero_le Q j _
  · calc expectedValue (sampleList P.dist Q) (fun ρ => ∑ ξ, wAll P.accProb (emptyCore : Core G Msg D) (fun _ => 0) ξ *
            ((earlyHitsL d P.T (Finset.univ : Finset (Fin 1))
              (toG (Finset.univ : Finset Msg).toList adv Q L (fun _ => none) ρ) ξ).choose j : ℝ≥0∞))
        ≤ expectedValue (sampleList P.dist Q)
            (fun _ => (Q.choose j : ℝ≥0∞) * ((2 - P.accProb) / (Fintype.card G : ℝ≥0∞)) ^ j) := by
          apply expectedValue_mono
          intro ρ
          simp_rw [wAll_empty_eq (G := G) (Msg := Msg) (D := D) P.accProb hp1 (fun _ => (0 : G))]
          exact perStream_le P.accProb hp0 hp1 d P.T _ Q (qb_toG _ adv Q L _ ρ) j
      _ = (Q.choose j : ℝ≥0∞) * ((2 - P.accProb) / (Fintype.card G : ℝ≥0∞)) ^ j := ev_const _ _

/-! ### 4. The `S = 2,899 B` instance -/

/-- **`S = 2,899 B` instance.** `G = ZMod 2^97` (counter mode `R_i = R₀ + i`, `d = 1`),
    `Msg = Message = Bytes 32`, `R₀` uniform, `p = P.accProb`, at most `Q ≤ 2^127` queries:
    `DetFMHyp` holds at `q = (2 − p)/2^97`, `q ≠ ⊤`, and `Q·q ≤ 2^31` (EXT-2's `Qq_le_design` for
    `p > 0`; direct for the degenerate `p = 0`). -/
theorem detFMHyp_2899 {D : Type} (P : Prm (ZMod (2 ^ 94)) D)
    (hline : ∀ r i, P.line r i = r + (i : ZMod (2 ^ 94)))
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 94)⁻¹)
    (adv : Adv (ZMod (2 ^ 94)) ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) :
    DetFMHyp P adv Q L ((2 - P.accProb) / 2 ^ 94) ∧ (2 - P.accProb) / 2 ^ 94 ≠ ⊤ ∧
      (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 94) ≤ 2 ^ 34 := by
  have hp1 : P.accProb ≤ 1 := accProb_le_one P
  have hpt : P.accProb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hcardN : Fintype.card (ZMod (2 ^ 94)) = 2 ^ 94 := ZMod.card _
  have hcard : (Fintype.card (ZMod (2 ^ 94)) : ℝ≥0∞) = 2 ^ 94 := by
    rw [hcardN, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · have h := detFMHyp_of_adaptiveEarlyHit P 1 (fun r i => by rw [hline, nsmul_one])
      (fun r => by rw [hr0, hcard]) adv Q L
    rwa [hcard] at h
  · exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.ofNat_ne_top tsub_le_self)
      (pow_ne_zero _ two_ne_zero)
  · have hD : (Q : ℝ) * ((2 - P.accProb.toReal) * ((Finset.univ : Finset (Fin 1)).card : ℝ) /
        (((1 : ℕ) : ℝ) * (Fintype.card (ZMod (2 ^ 94)) : ℝ))) ≤ 2 ^ 34 / ((1 : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le (show (0 : ℝ≥0∞) ≤ P.accProb from zero_le) with hp0 | hp0
      · -- degenerate `p = 0`: `Q·2/2^97 ≤ 2^31`
        have hQR : (Q : ℝ) ≤ 2 ^ 127 := by exact_mod_cast hQ
        rw [← hp0, ENNReal.toReal_zero, Finset.card_univ, Fintype.card_fin, hcardN]
        simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        calc (Q : ℝ) * ((2 - 0) * 1 / (1 * 2 ^ 94)) = Q * 2 / 2 ^ 94 := by ring
          _ ≤ 2 ^ 127 * 2 / 2 ^ 94 := by gcongr
          _ = 2 ^ 34 / 1 := by norm_num
      · have hQR : (Q : ℝ) ≤ 2 ^ 127 := by exact_mod_cast hQ
        have hp0R : 0 ≤ P.accProb.toReal := ENNReal.toReal_nonneg
        rw [Finset.card_univ, Fintype.card_fin, hcardN]
        simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        calc (Q : ℝ) * ((2 - P.accProb.toReal) * 1 / (1 * 2 ^ 94)) = Q * (2 - P.accProb.toReal) / 2 ^ 94 := by ring
          _ ≤ 2 ^ 127 * 2 / 2 ^ 94 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul hQR (by linarith) (by linarith [ENNReal.toReal_le_of_le_ofReal (by norm_num) (hp1.trans (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 1))]) (by positivity)
          _ = 2 ^ 34 / 1 := by norm_num
    have h1 := ENNReal.ofReal_le_ofReal hD
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_rate _ hp1, hcard,
      Nat.cast_one, div_one] at h1
    calc (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 94) ≤ ENNReal.ofReal (2 ^ 34) := h1
      _ = 2 ^ 34 := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **O1 closed for `S = 2,899 B`.** EXT-10's averaged max-form bound with its only early-hit
    hypothesis (`DetFMHyp`, `q ≠ ⊤`, `Q·q ≤ 2^31`) discharged by EXT-2 through `detFMHyp_2899`. -/
theorem ideal_secure_maxform_r97_avg_2899 {D : Type} (P : Prm (ZMod (2 ^ 94)) D)
    (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (hline : ∀ r i, P.line r i = r + (i : ZMod (2 ^ 94)))
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 94)⁻¹)
    (adv : Adv (ZMod (2 ^ 94)) ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) {cc B m₂ : ℝ≥0∞}
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (hMF : MaxFormHyp P covered L (2 ^ 34 + 2 ^ 22) cc B)
    (hC2 : Cov2Hyp P covered L (2 ^ 34 + 2 ^ 22) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    Pr[detBad covered | detGame P adv Q L] ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 94) + ((Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 94)) ^ 2) +
          θ⁻¹ * m₂) := by
  obtain ⟨hFM, hq, hQq⟩ := detFMHyp_2899 P hline hr0 adv Q L hQ
  exact ideal_secure_maxform_r97_avg P covered hmono adv Q L hoth hMF hFM hq hQq hC2 θ hθ0 hθt

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
