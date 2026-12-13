import ShrincsGolfCandidate.Match.J3Outputs
import ShrincsGolfCandidate.Match.RedPkJBill

/-!
# Task J4, Item 1: Bounding R2 (the early-exception residual) (`J4Early.lean`)

Bounds `J3.residualMean .tags B adv Q N D` using the existing early-hit machinery
(`EarlyFresh2899`, `EarlyTailBridge2899`, `DetFMSalt`, `CodeWCovFire`, `CodeWCovTail`).
-/

namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (PEnv dK decPrm penv SF cb failLaw_penv isKey_penv failsOf)
open S2795.Security.Proj (TS)
open S2795.Budgets (extend tableDraw)
open S2769.Security (covL covL_mono ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono tableFacts fireFact numbers)
open KeyW.Security (thE ofQ_pow ofQ_pow_inv twoTier_avg alive_tail)
open J3 (Bound CheckEvent Draws tapes mean runMarks realPlayer residualMean EarlyException marked)
open scoped BigOperators ENNReal

section GenericEarly

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- For any R97 adversary `adv`, the tape-averaged probability of `EarlyException` in `run`
is bounded by the detached-game overflow tail plus the AM-GM early-hit / coverage-second-moment
terms, for every `0 < θ < ∞`. -/
theorem earlyException_run_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2)) := by
  classical
  have hJ := detGame_eq_blind P adv Q L N
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s; rw [expectedValue_pure]
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := fun F => by
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext s; rw [expectedValue_pure]
  rw [hPr (fun c => N < c.early.length), hEv]
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)] ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    have hel : e.length = N := sampleList_length_of_mem P.dist N e he
    let Bv : St G Msg D → Prop := fun s => N < s.core.early.length
    let Cv : St G Msg D → Prop := fun s => ∃ k, k < N ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), EarlyException covered b e s.core → Bv s ∨ Cv s := by
      intro s _ hex
      rcases hex with hov | ⟨k, hk, hX⟩
      · exact .inl (by rwa [hel] at hov)
      · by_cases hK : s.core.early.length ≤ N
        · refine .inr ⟨k, lt_of_lt_of_le hk hK, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
        · exact .inl (Nat.lt_of_not_le hK)
    calc Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)]
        ≤ Pr[fun s => Bv s ∨ Cv s | run P adv Q L (initSt b e)] := probEvent_mono hincl
      _ ≤ Pr[Bv | run P adv Q L (initSt b e)] + Pr[Cv | run P adv Q L (initSt b e)] :=
            probEvent_or_le _ _ _
      _ ≤ F b e := by
            refine add_le_add le_rfl ?_
            calc Pr[Cv | run P adv Q L (initSt b e)]
                ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
                    run P adv Q L (initSt b e)] :=
                  probEvent_exists_range_le' _
                    (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
              _ ≤ ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k) := by
                  apply Finset.sum_le_sum; intro k _
                  by_cases hX : XkT covered L (b ++ e) k
                  · rw [ind_of hX, mul_one]; exact probEvent_mono fun s _ h => h.1
                  · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
                    intro s _ h; exact hX h.2
  have hstep : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) :=
    expectedValue_mono_of_support fun b hb => expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  have hsplit : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (sampleList P.dist N) (fun e => F b e) =
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (sampleList P.dist N) (fun e =>
          ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)) := fun b =>
      expectedValue_add ..
    simp_rw [e1]
    rw [expectedValue_add]
    congr 1
    simp_rw [expectedValue_finset_sum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ev_cat2 P L N (fun b e => fK P adv Q L k b e * ind (XkT covered L (b ++ e) k))]
    apply expectedValue_congr_of_support; intro t _
    rw [List.take_append_drop]
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k))
      ≤ ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) :=
        Finset.sum_le_sum fun k hk => ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
    _ = expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
          (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e))) := by
        rw [ev_cat2 P L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)),
          ← expectedValue_finset_sum']
        apply expectedValue_congr_of_support; intro t _
        rw [Finset.sum_mul, List.take_append_drop]
    _ ≤ expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
          θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
            θ⁻¹ * cov P covered (b ++ e) ^ 2)) := by
        refine expectedValue_mono _ fun b => expectedValue_mono _ fun e => ?_
        calc (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)
            ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞)) *
                cov P covered (b ++ e) := mul_le_mul' (sum_fK_le P adv Q L N b e) le_rfl
          _ = expectedValue (run P adv Q L (initSt b e))
                (fun s => (s.core.early.length : ℝ≥0∞) * cov P covered (b ++ e)) :=
              (expectedValue_mul_const _ _ _).symm
          _ ≤ expectedValue (run P adv Q L (initSt b e))
                (fun s => θ * (s.core.early.length : ℝ≥0∞) ^ 2 + θ⁻¹ * cov P covered (b ++ e) ^ 2) :=
              expectedValue_mono _ fun x => mul_le_amgm _ _ θ hθ0 hθt
          _ = _ := by rw [expectedValue_add, ev_const_mul, ev_const]
    _ = _ := by
        rw [show (fun b => expectedValue (sampleList P.dist N) (fun e =>
              θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                θ⁻¹ * cov P covered (b ++ e) ^ 2)) =
            (fun b => θ * expectedValue (sampleList P.dist N) (fun e =>
              expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2)) +
              θ⁻¹ * expectedValue (sampleList P.dist N) (fun e => cov P covered (b ++ e) ^ 2)) by
            funext b; rw [expectedValue_add, ev_const_mul, ev_const_mul]]
        rw [expectedValue_add, ev_const_mul, ev_const_mul,
          ev_cat P L N (fun t => cov P covered t ^ 2)]

/-- Same bound expressed directly on `runO` (forgetting the `other`-step counter via `runO_fst`). -/
theorem earlyException_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (runO P adv Q L (initSt b e)) (fun p => ind (EarlyException covered b e p.1.core)))) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2)) := by
  have eq : ∀ b e, expectedValue (runO P adv Q L (initSt b e)) (fun p => ind (EarlyException covered b e p.1.core)) =
      Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)] := fun b e => by
    rw [probEvent_eq_ev_ind, ← runO_fst P adv Q L (initSt b e), expectedValue_bind]
    simp only [expectedValue_pure]
  simp_rw [eq]
  exact earlyException_run_le_avg P covered hmono adv Q L N θ hθ0 hθt

end GenericEarly

/-! ### Transporting J3's `residualMean` to `penv` via `ev_swap` -/

/-- The R97 adversary carried by `J3.residualMean` in environment `e`. -/
noncomputable abbrev markedEnv (B : CheckEvent) (adv : Adversary Sizes69) (Q : ℕ) (e : PEnv) :
    Adv Salt Message GoodDigest :=
  marked e.g (realPlayer B adv e.w e.raw e.fib e.tp) Q

/-- Swap `tableDraw D` past the tapes so `residualMean .tags` becomes a `penv D adv` average
of the tape-averaged `EarlyException` probability for `markedEnv`. -/
theorem residualMean_eq_penv (B : CheckEvent) (adv : Adversary Sizes69) (Q N : ℕ) (D : Finset Query) :
    residualMean .tags B adv Q N D =
      expectedValue (penv D adv) (fun e =>
        expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
          expectedValue (sampleList e.P.dist N) (fun er =>
            expectedValue (runO e.P (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME (initSt b er))
              (fun p => ind (EarlyException covL b er p.1.core))))) := by
  unfold residualMean mean penv
  simp only [expectedValue_bind, expectedValue_pure, PEnv.P, markedEnv, J3.Accounting.residual]
  congr 1; funext w; congr 1; funext raw
  rw [ev_swap (tapes adv w raw N) (tableDraw D)]
  congr 1; funext t
  unfold tapes
  simp only [expectedValue_bind, expectedValue_pure, runMarks]

/-- R2 bounded in the `penv` detached-game / AM-GM form, for any cap `N` and weight `0 < θ < ∞`. -/
theorem residualMean_le_avg (B : CheckEvent) (adv : Adversary Sizes69) (Q N : ℕ) (D : Finset Query)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    residualMean .tags B adv Q N D ≤
      expectedValue (penv D adv) (fun e =>
        Pr[fun c => N < c.early.length | Bgs4.Ext2899.R97.detGame e.P (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME] +
        (θ * expectedValue (Bgs4.Ext2899.R97.detGame e.P (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (sampleList e.P.dist (ShrincsGolf.LIFETIME + N)) (fun t => cov e.P covL t ^ 2))) := by
  rw [residualMean_eq_penv]
  exact expectedValue_mono _ fun e =>
    earlyException_le_avg e.P covL covL_mono (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME N θ hθ0 hθt

/-! ### Explicit rational bound at `N = EARLY_CAPM`, `Q ≤ 2 ^ 127` -/

/-- Exact early-hit portion of `CodeWCovClose.betaQ` for a strong key (everything in `betaQ`
except `Q * Btot`). -/
def earlyStrong (Q : ℕ) : ℚ :=
  1 / 2 ^ 367 +
    (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
      2 ^ thE Q * KeyW.Cross.m2C)

theorem earlyStrong_nonneg (Q : ℕ) : 0 ≤ earlyStrong Q := by
  have hm := numbers.2.2.1
  unfold earlyStrong; positivity

/-- Per-key explicit bound on the tape-averaged `EarlyException` probability for any R97
adversary `A`, given a `Cov2Hyp` certificate `m`. -/
theorem earlyKey_le {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : S2769.Security.IsKey S P)
    (A : Adv Salt Message GoodDigest) {Q : ℕ} (hQ : Q ≤ 2 ^ 127)
    {m : ℚ} (hm : 0 ≤ m) (hC2 : Cov2Hyp P covL ShrincsGolf.LIFETIME EARLY_CAPM (ofQ m)) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist EARLY_CAPM) (fun e =>
        Pr[fun s => EarlyException covL b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      ofQ (1 / 2 ^ 367 +
        (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
          2 ^ thE Q * m)) := by
  obtain ⟨hFM, hqt, hqle, hQq⟩ := DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q ShrincsGolf.LIFETIME hQ
  replace hqle : _ ≤ ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ := hqle
  have hθ0 : ((2 : ℝ≥0∞) ^ thE Q)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have hθt : ((2 : ℝ≥0∞) ^ thE Q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  refine (earlyException_run_le_avg P covL covL_mono A Q ShrincsGolf.LIFETIME EARLY_CAPM _ hθ0 hθt).trans ?_
  have htail := DetFMSalt.tail_cap_le_salt hFM hqt hQq
  have hsq := ev_sq_le_of_FM hFM
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  rw [ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul (by positivity) (Q * (1 / 2 ^ SALT_Q)),
    ofQ_mul hQ0, ofQ_mul (by positivity) m, ofQ_nat, ofQ_pow, ofQ_pow_inv SALT_Q, ofQ_pow_inv (thE Q),
    inv_inv, ← sq]
  have he : ENNReal.ofReal (Real.exp (-255)) ≤ ofQ (1 / 2 ^ 367) := by
    unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le
  refine add_le_add (htail.trans he) (add_le_add ?_ (mul_le_mul' le_rfl hC2))
  refine mul_le_mul' le_rfl (hsq.trans (add_le_add (mul_le_mul' le_rfl hqle) ?_))
  exact pow_le_pow_left' (mul_le_mul' le_rfl hqle) 2

/-- Explicit `penv`-averaged bound on `EarlyException` for ANY environment-indexed R97
adversary family `A`, at `N = EARLY_CAPM` and `Q ≤ 2 ^ 127`. Completely independent of `D` and `A`. -/
theorem earlyMean_le_explicit (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (D : Finset Query) (A : PEnv → Adv Salt Message GoodDigest) :
    expectedValue (penv D adv) (fun e =>
      expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
        expectedValue (sampleList e.P.dist EARLY_CAPM) (fun er =>
          Pr[fun s => EarlyException covL b er s.core | run e.P (A e) Q ShrincsGolf.LIFETIME (initSt b er)]))) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160) := by
  obtain ⟨hts, htw⟩ := alive_tail (penv D adv) (fun e => failsOf (wordsOf e.w.sr e.raw)) (failLaw_penv D adv)
  have h5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  have hweak_le : ofQ (1 / 2 ^ 367 +
      (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
        2 ^ thE Q * (5 * KeyW.Cross.m2C))) ≤ 5 * ofQ (earlyStrong Q) := by
    rw [h5, ← ofQ_mul (by norm_num)]
    apply ofQ_mono
    have hm := numbers.2.2.1
    have h1 : (0 : ℚ) ≤ 1 / 2 ^ 367 := by positivity
    have h2 : (0 : ℚ) ≤ 1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) := by positivity
    unfold earlyStrong
    generalize (1 / 2 ^ 367 : ℚ) = e1 at h1 ⊢
    generalize (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) : ℚ) = e2 at h2 ⊢
    generalize (2 ^ thE Q : ℚ) = z
    linarith
  have havg := twoTier_avg (penv D adv)
    (fun e => expectedValue (sampleList e.P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList e.P.dist EARLY_CAPM) (fun er =>
        Pr[fun s => EarlyException covL b er s.core | run e.P (A e) Q ShrincsGolf.LIFETIME (initSt b er)])))
    (fun e => KeyW.wgt (KeyW.Security.alive (failsOf (wordsOf e.w.sr e.raw))))
    (β := ofQ (earlyStrong Q)) (k := 5) (b := 1)
    (fun e hM => earlyKey_le (isKey_penv e) (A e) hQ numbers.2.2.1
      (KeyW.Cross.strong_second_cross tableFacts fireFact _ e.P (isKey_penv e) hM))
    (fun e hW => (earlyKey_le (isKey_penv e) (A e) hQ (by have := numbers.2.2.1; positivity)
      (KeyW.Cross.weak_facts_cross tableFacts fireFact _ e.P (isKey_penv e) hW).2).trans hweak_le)
    (fun e => SpikeJ.ev_le_const _ fun _ => SpikeJ.ev_le_const _ fun _ => probEvent_le_one)
    hts htw
  simpa only [one_mul] using havg

/-- **Item 1 (R2 closed)**: explicit, hypothesis-free bound on J3's `residualMean .tags B adv Q EARLY_CAPM D`
for any check event `B`, adversary `adv`, domain `D`, and `Q ≤ 2 ^ 127`. -/
theorem residualMean_le_explicit (B : CheckEvent) (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (D : Finset Query) :
    residualMean .tags B adv Q EARLY_CAPM D ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160) := by
  rw [residualMean_eq_penv]
  have eq : ∀ (e : PEnv) b er,
      expectedValue (runO e.P (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME (initSt b er))
        (fun p => ind (EarlyException covL b er p.1.core)) =
      Pr[fun s => EarlyException covL b er s.core | run e.P (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME (initSt b er)] :=
    fun e b er => by
      rw [probEvent_eq_ev_ind, ← runO_fst e.P (markedEnv B adv Q e) Q ShrincsGolf.LIFETIME (initSt b er), expectedValue_bind]
      simp only [expectedValue_pure]
  simp_rw [eq]
  exact earlyMean_le_explicit adv Q hQ D (markedEnv B adv Q)

end ShrincsGolfCandidate.J4
