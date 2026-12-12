import ShrincsGolfCandidate.Match.J4Bill

/-!
# Task J4, Item 4: Vacuity of `J3.Rates` and a non-vacuous conditional survival certificate (`J4Cert.lean`)

1. **Double vacuity of `J3.Rates` and `J3.real_det_survival`**:
   - `fullFlag_rate_one` and `rates_allFlags_force_one`: `J3.Rates .allFlags B adv N h`
     forces `1 ≤ h` on every supported tape for **any** check event `B` (even `B = False`),
     independently of the fixed-key `Guess` obstruction, because `hqStep` exposes the
     hidden honest salt `s.core.mst m = .hidden r` in its state argument.
   - `rates_struck_force_one`: `J3.Rates mode struckChecks adv N h` forces `1 ≤ h` for
     **any** accounting mode `mode` (including `.tags`), by `J3.struck_rate_one`.
   - `real_det_survival_vacuous`: for every `Q ≥ 1`, any certificate accepted by
     `J3.real_det_survival` produces RHS identically equal to `1`.
2. **Non-vacuous conditional replacement (`PricedRates` + `conditional_survival_bill`)**:
   - `PricedRates` separates fixed-key `Output` (`TablePriced`) from key-averaged posterior
     `Guess + RepHit` (`pr` + `halfBadCharge`) and restricts the `hq` per-step hazard to
     covered tags (`Ycov`).
   - `conditional_survival_bill` proves the full survival bill for any `PricedRates`
     certificate.
   - `real_pricedRates` and `real_pricedRates_nontrivial` prove that the real scheme
     satisfies `PricedRates` with `gs = fr 1 (2^256)`, `rp = mRep`, `pr = basePrice`, and
     `h = survivalHazard = max cE Ycov - (fr 1 (2^256) + mRep)`, with strictly sub-unit per-step
     rate and strictly sub-unit one-query survival bound on every tape.
-/

namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (PEnv dK decPrm penv isKey_penv)
open S2769.Security (cE covL ofQ)
open J3 (Bound CheckEvent Draws tapes mean outputChecks outputHazard struckChecks
  struck_rate_one real_Ycov_lt_one tape_lengths struck_split)
open scoped ENNReal

/-! ### 1. Double vacuity of `J3.Rates` and `J3.real_det_survival` -/

section FullFlagObstruction

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- Every state-uniform per-step hazard bound on `J3.fullFlag` is forced to `1`:
because `hqStep` quantifies over all states `s`, setting `s.core.mst m0 = .hidden r0`
and `s.core.early.length = k0` (the least index `< e.length` with `Xk cov b e k0`,
or `e.length` if none exists) makes `¬ EarlyException cov b e s.core`, while querying
`(r0, m0)` deterministically pops an early digest and forces `EarlyException` (hence
`fullFlag = true`) with probability `1`. -/
theorem fullFlag_rate_one (P : Prm G D) (cov : List D → D → Prop) (b e : List D)
    (r0 : G) (m0 : Msg) (g0 : D) :
    ∃ (r : G) (m : Msg) (s : St G Msg D),
      Pr[fun p => J3.fullFlag cov b e s p.2 = true | hqStep P r m s] = 1 := by
  classical
  have ⟨k0, hk0_le, hk0_prev, hk0_end⟩ :
      ∃ k0 ≤ e.length, (∀ k < k0, ¬ Xk cov b e k) ∧ (k0 = e.length ∨ Xk cov b e k0) := by
    by_cases h : ∃ k < e.length, Xk cov b e k
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun k hk hx => ?_, .inr (Nat.find_spec h).2⟩
      exact Nat.find_min h hk ⟨hk.trans (Nat.find_spec h).1, hx⟩
    · exact ⟨e.length, le_rfl, fun k hk hx => h ⟨k, hk, hx⟩, .inl rfl⟩
  let c : Core G Msg D :=
    { emptyCore with
      mst := Function.update emptyCore.mst m0 (.hidden r0)
      early := List.replicate k0 (r0, m0, g0) }
  let s : St G Msg D := ⟨c, b, e⟩
  refine ⟨r0, m0, s, ?_⟩
  have hmst : c.mst m0 = .hidden r0 := by simp [c]
  have hpre : hqPre P r0 m0 c = pure (.early r0 c) := by
    unfold hqPre touch
    rw [hmst]
    simp [hqLookup, hmst]
  have hstep : hqStep P r0 m0 s =
      popOr P.dist e >>= fun p => pure (some p.1, ⟨earlyUpd m0 r0 p.1 c, b, p.2⟩) := by
    unfold hqStep
    change hqPre P r0 m0 c >>= _ = _
    rw [hpre, pure_bind]
  have hnot : ¬ J3.EarlyException cov b e s.core := by
    rintro (hov | ⟨k, hk, hxk⟩)
    · have hlen : c.early.length = k0 := List.length_replicate
      change e.length < c.early.length at hov
      omega
    · have hlen : c.early.length = k0 := List.length_replicate
      change k < c.early.length at hk
      exact hk0_prev k (hlen ▸ hk) hxk
  rw [hstep, probEvent_eq_one_iff]
  refine ⟨?_, ?_⟩
  · cases e <;> simp [popOr]
  · intro p hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    have hlen : (earlyUpd m0 r0 q.1 c).early.length = k0 + 1 := by
      simp [earlyUpd, c]
    have hex : J3.EarlyException cov b e (earlyUpd m0 r0 q.1 c) := by
      rcases hk0_end with rfl | hxk
      · exact .inl (by omega)
      · exact .inr ⟨k0, by omega, hxk⟩
    simp [J3.fullFlag, hnot, hex]

end FullFlagObstruction

/-- Independent of the fixed-key `Guess` obstruction, `J3.Rates .allFlags` forces `1 ≤ h`
on every supported tape for **any** check event `B` (even `B = fun _ _ _ => False`). -/
theorem rates_allFlags_force_one (B : CheckEvent) (adv : Adversary Sizes69) (N : ℕ) (h : Bound)
    (rate : J3.Rates .allFlags B adv N h) :
    ∀ w raw z, z ∈ support (tapes adv w raw N) → 1 ≤ h w raw z.base z.early := by
  intro w raw z hz
  have hlen : 0 < z.base.length := by
    rw [(tape_lengths hz).1]; decide
  cases hb : z.base with
  | nil => simp [hb] at hlen
  | cons g0 gs =>
    obtain ⟨r, m, s, h1⟩ :=
      fullFlag_rate_one (decPrm (dK w raw)) covL (g0 :: gs) z.early (0 : Salt) (0 : Message) g0
    have hhq := (rate w raw z hz).2 r m s
    rw [hb] at hhq
    exact h1.ge.trans hhq

/-- For **any** accounting mode (including `.tags`), `J3.Rates mode struckChecks` forces
`1 ≤ h` on every supported tape via the fixed-key `Guess` obstruction `J3.struck_rate_one`. -/
theorem rates_struck_force_one (mode : J3.Accounting) (adv : Adversary Sizes69) (N : ℕ) (h : Bound)
    (rate : J3.Rates mode struckChecks adv N h) :
    ∀ w raw z, z ∈ support (tapes adv w raw N) → 1 ≤ h w raw z.base z.early := by
  intro w raw z hz
  exact struck_rate_one w raw (rate w raw z hz).1

private theorem mean_survival_eq_one (adv : Adversary Sizes69) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (h : Bound) (hge : ∀ w raw z, z ∈ support (tapes adv w raw N) → 1 ≤ h w raw z.base z.early) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 := by
  have hpt : ∀ w raw z, z ∈ support (tapes adv w raw N) →
      1 - (1 - h w raw z.base z.early) ^ Q = (1 : ℝ≥0∞) := by
    intro w raw z hz
    have hsub : 1 - h w raw z.base z.early = 0 := tsub_eq_zero_of_le (hge w raw z hz)
    have hpow : (0 : ℝ≥0∞) ^ Q = 0 := zero_pow (by omega)
    rw [hsub, hpow, tsub_zero]
  have h1 : ∀ w raw, expectedValue (tapes adv w raw N)
      (fun z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 := fun w raw =>
    le_antisymm
      ((expectedValue_mono_of_support (h := fun _ => (1 : ℝ≥0∞))
          fun z hz => (hpt w raw z hz).le).trans (by rw [ev_const]))
      ((by rw [ev_const] : (1 : ℝ≥0∞) ≤ expectedValue (tapes adv w raw N) (fun _ => 1)).trans
        (expectedValue_mono_of_support fun z hz => (hpt w raw z hz).ge))
  unfold mean
  simp only [h1, ev_const]

/-- Any `J3.Rates .allFlags B` certificate (for any `B`) yields survival RHS identically `1`
for every `Q ≥ 1`. -/
theorem rates_allFlags_rhs_eq_one (B : CheckEvent) (adv : Adversary Sizes69) {Q : ℕ} (hQ : 1 ≤ Q)
    (N : ℕ) (h : Bound) (rate : J3.Rates .allFlags B adv N h) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 :=
  mean_survival_eq_one adv hQ N h (rates_allFlags_force_one B adv N h rate)

/-- Any `J3.Rates mode struckChecks` certificate (for any `mode`) yields survival RHS
identically `1` for every `Q ≥ 1`. -/
theorem rates_struck_rhs_eq_one (mode : J3.Accounting) (adv : Adversary Sizes69) {Q : ℕ}
    (hQ : 1 ≤ Q) (N : ℕ) (h : Bound) (rate : J3.Rates mode struckChecks adv N h) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 :=
  mean_survival_eq_one adv hQ N h (rates_struck_force_one mode adv N h rate)

/-- `J3.real_det_survival` is vacuous for every `Q ≥ 1`: its hypothesis forces the RHS
bound to equal `1` (by either `rates_allFlags_force_one` or `rates_struck_force_one`). -/
theorem real_det_survival_vacuous (adv : Adversary Sizes69) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (h : Bound) (rate : J3.Rates .allFlags struckChecks adv N h) :
    (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early) ^ Q) = 1 :=
  rates_allFlags_rhs_eq_one struckChecks adv hQ N h rate

/-! ### 2. Non-vacuous conditional survival certificate (`PricedRates`) -/

/-- Non-vacuous replacement for `J3.Rates .allFlags struckChecks`.
Fixes both obstructions simultaneously:
- splits fixed-key `Output` (bounded per fresh table query via `TablePriced`) from
  key-averaged posterior `Guess + RepHit` (bounded in `rem` via `pr` + `halfBadCharge`);
- restricts the per-step `hq` hazard to covered `tag3` answers (`Ycov`), carrying
  `EarlyException` through the averaged early-tail bound instead of state-uniform `fullFlag`. -/
structure PricedRates (adv : Adversary Sizes69) (N : ℕ)
    (gs rp : ℝ≥0∞) (pr : Plant → Query → ℝ≥0∞) (h : Bound) : Prop where
  gs_ne_top : gs ≠ ⊤
  rp_ne_top : rp ≠ ⊤
  pr_seen : ∀ sd sw w0 w q, Seen sd sw w0 w → pr w q = pr w0 q
  pr_guess : ∀ sd sw w0 q, SkipOk sw → SignedConsistent sd sw →
    Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] + repCost q ≤ pr w0 q + halfBadCharge sd
  pr_ne_top : ∀ w q, pr w q ≠ ⊤
  h_ne_top : ∀ w raw z, z ∈ support (tapes adv w raw N) → h w raw z.base z.early ≠ ⊤
  table_priced : ∀ w raw z, z ∈ support (tapes adv w raw N) →
    TablePriced w raw (outputChecks w raw) (pr w) (gs + rp) (h w raw z.base z.early)
  hq_tag : ∀ w raw z, z ∈ support (tapes adv w raw N) →
    Ycov (decPrm (dK w raw)) covL (z.base ++ z.early) ≤ (gs + rp) + h w raw z.base z.early

/-- **Item 4 (non-vacuous conditional survival bill)**: for any rate certificate
`cert : PricedRates adv EARLY_CAPM gs rp pr h` and `Q ≤ 2^127`, the full union
`Struck ∨ HWin` satisfies the priced survival bill with the repeat allowance `(Q : ℝ≥0∞) * rp`
and explicit residual bounds. -/
theorem conditional_survival_bill (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (gs rp : ℝ≥0∞) (pr : Plant → Query → ℝ≥0∞) (h : Bound)
    (cert : PricedRates adv EARLY_CAPM gs rp pr h) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv EARLY_CAPM fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * rp +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) + ofQ (1 / 2 ^ 366)) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core outputChecks (by simp [outputChecks]) pr adv Q
    EARLY_CAPM (gs + rp) h (ENNReal.add_ne_top.2 ⟨cert.gs_ne_top, cert.rp_ne_top⟩)
    cert.h_ne_top cert.table_priced cert.hq_tag
  have hmean : (mean adv EARLY_CAPM fun w raw z =>
        (gs + rp) * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) =
      (mean adv EARLY_CAPM fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * rp := by
    rw [← mean_add_const]
    unfold mean; congr 1; funext w; congr 1; funext raw; congr 1; funext z
    ring
  rw [hmean] at hcore
  have hguess : Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    let sc : Plant → List GoodDigest → Query → ℝ≥0∞ := fun w sd q => pr w q + halfBadCharge sd
    have hb := guessOrRepeat_le_bill sc
      (fun sd sw w0 w _ q hs => by dsimp only [sc]; rw [cert.pr_seen sd sw w0 w q hs])
      (fun sd sw w0 q hk hc => cert.pr_guess sd sw w0 q hk hc)
      (fun w sd q => ENNReal.add_ne_top.2 ⟨cert.pr_ne_top w q, halfBadCharge_ne_top sd⟩)
      adv Q
    refine hb.trans (le_of_eq ?_)
    rw [← expectedValue_add]
    congr 1; funext x
    unfold gBill
    dsimp only [sc]
    induction x.2.2.checks with
    | nil => simp
    | cons ch l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsplit : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    have h0 : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        Pr[fun x => outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
        Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
      refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
      rcases hx with hs | hh
      · exact ((struck_split _ _ _).1 hs).imp_left Or.inl
      · exact .inl (.inr hh)
    refine h0.trans ((add_le_add le_rfl hguess).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  exact hsplit.trans (add_le_add
    (hcore.trans (add_le_add le_rfl (earlyMean_le_explicit adv Q hQ D (fun e => e.A adv))))
    ((halfBad_surcharge_le_penv hQ hD).trans (add_le_add (halfCost_mean_le_explicit adv Q D) le_rfl)))

/-- The real game satisfies `PricedRates` with `gs = fr 1 (2^256)`, `rp = mRep`,
`pr = basePrice` (`baseGuess + repCost`), and `h = survivalHazard = max cE Ycov - (fr 1 (2^256) + mRep)`. -/
theorem real_pricedRates (adv : Adversary Sizes69) (N : ℕ) :
    PricedRates adv N (fr 1 (2 ^ 256)) mRep basePrice survivalHazard where
  gs_ne_top := fr256_ne_top
  rp_ne_top := mRep_ne_top
  pr_seen := fun _ _ _ _ q hs => basePrice_seen hs q
  pr_guess := fun _ _ _ q hk hc => guessProb_add_repCost_le hk hc q
  pr_ne_top := basePrice_ne_top
  h_ne_top := fun w raw z _ => survivalHazard_ne_top w raw z.base z.early
  table_priced := fun w raw z _ =>
    real_tablePriced w raw (by rw [repFloor_add_survivalHazard]; exact le_max_left _ _)
  hq_tag := fun w raw z _ => by change _ ≤ repFloor + _; rw [repFloor_add_survivalHazard]; exact le_max_right _ _

/-- Non-triviality witness for `real_pricedRates`: on every tape, both the total per-step
rate `(1/2^256 + mRep) + h` and the survival hazard `h` are strictly below `1`, and the 1-query
survival + repeat mean is strictly below `1` (in sharp contrast to `real_det_survival_vacuous`). -/
theorem real_pricedRates_nontrivial (adv : Adversary Sizes69) (N : ℕ) :
    (∀ w raw b e, (fr 1 (2 ^ 256) + mRep) + survivalHazard w raw b e < 1 ∧ survivalHazard w raw b e < 1) ∧
    (mean adv N fun w raw z =>
      fr 1 (2 ^ 256) * ((1 : ℕ) : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ 1)) +
      ((1 : ℕ) : ℝ≥0∞) * mRep < 1 := by
  refine ⟨fun w raw b e => ⟨?_, survivalHazard_lt_one w raw b e⟩, ?_⟩
  · change repFloor + _ < 1
    rw [repFloor_add_survivalHazard]; exact outputHazard_lt_one w raw b e
  · rw [← mean_add_const]
    have hbound : ∀ w raw b e,
        fr 1 (2 ^ 256) * ((1 : ℕ) : ℝ≥0∞) + (1 - (1 - survivalHazard w raw b e) ^ 1) +
            ((1 : ℕ) : ℝ≥0∞) * mRep ≤
          max cE (ofQ Match2769.acc) := by
      intro w raw b e
      rw [Nat.cast_one, mul_one, one_mul, pow_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (survivalHazard_lt_one w raw b e).le]
      have hsum : fr 1 (2 ^ 256) + survivalHazard w raw b e + mRep = outputHazard w raw b e := by
        rw [add_right_comm]; exact repFloor_add_survivalHazard w raw b e
      rw [hsum]
      unfold outputHazard
      refine max_le_max le_rfl ?_
      let env : PEnv := ⟨w, raw, fun _ => 0, fun _ => 0, fun _ => 0⟩
      have hY := S2769.Cen.Ycov_le (isKey_penv env) (b ++ e)
      have hcov : cov env.P covL (b ++ e) ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
      exact hY.trans (mul_le_of_le_one_right (by simp) hcov)
    have hlt : max cE (ofQ Match2769.acc) < 1 := by
      refine max_lt cE_lt_one ?_
      have hacc : Match2769.acc < 1 := by decide +kernel
      change ENNReal.ofReal ((Match2769.acc : ℚ) : ℝ) < 1
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast hacc)
    refine lt_of_le_of_lt ?_ hlt
    unfold mean
    exact SpikeJ.ev_le_const _ fun w => SpikeJ.ev_le_const _ fun raw =>
      SpikeJ.ev_le_const _ fun z => hbound w raw z.base z.early

end ShrincsGolfCandidate.J4
