import ShrincsGolfCandidate.Match.J4Early
import ShrincsGolfCandidate.Match.WinClose
import ShrincsGolfCandidate.Match.J9Data92

/-!
# Task J7, Part 1: Cap-parameterized early-exception bound (`J7Early.lean`)

Generalizes `J4.earlyStrong`, `J4.earlyKey_le`, and `J4.earlyMean_le_explicit` from the fixed
global cap `EARLY_CAPM` to an arbitrary cap `cap : ℕ`:
1. **Coverage second-moment monotonicity (`cov2Hyp_mono`)**: since `covL` is monotone under
   appending digests (`covL_mono`), `Cov2Hyp P covL L N₂ m` implies `Cov2Hyp P covL L N₁ m` for
   all `N₁ ≤ N₂`. Combining with `KeyW.Cross.strong_second_cross` and `weak_facts_cross` gives
   `Cov2Hyp` with `KeyW.Cross.m2C` (and `5 * m2C`) for every `cap ≤ EARLY_CAPM`, with trivial
   sound fallback `1` when `cap > EARLY_CAPM` (`m2Cap`).
2. **Arbitrary-cap Chernoff tail (`earlyTailCap`)**: replaces `DetFMSalt.tail_cap_le_salt`
   (which hardcodes `EARLY_CAPM` and `w = 1/2048`) by the exact `EarlyTail.tail_le_of_FM`
   infimum over `w : ℝ≥0`, with discharge lemmas `earlyTailCap_le_of_w` (matching
   `WinClose.cap_ratio_le_w`) and `earlyTailCap_earlyCapM_le` (recovering `1 / 2 ^ 367` at
   `cap = EARLY_CAPM`).
3. **Arbitrary-weight AM-GM (`earlyAmgmCap`)**: replaces the fixed `θ = (2 ^ thE Q)⁻¹` by the
   infimum over `θ ∈ (0, ∞)` using the certified moment `m2Cap92`, with discharge lemmas `earlyAmgmCap_le_of_th` (for per-window
   rational `th > 0`) and `earlyAmgmCap_le_thE` (recovering `thE Q`).
4. **`earlyStrongCap cap Q := earlyTailCap cap Q + earlyAmgmCap cap Q`** and `earlyMean_le_cap`:
   bounds the `penv`-averaged `EarlyException` probability for any `cap : ℕ` and `Q ≤ 2 ^ 127`,
   while satisfying `earlyStrongCap EARLY_CAPM Q ≤ ofQ (J4.earlyStrong Q)`.
-/

namespace ShrincsGolfCandidate.J7

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (covL covL_mono ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono tableFacts fireFact numbers)
open KeyW.Security (thE ofQ_pow ofQ_pow_inv twoTier_avg alive_tail cap_ratio_le_w)
open J3 (EarlyException)
open J4 (earlyException_run_le_avg earlyStrong)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Monotonicity and fallback for `Cov2Hyp` -/

theorem cov_mono {G D : Type} (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {l1 l2 : List D} (hsub : ∀ y ∈ l1, y ∈ l2) :
    cov P covered l1 ≤ cov P covered l2 := by
  unfold cov
  refine expectedValue_mono _ fun g => ?_
  by_cases h : covered l1 g
  · rw [ind_of h, ind_of (hmono l1 l2 g hsub h)]
  · rw [ind_of_not h]; exact bot_le

/-- `Cov2Hyp` is monotone in the early-cap length `N`: any bound at `N₂` holds at every `N₁ ≤ N₂`. -/
theorem cov2Hyp_mono {G D : Type} [DecidableEq G] (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {L N1 N2 : ℕ} (hN : N1 ≤ N2) {m : ℝ≥0∞}
    (hC2 : Cov2Hyp P covered L N2 m) :
    Cov2Hyp P covered L N1 m := by
  unfold Cov2Hyp at hC2 ⊢
  have hlen : L + N2 = (L + N1) + (N2 - N1) := by omega
  rw [hlen, ← ev_cat P (L + N1) (N2 - N1) (fun t => cov P covered t ^ 2)] at hC2
  refine le_trans ?_ hC2
  refine expectedValue_mono _ fun t1 => ?_
  rw [← ev_const (sampleList P.dist (N2 - N1)) (cov P covered t1 ^ 2)]
  refine expectedValue_mono _ fun t2 => ?_
  exact pow_le_pow_left' (cov_mono P covered hmono fun y hy => List.mem_append_left t2 hy) 2

/-- Universal trivial `Cov2Hyp` bound `1` valid for any tape length. -/
theorem cov2Hyp_one {G D : Type} (P : Prm G D) (covered : List D → D → Prop) (L N : ℕ) :
    Cov2Hyp P covered L N 1 := by
  unfold Cov2Hyp
  have h1 : ∀ t : List D, cov P covered t ^ 2 ≤ (1 : ℝ≥0∞) := fun t => by
    have hc : cov P covered t ≤ 1 := by
      unfold cov
      exact (expectedValue_mono _ fun _ => ind_le_one _).trans_eq (ev_const _ 1)
    calc cov P covered t ^ 2 ≤ (1 : ℝ≥0∞) ^ 2 := pow_le_pow_left' hc 2
      _ = 1 := one_pow 2
  exact (expectedValue_mono _ h1).trans_eq (ev_const _ 1)

/-- Second-moment coverage bound at cap `cap`: uses `KeyW.Cross.m2C` for every `cap ≤ EARLY_CAPM`
(via `cov2Hyp_mono`) and falls back soundly to `1` for `cap > EARLY_CAPM`. -/
def m2Cap (cap : ℕ) : ℚ :=
  if cap ≤ EARLY_CAPM then KeyW.Cross.m2C else 1

theorem m2Cap_nonneg (cap : ℕ) : 0 ≤ m2Cap cap := by
  unfold m2Cap
  split_ifs
  · exact numbers.2.2.1
  · norm_num

theorem m2Cap_of_le {cap : ℕ} (h : cap ≤ EARLY_CAPM) : m2Cap cap = KeyW.Cross.m2C :=
  if_pos h

theorem strong_cov2Hyp_cap {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hM : KeyW.Sheet.Zm ≤ KeyW.wgt S) (cap : ℕ) :
    Cov2Hyp P covL ShrincsGolf.LIFETIME cap (ofQ (m2Cap cap)) := by
  unfold m2Cap
  split_ifs with h
  · exact cov2Hyp_mono P covL covL_mono h
      (KeyW.Cross.strong_second_cross tableFacts fireFact S P hP hM)
  · rw [show ofQ (1 : ℚ) = 1 by unfold ofQ; simp]
    exact cov2Hyp_one P covL ShrincsGolf.LIFETIME cap

theorem weak_cov2Hyp_cap {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hW : KeyW.Sheet.Zw ≤ KeyW.wgt S) (cap : ℕ) :
    Cov2Hyp P covL ShrincsGolf.LIFETIME cap (5 * ofQ (m2Cap cap)) := by
  have h5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  unfold m2Cap
  split_ifs with h
  · rw [h5, ← ofQ_mul (by norm_num)]
    exact cov2Hyp_mono P covL covL_mono h
      (KeyW.Cross.weak_facts_cross tableFacts fireFact S P hP hW).2
  · rw [show ofQ (1 : ℚ) = 1 by unfold ofQ; simp, mul_one]
    exact (cov2Hyp_one P covL ShrincsGolf.LIFETIME cap).trans (by norm_num)

/-- Use a certified moment at exactly the selected cap, with the original
monotonicity bound for every cap outside the table. -/
def m2Cap92 (cap : ℕ) : ℚ :=
  match Match92.lookup cap with
  | some c => @Match92.m2C c.data
  | none => m2Cap cap

theorem m2Cap92_nonneg (cap : ℕ) : 0 ≤ m2Cap92 cap := by
  unfold m2Cap92
  split
  · unfold Match92.m2C; positivity
  · exact m2Cap_nonneg cap

theorem m2Cap92_le (cap : ℕ) : m2Cap92 cap ≤ m2Cap cap := by
  unfold m2Cap92
  split
  · rename_i c _
    refine c.le_full.trans ?_
    unfold m2Cap
    split
    · exact le_rfl
    · decide +kernel
  · exact le_rfl

theorem strong_cov2Hyp_cap92 {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hM : KeyW.Sheet.Zm ≤ KeyW.wgt S) (cap : ℕ) :
    Cov2Hyp P covL ShrincsGolf.LIFETIME cap (ofQ (m2Cap92 cap)) := by
  unfold m2Cap92
  cases h : Match92.lookup cap with
  | none => exact strong_cov2Hyp_cap hP hM cap
  | some c =>
    let _ : Match92.Data := c.data
    let _ : Match92.Checks := c.checks
    rw [← Match92.lookup_cap h]
    exact Win92.Cross.strong_second_cross tableFacts
      (Win92.Fire.fireFact_of tableFacts.mean tableFacts.far) S P hP hM

theorem weak_cov2Hyp_cap92 {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hW : KeyW.Sheet.Zw ≤ KeyW.wgt S) (cap : ℕ) :
    Cov2Hyp P covL ShrincsGolf.LIFETIME cap (5 * ofQ (m2Cap92 cap)) := by
  unfold m2Cap92
  cases h : Match92.lookup cap with
  | none => exact weak_cov2Hyp_cap hP hW cap
  | some c =>
    let _ : Match92.Data := c.data
    let _ : Match92.Checks := c.checks
    rw [← Match92.lookup_cap h, show (5 : ℝ≥0∞) = ofQ 5 by simp [S2769.Security.ofQ],
      ← ofQ_mul (by norm_num)]
    exact (Win92.Cross.weak_facts_cross tableFacts
      (Win92.Fire.fireFact_of tableFacts.mean tableFacts.far) S P hP hW).2

/-! ### 2. Cap-parameterized Chernoff tail (`earlyTailCap`) and AM-GM term (`earlyAmgmCap`) -/

/-- Exact MGF Chernoff overflow tail bound at arbitrary cap `cap` and budget `Q` (with salt rate
`2 ^ -SALT_Q`), obtained by taking the infimum of `EarlyTail.tail_le_of_FM` over all `w : ℝ≥0`. -/
noncomputable def earlyTailCap (cap Q : ℕ) : ℝ≥0∞ :=
  ⨅ (w : ℝ≥0), (1 + (w : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹) ^ Q / (1 + (w : ℝ≥0∞)) ^ (cap + 1)

theorem earlyTailCap_le_one (cap Q : ℕ) : earlyTailCap cap Q ≤ 1 := by
  refine (iInf_le _ (0 : ℝ≥0)).trans ?_
  simp

/-- Window discharge lemma for `earlyTailCap`: matches `WinClose.cap_ratio_le_w` and `WinTable`. -/
theorem earlyTailCap_le_of_w (cap Q k : ℕ) {X : ℚ} (hX : 0 ≤ X)
    (hQX : (Q : ℚ) * (1 / 2 ^ SALT_Q) ≤ X)
    (hnum : X * (1 / 2 ^ k) - ((cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    earlyTailCap cap Q ≤ ofQ (1 / 2 ^ 367) := by
  let w0 : ℝ≥0 := ⟨(1 : ℝ) / 2 ^ k, by positivity⟩
  have hw0 : (w0 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ k) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  have hqt : ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hQq : (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ ≤ ofQ X := by
    rw [← ofQ_nat Q, ← ofQ_pow_inv SALT_Q, ← ofQ_mul (Nat.cast_nonneg Q)]
    exact ofQ_mono hQX
  have hnum' : X * (1 / 2 ^ k) - ((cap : ℚ) + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255 := by
    simpa [Nat.cast_add, Nat.cast_one] using hnum
  refine (iInf_le _ w0).trans ?_
  rw [hw0]
  refine (cap_ratio_le_w Q cap k ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ hqt hX hQq hnum').trans ?_
  unfold ofQ
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact exp_neg255_le

/-- At `cap = EARLY_CAPM`, `earlyTailCap` recovers `ofQ (1 / 2 ^ 367)` for all `Q ≤ 2 ^ 127`. -/
theorem earlyTailCap_earlyCapM_le (Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    earlyTailCap EARLY_CAPM Q ≤ ofQ (1 / 2 ^ 367) := by
  let w0 : ℝ≥0 := ⟨(1 : ℝ) / 2048, by norm_num⟩
  have hw0 : (w0 : ℝ≥0∞) = ENNReal.ofReal (1 / 2048) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    rfl
  have hqt : ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hQq : (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ ≤ 2 ^ (128 - SALT_BITS) := by
    calc (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ (SALT_BITS - 1))⁻¹ :=
          mul_le_mul' (by exact_mod_cast hQ) le_rfl
      _ = 2 ^ (128 - SALT_BITS) := by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ (128 - SALT_BITS) * 2 ^ (SALT_BITS - 1) by
              rw [← pow_add, show 128 - SALT_BITS + (SALT_BITS - 1) = 127 by decide],
            mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  refine (iInf_le _ w0).trans ?_
  rw [hw0]
  refine (DetFMSalt.cap_ratio_le_salt Q ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ hqt hQq).trans ?_
  unfold ofQ
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact exp_neg255_le

/-- Exact AM-GM bound on the unsigned early-hit + coverage-second-moment term, optimized over
all weights `θ ∈ (0, ∞)`. -/
noncomputable def earlyAmgmCap (cap Q : ℕ) : ℝ≥0∞ :=
  ⨅ (θ : {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤}),
    θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
      θ.1⁻¹ * ofQ (m2Cap92 cap)

/-- Window discharge lemma for `earlyAmgmCap`: instantiate any positive rational weight `th`. -/
theorem earlyAmgmCap_le_of_th92 (cap Q : ℕ) {th : ℚ} (hth : 0 < th) :
    earlyAmgmCap cap Q ≤
      ofQ (th * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
        (1 / th) * m2Cap92 cap) := by
  have hθ0 : ofQ th ≠ 0 := by
    unfold ofQ
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact_mod_cast hth
  have hθt : ofQ th ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ofQ th)⁻¹ = ofQ (1 / th) := by
    unfold ofQ
    rw [one_div, Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hth)]
  refine (iInf_le _ ⟨ofQ th, hθ0, hθt⟩).trans (le_of_eq ?_)
  have hm := m2Cap92_nonneg cap
  change ofQ th * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
      (ofQ th)⁻¹ * ofQ (m2Cap92 cap) = _
  rw [hinv, ← ofQ_mul hth.le, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity)]

theorem earlyAmgmCap_le_of_th (cap Q : ℕ) {th : ℚ} (hth : 0 < th) :
    earlyAmgmCap cap Q ≤
      ofQ (th * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
        (1 / th) * m2Cap cap) := by
  refine (earlyAmgmCap_le_of_th92 cap Q hth).trans (ofQ_mono ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (m2Cap92_le cap) (by positivity))

/-- Specializing `earlyAmgmCap` to `th = 1 / 2 ^ thE Q` recovers the `J4.earlyStrong` AM-GM formula. -/
theorem earlyAmgmCap_le_thE (cap Q : ℕ) :
    earlyAmgmCap cap Q ≤
      ofQ (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
        2 ^ thE Q * m2Cap cap) := by
  have h := earlyAmgmCap_le_of_th cap Q (th := (1 : ℚ) / 2 ^ thE Q) (by positivity)
  simpa [one_div_one_div] using h

/-- Cap-parameterized replacement for `J4.earlyStrong`: overflow Chernoff tail plus AM-GM term. -/
noncomputable def earlyStrongCap (cap Q : ℕ) : ℝ≥0∞ :=
  earlyTailCap cap Q + earlyAmgmCap cap Q

/-- At `cap = EARLY_CAPM`, `earlyStrongCap` is at most `ofQ (J4.earlyStrong Q)`. -/
theorem earlyStrongCap_earlyCapM_le (Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    earlyStrongCap EARLY_CAPM Q ≤ ofQ (earlyStrong Q) := by
  have hm := numbers.2.2.1
  have h1 := earlyTailCap_earlyCapM_le Q hQ
  have h2 := earlyAmgmCap_le_thE EARLY_CAPM Q
  rw [m2Cap_of_le le_rfl] at h2
  unfold earlyStrongCap earlyStrong
  rw [ofQ_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

/-- Combined window discharge lemma for `earlyStrongCap`: reduces `earlyStrongCap cap Q` to an
explicit rational number whenever `cap ≤ EARLY_CAPM`, `Q ≤ Qhi`, `th > 0`, and the `WinClose`
Chernoff inequality holds at weight `1 / 2 ^ k`. -/
theorem earlyStrongCap_le_window (cap Q k : ℕ) {Qhi : ℕ} {th : ℚ}
    (hQhi : Q ≤ Qhi) (hth : 0 < th) (hcap : cap ≤ EARLY_CAPM)
    (htail : (Qhi * (1 / 2 ^ SALT_Q) : ℚ) * (1 / 2 ^ k) -
        ((cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    earlyStrongCap cap Q ≤
      ofQ (1 / 2 ^ 367 +
        (th * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
          (1 / th) * KeyW.Cross.m2C)) := by
  have hm := numbers.2.2.1
  have hQX : (Q : ℚ) * (1 / 2 ^ SALT_Q) ≤ (Qhi : ℚ) * (1 / 2 ^ SALT_Q) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hQhi) (by positivity)
  have h1 := earlyTailCap_le_of_w cap Q k (by positivity) hQX htail
  have h2 := earlyAmgmCap_le_of_th cap Q hth
  rw [m2Cap_of_le hcap] at h2
  unfold earlyStrongCap
  rw [ofQ_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

/-! ### 3. Per-key and `penv`-averaged `EarlyException` bounds at arbitrary `cap` -/

theorem earlyKey_le_cap_theta {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (A : Adv Salt Message GoodDigest)
    {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (cap : ℕ)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    {m : ℝ≥0∞} (hC2 : Cov2Hyp P covL ShrincsGolf.LIFETIME cap m) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException covL b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyTailCap cap Q +
        (θ * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
          θ⁻¹ * m) := by
  obtain ⟨hFM, _, hqle, _⟩ := DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q ShrincsGolf.LIFETIME hQ
  replace hqle : _ ≤ ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ := hqle
  refine (earlyException_run_le_avg P covL covL_mono A Q ShrincsGolf.LIFETIME cap θ hθ0 hθt).trans ?_
  have htail : Pr[fun c => cap < c.early.length | detGame P A Q ShrincsGolf.LIFETIME] ≤
      earlyTailCap cap Q := by
    unfold earlyTailCap
    refine le_iInf fun w => ?_
    refine (tail_le_of_FM hFM (w : ℝ≥0∞) ENNReal.coe_ne_top cap).trans ?_
    exact ENNReal.div_le_div_right
      (pow_le_pow_left' (add_le_add le_rfl (mul_le_mul' le_rfl hqle)) Q) _
  have hsq : expectedValue (detGame P A Q ShrincsGolf.LIFETIME)
        (fun c => (c.early.length : ℝ≥0∞) ^ 2) ≤
      ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) := by
    have hQ0 : (0 : ℚ) ≤ Q := by positivity
    rw [ofQ_add (by positivity) (by positivity),
      ofQ_mul (by positivity) (Q * (1 / 2 ^ SALT_Q)),
      ofQ_mul hQ0, ofQ_nat, ofQ_pow_inv SALT_Q, ← sq]
    refine (ev_sq_le_of_FM hFM).trans (add_le_add (mul_le_mul' le_rfl hqle) ?_)
    exact pow_le_pow_left' (mul_le_mul' le_rfl hqle) 2
  exact add_le_add htail (add_le_add (mul_le_mul' le_rfl hsq) (mul_le_mul' le_rfl hC2))

theorem earlyKey_le_cap_strong {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hM : KeyW.Sheet.Zm ≤ KeyW.wgt S)
    (A : Adv Salt Message GoodDigest) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (cap : ℕ) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException covL b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyStrongCap cap Q := by
  have : Nonempty {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤} := ⟨⟨1, one_ne_zero, ENNReal.one_ne_top⟩⟩
  unfold earlyStrongCap earlyAmgmCap
  rw [ENNReal.add_iInf]
  refine le_iInf fun θ => ?_
  exact earlyKey_le_cap_theta hP A hQ cap θ.1 θ.2.1 θ.2.2 (strong_cov2Hyp_cap92 hP hM cap)

theorem earlyKey_le_cap_weak {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hW : KeyW.Sheet.Zw ≤ KeyW.wgt S)
    (A : Adv Salt Message GoodDigest) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (cap : ℕ) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException covL b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      5 * earlyStrongCap cap Q := by
  have : Nonempty {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤} := ⟨⟨1, one_ne_zero, ENNReal.one_ne_top⟩⟩
  unfold earlyStrongCap earlyAmgmCap
  rw [ENNReal.add_iInf, ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
  refine le_iInf fun θ => ?_
  refine (earlyKey_le_cap_theta hP A hQ cap θ.1 θ.2.1 θ.2.2 (weak_cov2Hyp_cap92 hP hW cap)).trans ?_
  have h15 : (1 : ℝ≥0∞) ≤ 5 := by norm_num
  have hle1 : earlyTailCap cap Q ≤ 5 * earlyTailCap cap Q := by
    simpa using mul_le_mul' h15 (le_refl (earlyTailCap cap Q))
  have hle2 : θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) ≤
      5 * (θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q)))) := by
    simpa using mul_le_mul' h15
      (le_refl (θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q)))))
  calc earlyTailCap cap Q +
        (θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
          θ.1⁻¹ * (5 * ofQ (m2Cap92 cap)))
      ≤ 5 * earlyTailCap cap Q +
        (5 * (θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q)))) +
          5 * (θ.1⁻¹ * ofQ (m2Cap92 cap))) :=
        add_le_add hle1 (add_le_add hle2 (by rw [mul_left_comm]))
    _ = 5 * (earlyTailCap cap Q +
          (θ.1 * ofQ (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) +
            θ.1⁻¹ * ofQ (m2Cap92 cap))) := by ring

/-- Explicit `penv`-averaged bound on `EarlyException` for any cap `cap : ℕ`, any `Q ≤ 2 ^ 127`,
any key distribution satisfying the two laws, and any environment-indexed R97 adversary family `A`. -/
theorem earlyMean_le_cap {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (hF : S2769.Security.FailLaw σ fails) (hP : ∀ e, S2769.Security.IsKey (S2769.Security.alive (fails e)) (P e))
    (Q cap : ℕ) (hQ : Q ≤ 2 ^ 127)
    (A : Env → Adv Salt Message GoodDigest) :
    expectedValue σ (fun e =>
      expectedValue (sampleList (P e).dist ShrincsGolf.LIFETIME) (fun b =>
        expectedValue (sampleList (P e).dist cap) (fun er =>
          Pr[fun s => EarlyException covL b er s.core | run (P e) (A e) Q ShrincsGolf.LIFETIME (initSt b er)]))) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160) := by
  obtain ⟨hts, htw⟩ := alive_tail σ fails hF
  have havg := twoTier_avg σ
    (fun e => expectedValue (sampleList (P e).dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList (P e).dist cap) (fun er =>
        Pr[fun s => EarlyException covL b er s.core | run (P e) (A e) Q ShrincsGolf.LIFETIME (initSt b er)])))
    (fun e => KeyW.wgt (KeyW.Security.alive (fails e)))
    (β := earlyStrongCap cap Q) (k := 5) (b := 1)
    (fun e hM => earlyKey_le_cap_strong (hP e) hM (A e) hQ cap)
    (fun e hW => earlyKey_le_cap_weak (hP e) hW (A e) hQ cap)
    (fun e => SpikeJ.ev_le_const _ fun _ => SpikeJ.ev_le_const _ fun _ => probEvent_le_one)
    hts htw
  simpa only [one_mul] using havg

end ShrincsGolfCandidate.J7
