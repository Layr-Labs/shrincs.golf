import ShrincsGolfCandidate.Match.J6Trunc
import ShrincsGolfCandidate.Match.RedBillDet10

/-!
# Task J6, Deliverables 3 & 4: Small-query security bound and drop-in `ideal_secure66_j6` (`J6Sec.lean`)

When an adversary makes no signing queries (`noSignAdv adv`), every state reached in the detached
game `detExp Q (noSignAdv adv)` has empty signed transcript (`st.sigs = []`, hence `st.sd = []`),
at most `Q` recorded checks (`st.checks.length ≤ Q`), and empty digest list `ch.1 = []` on every
recorded check `ch ∈ st.checks`.

From those invariants:
1. `HWin` is impossible (`not_hwin_of_sigs_nil`, via `CodeW.not_covered_empty`).
2. Every check's surcharge vanishes (`surcharge_nil : surcharge [] = 0`), so `J8.Shared.strikes_le` bounds
   `Pr[Struck ∨ HWin | detExp Q (noSignAdv adv)] ≤ Q * cE`.
3. Combining `experiment_eq_noSignAdv`, `real_le_det`, and a short rational inequality (since
   `cE * 2^127 = (2^59 + 135) / (135 * 2^52) ≈ 0.94815 < 1` and `Q ≥ Q_KEYGEN = 380,688`) yields
   `security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN` without touching `det_bill`, `keyCost`,
   or any window tables.
4. `ideal_secure66_j6` (and `ideal_secure66_j6_of_bill` / `ideal_secure66_j6_winBill94`) drops into
   `RedBillDet10.ideal_secure66`, calling `security_below_keygen` for `Q < Q_KEYGEN`,
   `security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN`, and `bill_wide` only for
   `Q_MIN ≤ Q ≤ 2 ^ 127`.
-/

namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkJ (detRun_pure detRun_coin detRun_hash_zero detRun_hash)
open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_KEYGEN Q_MIN ofQ
  ofQ_add ofQ_mul ofQ_mono ofQ_nat ofQ_pow_inv HalfBad RootBad histAt)
open ShrincsGolfCandidate.S2795.Red (BIAS)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open scoped ENNReal

/-! ### 1. Empty-signature lemmas (`covL`, `HalfBad`, `RootBad`, `surcharge`, `HWin`) -/

theorem histAt_nil (p : HTPos) : histAt [] p = ∅ := by
  ext c; simp [histAt]

theorem not_covL_nil (g : GoodDigest) : ¬ covL [] g := by
  unfold covL
  rw [histAt_nil]
  exact CodeW.not_covered_empty

theorem not_knownRev_empty (U : Nat) : ∀ k o, ¬ CodeW.knownRev U ∅ k o
  | 0, _, ⟨_, h, _⟩ => h
  | _ + 1, _, .inl ⟨_, h, _⟩ => h
  | k + 1, _, .inr h => not_knownRev_empty U k _ (h 0 (Nat.two_pow_pos _))

theorem not_halfKnown_empty (U o b : Nat) : ¬ CodeW.halfKnown U ∅ o b := by
  intro h
  have h0 := h 0 (by omega)
  have hemp : {c ∈ (∅ : Set CodeW.Choice) | CodeW.owner U c 0 ≠ o} = ∅ := by
    ext c; simp
  rw [hemp] at h0
  exact not_knownRev_empty U _ _ h0

theorem not_halfBad_nil : ¬ HalfBad [] := by
  rintro ⟨p, o, _, b, _, h⟩
  rw [histAt_nil] at h
  exact not_halfKnown_empty _ _ _ h

theorem not_rootBad_nil : ¬ RootBad [] := by
  rintro ⟨p, o, _, h⟩
  rw [histAt_nil] at h
  exact not_halfKnown_empty _ _ _ (h 0 (by omega))

theorem surcharge_nil : surcharge [] = 0 := by
  unfold surcharge
  rw [if_neg not_halfBad_nil, if_neg not_rootBad_nil, add_zero]

theorem not_hwin_of_sigs_nil {w : Plant} {raw : CtrTab} {st : DetSt} (hs : st.sigs = []) :
    ¬ HWin w raw st := by
  rintro ⟨_, _, g, _, _, hcov, _⟩
  have hsd : st.sd = [] := by simp [DetSt.sd, digests, hs]
  rw [hsd] at hcov
  exact not_covL_nil g hcov

/-! ### 2. Detached-game invariants when the adversary makes no signing queries -/

theorem record_noSign_inv (W : CWords) {st : DetSt} (hs : st.sigs = [])
    (hc : ∀ ch ∈ st.checks, ch.1 = []) (q : Query) (y : BitVec 256) :
    (st.record W q y).sigs = [] ∧
      (∀ ch ∈ (st.record W q y).checks, ch.1 = []) ∧
      (st.record W q y).checks.length ≤ st.checks.length + 1 := by
  unfold DetSt.record
  split
  · exact ⟨hs, hc, Nat.le_succ _⟩
  · split_ifs
    · exact ⟨hs, hc, Nat.le_succ _⟩
    · refine ⟨hs, fun ch hch => ?_, le_rfl⟩
      rcases List.mem_cons.1 hch with rfl | hmem
      · simp [DetSt.sd, digests, hs]
      · exact hc ch hmem

theorem detCall_noSign_inv (w : Plant) (raw : CtrTab) {st : DetSt} (hs : st.sigs = [])
    (hc : ∀ ch ∈ st.checks, ch.1 = []) (q : Query) (c : QueryCache HashSpec)
    {z : (BitVec 256 × DetSt) × QueryCache HashSpec}
    (hz : z ∈ support ((simulateQ shared (detCall w raw st q)).run c)) :
    z.1.2.sigs = [] ∧
      (∀ ch ∈ z.1.2.checks, ch.1 = []) ∧
      z.1.2.checks.length ≤ st.checks.length + 1 := by
  unfold detCall at hz
  split at hz
  · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, hc, Nat.le_succ _⟩
  · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨u, _, hz'⟩ := hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact record_noSign_inv (wordsOf w.sr raw) hs hc q u.1

theorem detRun_noSign_inv (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) (hp : NoSign p) :
    ∀ (rem srem : Nat) (st : DetSt) (c : QueryCache HashSpec),
      st.sigs = [] → (∀ ch ∈ st.checks, ch.1 = []) →
      ∀ z ∈ support ((simulateQ shared (detRun w pm raw p rem srem st)).run c),
        z.1.2.sigs = [] ∧
          (∀ ch ∈ z.1.2.checks, ch.1 = []) ∧
          z.1.2.checks.length ≤ st.checks.length + rem := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro rem srem st c hs hc z hz
      rw [detRun_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hs, hc, Nat.le_add_right _ _⟩
  | query_bind q k ih =>
      intro rem srem st c hs hc z hz
      rcases q with (coin | q) | m
      · rw [detRun_coin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨u, _, hz'⟩ := hz
        exact ih u.1 (hp u.1) rem srem st u.2 hs hc z hz'
      · cases rem with
        | zero =>
            rw [detRun_hash_zero, simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨hs, hc, le_rfl⟩
        | succ rem =>
            rw [detRun_hash, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
            obtain ⟨u, hu, hz'⟩ := hz
            obtain ⟨hs1, hc1, hlen1⟩ := detCall_noSign_inv w raw hs hc q c hu
            obtain ⟨hs2, hc2, hlen2⟩ := ih u.1.1 (hp u.1.1) rem srem u.1.2 u.2 hs1 hc1 z hz'
            exact ⟨hs2, hc2, by omega⟩
      · exact False.elim hp

theorem detExp_noSign_inv (adv : Adversary Sizes69) (Q : Nat)
    {x : Plant × CtrTab × DetSt} (hx : x ∈ support (detExp Q (noSignAdv adv))) :
    x.2.2.sigs = [] ∧ (∀ ch ∈ x.2.2.checks, ch.1 = []) ∧ x.2.2.checks.length ≤ Q := by
  unfold detExp at hx
  rw [mem_support_bind_iff] at hx; obtain ⟨w, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨pm, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨raw, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨st, hst, hx⟩ := hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  unfold detGame at hst
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map] at hst
  obtain ⟨z, hz, rfl⟩ := hst
  have hinv := detRun_noSign_inv w pm raw (withVerify (noSignAdv adv) w.pk)
    (noSign_withVerify adv w.pk) Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ ∅
    rfl (fun _ h => (List.not_mem_nil h).elim) z hz
  simpa using hinv

/-! ### 3. Deliverable 3: Small-query security bound (`Q_KEYGEN ≤ Q < Q_MIN`) -/

/-- For any adversary truncated at its first signing query, the full strike union with `HWin` in `detExp Q`
has probability at most `Q * cE`. -/
theorem prob_struck_or_hwin_noSign_le (adv : Adversary Sizes69) (Q : Nat) :
    Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q (noSignAdv adv)] ≤
      (Q : ℝ≥0∞) * cE := by
  have hdrop :
      Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q (noSignAdv adv)] ≤
        Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) | detExp Q (noSignAdv adv)] :=
    probEvent_mono fun x hx hor =>
      hor.elim id fun hh => False.elim (not_hwin_of_sigs_nil (detExp_noSign_inv adv Q hx).1 hh)
  refine hdrop.trans ((J8.Shared.strikes_le (noSignAdv adv) Q).trans ?_)
  have hpt :
      ∀ x ∈ support (detExp Q (noSignAdv adv)),
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum ≤ (Q : ℝ≥0∞) * cE := by
    intro x hx
    obtain ⟨_, hch, hlen⟩ := detExp_noSign_inv adv Q hx
    have hsum :
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum ≤
          (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).length • cE := by
      refine List.sum_le_card_nsmul _ cE fun y hy => ?_
      obtain ⟨ch, hmem, rfl⟩ := List.mem_map.1 hy
      rw [hch ch hmem, surcharge_nil, mul_zero, add_zero]
    refine hsum.trans ?_
    rw [List.length_map, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hlen) le_rfl
  refine (expectedValue_mono_of_support hpt).trans ?_
  rw [expectedValue_def, ENNReal.tsum_mul_right]
  exact (mul_le_mul' tsum_probOutput_le_one le_rfl).trans (one_mul _).le

set_option exponentiation.threshold 1000 in
/-- Rational numeric check for the no-signature regime: `BIAS * cE` leaves > 5% headroom below
`2^-127`, while the additive loss `BIAS * (33/10 * 2^-130) + 2^-128` is below `2^-127`, so
amortizing it over `Q ≥ Q_KEYGEN = 380,688` stays well below `2^-127`. -/
theorem noSign_num :
    (0 : ℚ) ≤ Match2769.c ∧
      (1 + 1 / 2 ^ 80 : ℚ) * Match2769.c +
        ((1 + 1 / 2 ^ 80 : ℚ) * (33 / 10 / 2 ^ 130) + 1 / 2 ^ 128) / (Q_KEYGEN : Nat) ≤
        1 / 2 ^ 127 := by
  norm_num [Match2769.c, Match2769.A, Q_KEYGEN]

private theorem rat_amort_le {q k b c a1 a2 r : ℚ}
    (hq : 0 ≤ q) (hk : 0 < k) (hkq : k ≤ q) (hb : 0 ≤ b) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hr : b * c + (b * a1 + a2) / k ≤ r) :
    b * (q * c + a1) + a2 ≤ q * r := by
  have he : 0 ≤ b * a1 + a2 := add_nonneg (mul_nonneg hb ha1) ha2
  have hamort : b * a1 + a2 ≤ q * ((b * a1 + a2) / k) := by
    rw [mul_div_assoc', le_div_iff₀ hk, mul_comm]
    exact mul_le_mul_of_nonneg_right hkq he
  have h1 : b * (q * c + a1) + a2 = q * (b * c) + (b * a1 + a2) := by
    rw [mul_add, add_assoc, mul_left_comm]
  have h2 : q * (b * c) + (b * a1 + a2) ≤ q * (b * c) + q * ((b * a1 + a2) / k) :=
    add_le_add le_rfl hamort
  have h3 : q * (b * c) + q * ((b * a1 + a2) / k) = q * (b * c + (b * a1 + a2) / k) :=
    (mul_add q _ _).symm
  have h4 : q * (b * c + (b * a1 + a2) / k) ≤ q * r :=
    mul_le_mul_of_nonneg_left hr hq
  rw [h1]
  exact h2.trans (h3.le.trans h4)

/-- Combining the `Q * cE` struck-check bill with the `real_le_det` multiplicative bias and
additive losses stays below `Q / 2^127` for all `Q ≥ Q_KEYGEN`. -/
theorem noSign_arith_le {Q : Nat} (h1 : Q_KEYGEN ≤ Q) :
    BIAS * ((Q : ℝ≥0∞) * cE + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨hc0, hrate⟩ := noSign_num
  have hB : BIAS = ofQ (1 + 1 / 2 ^ 80) := by
    change 1 + ofQ (1 / 2 ^ 80) = _
    rw [show (1 : ℝ≥0∞) = ofQ 1 by simp [ofQ], ← ofQ_add (by norm_num) (by positivity)]
  have hcE : cE = ofQ Match2769.c := rfl
  have hQ0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
  have hQmin_pos : (0 : ℚ) < (Q_KEYGEN : Nat) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have hQmin_le : ((Q_KEYGEN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have hb0 : (0 : ℚ) ≤ 1 + 1 / 2 ^ 80 := by positivity
  have hQc0 : (0 : ℚ) ≤ (Q : ℚ) * Match2769.c := mul_nonneg hQ0 hc0
  have h33 : (0 : ℚ) ≤ 33 / 10 / 2 ^ 130 := by positivity
  have h128 : (0 : ℚ) ≤ 1 / 2 ^ 128 := by positivity
  have hrat := rat_amort_le hQ0 hQmin_pos hQmin_le hb0 h33 h128 hrate
  rw [hB, hcE, ← ofQ_nat Q, ← ofQ_mul hQ0, ← ofQ_add hQc0 h33,
    ← ofQ_mul hb0, ← ofQ_add (mul_nonneg hb0 (add_nonneg hQc0 h33)) h128]
  refine (ofQ_mono hrat).trans (le_of_eq ?_)
  rw [ofQ_mul hQ0, ofQ_nat, ofQ_pow_inv 127, div_eq_mul_inv]

/-- Any adversary truncated at its first signing query has forgery probability at most
`Q / 2 ^ 127` for every budget `Q ≥ Q_KEYGEN`. -/
theorem security_noSignAdv (adv : Adversary Sizes69) (Q : Nat) (h1 : Q_KEYGEN ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram (noSignAdv adv)] ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  refine (real_le_det (noSignAdv adv) Q).trans ?_
  refine (add_le_add
    (mul_le_mul' le_rfl (add_le_add (prob_struck_or_hwin_noSign_le adv Q) le_rfl))
    le_rfl).trans ?_
  exact noSign_arith_le h1

/-- **Deliverable 3 (small-query theorem)**: for any adversary `adv` and any budget
`Q_KEYGEN ≤ Q < Q_MIN`, the adversary cannot complete any signing query within `Q` calls, so its
forgery probability is at most `Q / 2 ^ 127`. -/
theorem security_below_two_keygen (adv : Adversary Sizes69) (Q : Nat)
    (h1 : Q_KEYGEN ≤ Q) (h2 : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  rw [experiment_eq_noSignAdv adv Q h2]
  exact security_noSignAdv adv Q h1

/-! ### 4. Deliverable 4: Drop-in `ideal_secure66_j6` requiring the bill only for `Q ≥ Q_MIN` -/

/-- The window-bill hypothesis (`KeyW.Security.WinBill94`) weakened so that it is only required
for budgets `Q_MIN ≤ Q ≤ 2 ^ 127`. -/
def WinBill2Min : Prop :=
  ∀ (_H : KeyW.Security.TableFacts) {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat))
    (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest)
    (_hF : FailLaw σ fails) (_hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (_h1 : Q_MIN ≤ Q) (_h2 : Q ≤ 2 ^ 127),
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) +
      ofQ (1 / 2 ^ 127) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- The exact `bill_wide` obligation restricted to budgets `Q_MIN ≤ Q ≤ 2 ^ 127`. -/
def BillWide2Min : Prop :=
  ∀ {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat))
    (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest)
    (_hF : FailLaw σ fails) (_hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (_h1 : Q_MIN ≤ Q) (_h2 : Q ≤ 2 ^ 127),
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) +
      ofQ LOSS ≤ (Q : ℝ≥0∞) / 2 ^ 127

theorem bill_wide_j6 (hW : WinBill2Min) : BillWide2Min :=
  fun {_Env} σ fails P A hF hP {_Q} h1 h2 =>
    hW S2769.Security.tableFacts σ fails P A hF hP h1 h2

theorem winBill2Min_of_winBill94 (hW : KeyW.Security.WinBill94) : WinBill2Min :=
  fun H {_Env} σ fails P A hF hP {_Q} h1 h2 => hW H σ fails P A hF hP ((by decide : Q_KEYGEN ≤ Q_MIN).trans h1) h2

theorem billWide2Min_of_winBill94 (hW : KeyW.Security.WinBill94) : BillWide2Min :=
  fun {_Env} σ fails P A hF hP {_Q} h1 h2 => bill_wide hW σ fails P A hF hP ((by decide : Q_KEYGEN ≤ Q_MIN).trans h1) h2

/-- Core drop-in variant of `RedBillDet10.ideal_secure66` parameterized directly by
`BillWide2Min`:
* `Q < Q_KEYGEN`: `security_below_keygen` (probability `0`),
* `Q_KEYGEN ≤ Q < Q_MIN`: `security_below_two_keygen` (no signing query possible),
* `Q_MIN ≤ Q ≤ 2 ^ 127`: `reduction69` + `BillWide2Min`,
* `Q > 2 ^ 127`: trivial (`Pr ≤ 1 ≤ Q / 2^127`). -/
theorem ideal_secure66_j6_of_bill (hB : BillWide2Min) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · obtain ⟨Env, σ, fails, P, A, hF, hP, hle⟩ := reduction69 adv Q h3
    exact hle.trans (hB σ fails P A hF hP (Nat.le_of_not_lt h2) h3)
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

/-- **Deliverable 4 (drop-in variant of `ideal_secure66`)**: identical to
`RedBillDet10.ideal_secure66`, except the window-bill hypothesis `WinBill2Min` is only needed for
`Q_MIN ≤ Q ≤ 2 ^ 127`. -/
theorem ideal_secure66_j6 (hW : WinBill2Min) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure66_j6_of_bill (bill_wide_j6 hW)

/-- Backwards-compatible corollary taking the existing `KeyW.Security.WinBill94` and invoking
`bill_wide` only on `Q_MIN ≤ Q ≤ 2 ^ 127`. -/
theorem ideal_secure66_j6_winBill94 (hW : KeyW.Security.WinBill94) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure66_j6_of_bill (billWide2Min_of_winBill94 hW)

end ShrincsGolfCandidate.J6
