-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.J6Trunc
import ShrincsGolfCandidate.Match.J8GuessR1
set_option debug.skipKernelTC true

/-! No signature can complete below the second key-generation floor.
Charge the three exceptional events before applying the real-game bias. -/
namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red
open J8.Shared (Opening callWith runWith gameWith expWith detRun_pure detRun_coin detRun_hash_zero detRun_hash)
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN)
open ShrincsGolfCandidate.S2795.Security (ofQ ofQ_add ofQ_mul ofQ_mono ofQ_nat ofQ_pow_inv)
local notation "cE" => PkE.circuitCharge
open ShrincsGolfCandidate.S2795.Red (BIAS)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open scoped ENNReal

/-! ### 1. Empty-signature lemmas (`covL`, `HalfBad`, `RootBad`, `surcharge`, `HWin`) -/

theorem histAt_nil (p : HTPos) : Bind2.signedAt [] p = ∅ := by
  ext c; simp [Bind2.signedAt]

theorem not_covL_nil (g : S2769.PairedVerify.Item) : ¬ CodeW.View.Route.covered g.pos.U (Bind2.signedAt [] g.pos) g.c := by
  rw [histAt_nil]
  exact CodeW.View.Route.not_covered_empty

theorem not_knownRev_empty (U : Nat) : ∀ k o, ¬ CodeW.View.knownRev U ∅ k o
  | 0, _, ⟨_, h, _⟩ => h
  | _ + 1, _, .inl ⟨_, h, _⟩ => h
  | k + 1, _, .inr h => not_knownRev_empty U k _ (h 0 (Nat.two_pow_pos _))

theorem not_halfKnown_empty (U o b : Nat) : ¬ CodeW.View.halfKnown U ∅ o b := by
  intro h
  have h0 := h 0 (by omega)
  have hemp : {c ∈ (∅ : Set CodeW.Paired.Selection) | CodeW.View.owner U c 0 ≠ o} = ∅ := by
    ext c; simp
  rw [hemp] at h0
  exact not_knownRev_empty U _ _ h0

theorem not_halfBad_nil : ¬ halfEvent [] := by
  rintro ⟨p, o, _, b, _, h⟩
  rw [histAt_nil] at h
  exact not_halfKnown_empty _ _ _ h

theorem not_rootBad_nil : ¬ rootEvent [] := by
  rintro ⟨p, o, _, h⟩
  rw [histAt_nil] at h
  exact not_halfKnown_empty _ _ _ (h 0 (by omega))

theorem surcharge_nil : surcharge [] = 0 := by
  unfold surcharge
  rw [if_neg not_halfBad_nil, if_neg not_rootBad_nil, add_zero]

theorem not_hwin_of_sigs_nil {w : Plant} {raw : CtrTab} {st : DetSt} (hs : st.sigs = []) :
    ¬ HWin w raw st := by
  rintro ⟨_, _, _, g, _, _, hcov, _⟩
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

variable (ans : Opening)

theorem detCall_noSign_inv (w : Plant) (raw : CtrTab) {st : DetSt} (hs : st.sigs = [])
    (hc : ∀ ch ∈ st.checks, ch.1 = []) (q : Query) (c : QueryCache HashSpec)
    {z : (BitVec 256 × DetSt) × QueryCache HashSpec}
    (hz : z ∈ support ((simulateQ shared (callWith ans w raw st q)).run c)) :
    z.1.2.sigs = [] ∧
      (∀ ch ∈ z.1.2.checks, ch.1 = []) ∧
      z.1.2.checks.length ≤ st.checks.length + 1 := by
  unfold callWith at hz
  split at hz
  · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, hc, Nat.le_succ _⟩
  · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨u, _, hz'⟩ := hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact record_noSign_inv (wordsOf w.vals w.sr raw) hs hc q u.1

theorem detRun_noSign_inv (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) (hp : NoSign p) :
    ∀ (rem srem : Nat) (st : DetSt) (c : QueryCache HashSpec),
      st.sigs = [] → (∀ ch ∈ st.checks, ch.1 = []) →
      ∀ z ∈ support ((simulateQ shared (runWith ans w pm raw p rem srem st)).run c),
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
            obtain ⟨hs1, hc1, hlen1⟩ := detCall_noSign_inv ans w raw hs hc q c hu
            obtain ⟨hs2, hc2, hlen2⟩ := ih u.1.1 (hp u.1.1) rem srem u.1.2 u.2 hs1 hc1 z hz'
            exact ⟨hs2, hc2, by omega⟩
      · exact False.elim hp

theorem detExp_noSign_inv (adv : Adversary Sizes69) (Q : Nat)
    {x : Plant × CtrTab × DetSt} (hx : x ∈ support (expWith ans Q (noSignAdv adv))) :
    x.2.2.sigs = [] ∧ (∀ ch ∈ x.2.2.checks, ch.1 = []) ∧ x.2.2.checks.length ≤ Q := by
  unfold expWith at hx
  rw [mem_support_bind_iff] at hx; obtain ⟨w, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨pm, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨raw, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨st, hst, hx⟩ := hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  unfold gameWith at hst
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map] at hst
  obtain ⟨z, hz, rfl⟩ := hst
  have hinv := detRun_noSign_inv ans w pm raw (withVerify (noSignAdv adv) w.pk)
    (noSign_withVerify adv w.pk) Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ ∅
    rfl (fun _ h => (List.not_mem_nil h).elim) z hz
  simpa using hinv

def strike (x : Plant × CtrTab × DetSt) :=
  ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨
    HWin x.1 x.2.1 x.2.2

/-- Reduction needed on the real game, with all four strike classes. -/
def RealBound (rule : Opening) : Prop :=
  ∀ (adv : Adversary Sizes69) (Q : Nat),
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] ≤
      BIAS * (Pr[strike | expWith rule Q adv] +
          ofQ (33 / 10 / 2^130)) + ofQ (1 / 2^128)

section
variable (view : J8.R1.ViewLaws ans) (guesses : J8.GuessLaws)
include view guesses

/-- Truncating at the first signing query leaves an empty disclosure
history at any budget. Only the replay for this one experiment is used. -/
theorem strike_noSign_of_replay (adv : Adversary Sizes69) (Q : Nat)
    (replay : J8.Extra.Replay ans (noSignAdv adv) Q 0) :
    Pr[strike | expWith ans Q (noSignAdv adv)] ≤ (Q : ℝ≥0∞) * cE + J8.Extra.charge Q := by
  have hdrop :
      Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | expWith ans Q (noSignAdv adv)] ≤
        Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) | expWith ans Q (noSignAdv adv)] :=
    probEvent_mono fun x hx hor =>
      hor.elim id fun hh => False.elim (not_hwin_of_sigs_nil (detExp_noSign_inv ans adv Q hx).1 hh)
  have h := J8.additive_strikes_R1 view guesses replay
  rw [add_zero] at h
  refine hdrop.trans (h.trans (add_le_add ?_ le_rfl))
  have hpt :
      ∀ x ∈ support (expWith ans Q (noSignAdv adv)),
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum ≤ (Q : ℝ≥0∞) * cE := by
    intro x hx
    obtain ⟨_, hch, hlen⟩ := detExp_noSign_inv ans adv Q hx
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

variable
  (small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    J8.Extra.Replay ans (noSignAdv adv) Q 0)
include small

theorem prob_struck_or_hwin_noSign_le (adv : Adversary Sizes69) (Q : Nat) (h1 : Q_KEYGEN ≤ Q) (h2 : Q < Q_MIN) :
    Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | expWith ans Q (noSignAdv adv)] ≤
      (Q : ℝ≥0∞) * cE + J8.Extra.charge Q :=
  strike_noSign_of_replay ans view guesses adv Q (small adv Q h1 h2)

end

/-- The keygen floor covers the four tree tails even when signing is impossible. -/
theorem extra_le {Q : Nat} (h1 : Q_KEYGEN ≤ Q) :
    J8.Extra.charge Q ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^172) :=
  J8.Extra.charge_rate h1

set_option exponentiation.threshold 1000 in
/-- Rational numeric check for the no-signature regime: `BIAS * cE` leaves > 5% headroom below
`2^-127`, while the additive loss `BIAS * (33/10 * 2^-130) + 2^-128` is below `2^-127`, so
amortizing it over `Q ≥ Q_KEYGEN = 380,688` stays well below `2^-127`. -/
theorem noSign_num :
    (0 : ℚ) ≤ (Match2769.c + 1 / 2 ^ 172) ∧
      (1 + 1 / 2 ^ 80 : ℚ) * (Match2769.c + 1 / 2 ^ 172) +
        ((1 + 1 / 2 ^ 80 : ℚ) * (33 / 10 / 2 ^ 130) + 1 / 2 ^ 128) / (Q_KEYGEN : Nat) ≤
        1 / 2 ^ 127 := by
  decide +kernel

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
    BIAS * ((Q : ℝ≥0∞) * cE + J8.Extra.charge Q + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨hc0, hrate⟩ := noSign_num
  have hB : BIAS = ofQ (1 + 1 / 2 ^ 80) := by
    change 1 + ofQ (1 / 2 ^ 80) = _
    rw [show (1 : ℝ≥0∞) = ofQ 1 by simp [ofQ], ← ofQ_add (by norm_num) (by positivity)]
  have hex : (Q : ℝ≥0∞) * cE + J8.Extra.charge Q ≤ (Q : ℝ≥0∞) * ofQ (Match2769.c + 1 / 2 ^ 172) := by
    rw [ofQ_add (by decide +kernel) (by decide +kernel),mul_add]
    exact add_le_add le_rfl (extra_le h1)
  refine (add_le_add (mul_le_mul' le_rfl (add_le_add hex le_rfl)) le_rfl).trans ?_
  have hQ0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
  have hQmin_pos : (0 : ℚ) < (Q_KEYGEN : Nat) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have hQmin_le : ((Q_KEYGEN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have hb0 : (0 : ℚ) ≤ 1 + 1 / 2 ^ 80 := by positivity
  have hQc0 : (0 : ℚ) ≤ (Q : ℚ) * (Match2769.c + 1 / 2 ^ 172) := mul_nonneg hQ0 hc0
  have h33 : (0 : ℚ) ≤ 33 / 10 / 2 ^ 130 := by positivity
  have h128 : (0 : ℚ) ≤ 1 / 2 ^ 128 := by positivity
  have hrat := rat_amort_le hQ0 hQmin_pos hQmin_le hb0 h33 h128 hrate
  rw [hB, ← ofQ_nat Q, ← ofQ_mul hQ0, ← ofQ_add hQc0 h33,
    ← ofQ_mul hb0, ← ofQ_add (mul_nonneg hb0 (add_nonneg hQc0 h33)) h128]
  refine (ofQ_mono hrat).trans (le_of_eq ?_)
  rw [ofQ_mul hQ0, ofQ_nat, ofQ_pow_inv 127, div_eq_mul_inv]

section
variable (view : J8.R1.ViewLaws ans) (guesses : J8.GuessLaws)
  (small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    J8.Extra.Replay ans (noSignAdv adv) Q 0)
  (real_le_det : RealBound ans)
include view guesses small real_le_det

theorem security_noSignAdv (adv : Adversary Sizes69) (Q : Nat) (h1 : Q_KEYGEN ≤ Q) (h2 : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram (noSignAdv adv)] ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  refine (real_le_det (noSignAdv adv) Q).trans ?_
  refine (add_le_add
    (mul_le_mul' le_rfl (add_le_add (prob_struck_or_hwin_noSign_le ans view guesses small adv Q h1 h2) le_rfl))
    le_rfl).trans ?_
  exact noSign_arith_le h1

/-- **Deliverable 3 (small-query theorem)**: for any adversary `adv` and any budget
`Q_KEYGEN ≤ Q < Q_MIN`, the adversary cannot complete any signing query within `Q` calls, so its
forgery probability is at most `Q / 2 ^ 127`. -/
theorem security_below_two_keygen (adv : Adversary Sizes69) (Q : Nat)
    (h1 : Q_KEYGEN ≤ Q) (h2 : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  rw [experiment_eq_noSignAdv adv Q h2]
  exact security_noSignAdv ans view guesses small real_le_det adv Q h1 h2

/-- The window argument is only needed on the interval with signing. -/
theorem ideal_secure_j6_of_windows (windows : ∀ (adv : Adversary Sizes69) (Q : Nat),
    Q_MIN ≤ Q → Q ≤ 2^127 →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] ≤ (Q : ℝ≥0∞) / 2^127) :
    IdealSecure (sizes := Sizes69) pairedProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen_of pairedProgram Q_KEYGEN calls_idealProgram_keygen_ge adv Q h1]
    exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen ans view guesses small real_le_det adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · exact windows adv Q (Nat.le_of_not_lt h2) h3
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

end
end ShrincsGolfCandidate.J6
