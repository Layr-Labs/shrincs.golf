import ShrincsGolfCandidate.Cubic3S.Security.Proj.EarlyTailBridge

/-!
# EXT-15A · `BlindBound2899Core.lean`: the R97 bound with per-query `other` cost, the `H_msg` projection,
# and `ideal_secure` from plug-in hypotheses

## Why the seam is a *cost*, not an *event*

EXT-10's `R97.ideal_secure_maxform_r97_avg_target` bounds the **event** `Pr[detBad | detGame]`, where every
`other` (non-`H_msg`) query raises a single Boolean `otherBad` with an *independent* coin of mean `c`.
A concrete non-`H_msg` failure (an undisclosed-label guess that hits) is controlled by a potential: each
step's guess weights add at most `c` to `E[Φ]`, i.e. the concrete bound is `c · E[#other]` (a union bound).
That is **not** dominated by `Pr[some independent Bernoulli(c) coin fires] = 1 − E[(1 − c)^#other]`:
for `k` disjoint guesses of exact weight `w ≤ c` the concrete failure is `k·w`, while (Bonferroni)
`1 − (1 − c)^k ≤ k·c − C(k,2)·c² + C(k,3)·c³`, so `k·w > 1 − (1 − c)^k` as soon as `k·c ≤ 1` and
`c − w < (k − 1)·c²/3` (e.g. `w = c − 2⁻¹⁸²`, `k = 2^75`). So an event-level projection "concrete failure
≤ `Pr[detBad]` of an induced `R97.Adv`" is not something a potential argument can deliver.

This file therefore proves EXT-10's bound for the **cost**
`r97Cost P covered c adv Q L = Pr[detBadH | detGame] + c · E[#other steps]`
(`detBadH` = the `H_msg` part of `detBad`), with *the same right-hand side* and *the same hypotheses*
(`MaxFormHyp`, `DetFMHyp`, `Cov2Hyp`, no `hoth`), by re-running EXT-10's proof with the potential
`phiH + c·#other` (`runO_phiH_le`). Every EXT-10/EXT-3 lemma is reused unchanged (`detGame_eq_blind`,
`run_inv`, `detBad_imp`, `ev_fK_XkT_le`, `tail_cap_le`, `ev_sq_le_of_FM`, …).
`detBad_le_r97Cost` shows `Pr[detBad] ≤ r97Cost` whenever `E[oth] ≤ c`, so the cost seam is implied by
EXT-10's event seam (`trimHyp_of_event`): it is strictly easier for EXT-15B to prove.

## Contents

1. `runO` (`run` with an `other` counter), `runO_fst`, the stream law `runO_stream_law`, `detGameO`.
2. `phiH`, `runO_phiH_le` (per-tape max-form potential with the `other` cost).
3. `detGame_badH_le_avg`, `refined_maxform_r97_avg`, `r97Cost`, `mixture_r97Cost_le`.
4. `detBad_le_r97Cost` (event seam ⇒ cost seam).
5. (2,899 B) `Env`, `hmsgOf`, `projComp`, `projHash`, **`toR97Adv`** and its unfolding equations.
6. (2,899 B) `TrimHyp` / `TrimHypProj` / `TrimHypEvent`, `o5_of_uniform`,
   **`blind_bound_2899_core`**, **`ideal_secure_of_hypotheses`** (`: IdealSecure (sizes := bgs4Sizes) idealProgram`).
-/

namespace ShrincsGolfCandidate.Lib.R97.Refined

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Lib.R97
open ShrincsGolfCandidate.Lib.EarlyTail
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. `run` with an `other`-step counter -/

/-- `R97.run`, also returning the number of executed `other` steps. -/
def runO (P : Prm G D) : Adv G Msg D → Nat → Nat → St G Msg D → ProbComp (St G Msg D × Nat)
  | .done, _, _, s => pure (s, 0)
  | .hq r m k, rem, srem, s =>
      match rem with
      | 0 => pure (s, 0)
      | rem' + 1 => hqStep P r m s >>= fun p => runO P (k p.1) rem' srem p.2
  | .sign m k, rem, srem, s =>
      match rem, srem with
      | rem' + 1, srem' + 1 => signStep P m s >>= fun p => runO P (k p.1) rem' srem' p.2
      | _, _ => pure (s, 0)
  | .other k, rem, srem, s =>
      match rem with
      | 0 => pure (s, 0)
      | rem' + 1 => otherStep P s >>= fun s' => runO P k rem' srem s' >>= fun p => pure (p.1, p.2 + 1)

/-- Forgetting the counter gives back `R97.run` (syntactically, as a `ProbComp`). -/
theorem runO_fst (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      (runO P adv rem srem s >>= fun p => pure p.1) = run P adv rem srem s := by
  intro adv
  induction adv with
  | done => intro rem srem s; simp [runO, run]
  | hq r m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp [runO, run]
    | succ rem =>
      simp only [runO, run, bind_assoc]
      congr 1; funext p; exact ih p.1 rem srem p.2
  | sign m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp [runO, run]
    | succ rem =>
      cases srem with
      | zero => simp [runO, run]
      | succ srem =>
        simp only [runO, run, bind_assoc]
        congr 1; funext p; exact ih p.1 rem srem p.2
  | other k ih =>
    intro rem srem s
    cases rem with
    | zero => simp [runO, run]
    | succ rem =>
      simp only [runO, run, bind_assoc, pure_bind]
      congr 1; funext s'; exact ih rem srem s'

private theorem swap3' {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a => B >>= fun b => X >>= fun x => f a b x] =
      𝒮[X >>= fun x => A >>= fun a => B >>= fun b => f a b x] := by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _

private theorem const2' {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _ => B >>= fun _ => Y] = 𝒮[Y] := by
  rw [evalSPMF_bind_congr' A (fun _ =>
    R97ProbBase.evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero A (by simp) Y

/-- **Stream law with the counter.** Pre-sampled iid streams of any lengths are invisible to the joint law
    of (core, `#other`): EXT-10's `run_stream_law`, carried through `runO` and any read-out `F`. -/
theorem runO_stream_law (P : Prm G D) {β : Type} :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (nb ne : Nat)
      (F : Core G Msg D × Nat → β),
      𝒮[sampleList P.dist nb >>= fun bR => sampleList P.dist ne >>= fun eR =>
          runO P adv rem srem ⟨c, bR, eR⟩ >>= fun p => pure (F (p.1.core, p.2))] =
      𝒮[runO P adv rem srem ⟨c, [], []⟩ >>= fun p => pure (F (p.1.core, p.2))] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c nb ne F
    simp only [runO, pure_bind]
    exact const2' _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO, hqStep, bind_assoc]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1 =>
        simp only [pure_bind]
        exact ih a rem srem c1 nb ne F
      | early x c1 =>
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_congr' _ (fun bR => sampleList_pop_law P.dist ne
          (fun p => runO P (k (some p.1)) rem srem ⟨earlyUpd m x p.1 c1, bR, p.2⟩ >>= fun q =>
            pure (F (q.1.core, q.2))))]
        rw [evalSPMF_bind_bind_swap]
        simp only [popOr, bind_assoc, pure_bind]
        apply evalSPMF_bind_congr'; intro g
        exact ih (some g) rem srem (earlyUpd m x g c1) nb (ne - 1) F
  | sign m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      cases srem with
      | zero => simp only [runO, pure_bind]; exact const2' _ _ _
      | succ srem =>
        simp only [runO, signStep, bind_assoc]
        rw [swap3']
        apply evalSPMF_bind_congr'; intro pre
        cases pre with
        | fin a c1 =>
          simp only [pure_bind]
          exact ih a rem srem c1 nb ne F
        | fresh x c1 =>
          simp only [bind_assoc, pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap (sampleList P.dist ne)
            (popOr P.dist a) (fun eR p =>
              runO P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2))))]
          rw [sampleList_pop_law P.dist nb
            (fun p => sampleList P.dist ne >>= fun eR =>
              runO P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2)))]
          simp only [popOr, bind_assoc, pure_bind]
          apply evalSPMF_bind_congr'; intro g
          exact ih (some (x, g)) rem srem (freshUpd m x g c1) (nb - 1) ne F
  | other k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO, otherStep, bind_assoc, pure_bind]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro b
      exact ih rem srem _ nb ne (fun z => F (z.1, z.2 + 1))

/-- The detached game, also returning the number of `other` steps. -/
def detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D × Nat) :=
  runO P adv Q L (initSt [] []) >>= fun p => pure (p.1.core, p.2)

theorem detGame_eq_detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) :
    detGame P adv Q L = detGameO P adv Q L >>= fun p => pure p.1 := by
  unfold detGame detGameO
  rw [← runO_fst P adv Q L (initSt [] [])]
  simp only [bind_assoc, pure_bind]

theorem detGameO_eq_blind (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) :
    𝒮[detGameO P adv Q L] =
      𝒮[sampleList P.dist L >>= fun b => sampleList P.dist N >>= fun e =>
          runO P adv Q L (initSt b e) >>= fun p => pure (p.1.core, p.2)] :=
  (runO_stream_law P adv Q L emptyCore L N (fun z => z)).symm

/-! ### 2. The `H_msg` potential with the per-step `other` cost -/

/-- The `H_msg` part of EXT-3's potential: `#{tag3 answers covered by C}`. -/
noncomputable def phiH (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) : ℝ≥0∞ :=
  (c.tag3.map fun e => ind (covered C e.2.2)).sum

theorem phi_eq_ind_add (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) :
    phi covered C c = ind (c.otherBad = true) + phiH covered C c := rfl

theorem hqStep_otherBad (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (hqStep P r m s), p.2.core.otherBad = s.core.otherBad := by
  intro p hp
  unfold hqStep hqPre at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨pre, hpre, hp⟩ := hp
  rw [mem_support_bind_iff] at hpre
  obtain ⟨c1, hc1, hpre⟩ := hpre
  have h1 : c1.otherBad = s.core.otherBad := (touch_support P m s.core c1 hc1).2.2.2.2.1
  rcases hqLookup_support P r m c1 pre hpre with ⟨a, c2, rfl, -, -, -, -, h2⟩ | ⟨x, rfl, -⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact h2.trans h1
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact h1

theorem signLookup_otherBad (m : Msg) (c : Core G Msg D) :
    (signLookup m c).core.otherBad = c.otherBad := by
  unfold signLookup
  cases c.mst m <;> rfl

theorem signStep_otherBad (P : Prm G D) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (signStep P m s), p.2.core.otherBad = s.core.otherBad := by
  intro p hp
  unfold signStep sgPre at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨pre, hpre, hp⟩ := hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
  obtain ⟨c1, hc1, rfl⟩ := hpre
  have h1 : c1.otherBad = s.core.otherBad := (touch_support P m s.core c1 hc1).2.2.2.2.1
  have h2 := signLookup_otherBad m c1
  cases hpre : signLookup m c1 with
  | fin a c2 =>
    rw [hpre] at hp h2
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact h2.trans h1
  | fresh x c2 =>
    rw [hpre] at hp h2
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact h2.trans h1

theorem ind_ne_top (p : Prop) : ind p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one p)

theorem hqStep_phiH_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (s : St G Msg D) :
    expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core) ≤
      phiH covered C s.core + Ycov P covered C := by
  have h := hqStep_phi_le covered C P r m s
  have hsupp : ∀ p ∈ support (hqStep P r m s),
      phi covered C p.2.core = ind (s.core.otherBad = true) + phiH covered C p.2.core := by
    intro p hp; rw [phi_eq_ind_add, hqStep_otherBad P r m s p hp]
  rw [expectedValue_congr_of_support hsupp, expectedValue_add, ev_const, phi_eq_ind_add, add_assoc] at h
  exact (ENNReal.add_le_add_iff_left (ind_ne_top _)).mp h

theorem signStep_phiH_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (m : Msg)
    (s : St G Msg D) :
    expectedValue (signStep P m s) (fun p => phiH covered C p.2.core) ≤ phiH covered C s.core := by
  have h := signStep_phi_le covered C P m s
  have hsupp : ∀ p ∈ support (signStep P m s),
      phi covered C p.2.core = ind (s.core.otherBad = true) + phiH covered C p.2.core := by
    intro p hp; rw [phi_eq_ind_add, signStep_otherBad P m s p hp]
  rw [expectedValue_congr_of_support hsupp, expectedValue_add, ev_const, phi_eq_ind_add] at h
  exact (ENNReal.add_le_add_iff_left (ind_ne_top _)).mp h

theorem natsucc_mul' (rem : Nat) (M : ℝ≥0∞) :
    ((rem + 1 : Nat) : ℝ≥0∞) * M = (rem : ℝ≥0∞) * M + M := by
  push_cast; ring

/-- **Per-tape max-form budget with the `other` cost.** Every query costs at most `max(c, Ycov C)` in
    `phiH + c·#other`: an `H_msg` query `Ycov C` (`hqStep_phiH_le`), an `other` query exactly `c`, signing `0`. -/
theorem runO_phiH_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc : ℝ≥0∞) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      expectedValue (runO P adv rem srem s) (fun p => phiH covered C p.1.core + cc * (p.2 : ℝ≥0∞)) ≤
        phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s
    simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]
    exact le_self_add
  | hq r m k ih =>
    intro rem srem s
    cases rem with
    | zero =>
      simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]
      exact le_self_add
    | succ rem =>
      simp only [runO]
      rw [expectedValue_bind]
      calc expectedValue (hqStep P r m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
              (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
          ≤ expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core +
              (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
            expectedValue_mono _ fun p => ih p.1 rem srem p.2
        _ = expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core) +
              (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by
            rw [expectedValue_add, ev_const]
        _ ≤ (phiH covered C s.core + Ycov P covered C) + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
            add_le_add (hqStep_phiH_le covered C P r m s) le_rfl
        _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
            rw [natsucc_mul', add_assoc]
            exact add_le_add le_rfl (by rw [add_comm]; exact add_le_add le_rfl (le_max_right _ _))
  | sign m k ih =>
    intro rem srem s
    cases rem with
    | zero =>
      simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]
      exact le_self_add
    | succ rem =>
      cases srem with
      | zero =>
        simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]
        exact le_self_add
      | succ srem =>
        simp only [runO]
        rw [expectedValue_bind]
        calc expectedValue (signStep P m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
                (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
            ≤ expectedValue (signStep P m s) (fun p => phiH covered C p.2.core +
                (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
              expectedValue_mono _ fun p => ih p.1 rem srem p.2
          _ = expectedValue (signStep P m s) (fun p => phiH covered C p.2.core) +
                (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by
              rw [expectedValue_add, ev_const]
          _ ≤ phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
              add_le_add (signStep_phiH_le covered C P m s) le_rfl
          _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
              rw [natsucc_mul']; exact add_le_add le_rfl le_self_add
  | other k ih =>
    intro rem srem s
    cases rem with
    | zero =>
      simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]
      exact le_self_add
    | succ rem =>
      simp only [runO]
      rw [expectedValue_bind]
      have hstep : ∀ s1 ∈ support (otherStep P s),
          expectedValue (runO P k rem srem s1 >>= fun p => pure (p.1, p.2 + 1))
            (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) ≤
          phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc := by
        intro s1 hs1
        have hphi : phiH covered C s1.core = phiH covered C s.core := by
          unfold otherStep at hs1
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs1
          obtain ⟨b, -, rfl⟩ := hs1
          rfl
        rw [expectedValue_bind]
        simp only [expectedValue_pure]
        calc expectedValue (runO P k rem srem s1)
              (fun q => phiH covered C q.1.core + cc * ((q.2 + 1 : Nat) : ℝ≥0∞))
            = expectedValue (runO P k rem srem s1)
                (fun q => (phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) + cc) := by
              congr 1; funext q; push_cast; ring
          _ = expectedValue (runO P k rem srem s1)
                (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) + cc := by
              rw [expectedValue_add, ev_const]
          _ ≤ phiH covered C s1.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc :=
              add_le_add (ih rem srem s1) le_rfl
          _ = _ := by rw [hphi]
      calc expectedValue (otherStep P s) (fun s1 =>
              expectedValue (runO P k rem srem s1 >>= fun p => pure (p.1, p.2 + 1))
                (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
          ≤ phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc :=
            expectedValue_le_of_support hstep
        _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
            rw [natsucc_mul', add_assoc]
            exact add_le_add le_rfl (add_le_add le_rfl (le_max_left _ _))

/-! ### 3. The `H_msg` bad event and the averaged bound with the `other` cost -/

/-- The `H_msg` part of `detBad`: an adversary-seen accepted answer that is not an honest signature
    point and is covered by the signed digests. `detBad = otherBad ∨ detBadH`. -/
def detBadH (covered : List D → D → Prop) (c : Core G Msg D) : Prop :=
  ∃ e ∈ advSeen c, ¬ isHonestSig c e.1 e.2.1 e.2.2 ∧ covered c.sd e.2.2

theorem detBad_iff (covered : List D → D → Prop) (c : Core G Msg D) :
    detBad covered c ↔ c.otherBad = true ∨ detBadH covered c := Iff.rfl

/-- EXT-10's inclusion `detBad_imp` without the `otherBad` branch (applied to the core with
    `otherBad := false`, which `Inv` does not read). -/
theorem detBadH_imp (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {base0 early0 : List D} {srem : Nat} {s : St G Msg D} (hI : Inv base0 early0 srem s)
    (hK : s.core.early.length ≤ early0.length) (hbad : detBadH covered s.core) :
    (∃ e ∈ s.core.tag3, covered (base0 ++ early0) e.2.2) ∨
      ∃ k, k < s.core.early.length ∧ Xk covered base0 early0 k := by
  let s' : St G Msg D := ⟨{ s.core with otherBad := false }, s.bRest, s.eRest⟩
  have hI' : Inv base0 early0 srem s' :=
    ⟨⟨hI.core.hsd, hI.core.hmst, hI.core.hrev⟩, hI.hbase, hI.hsrem, hI.hrest, hI.hval⟩
  rcases detBad_imp covered hmono hI' hK (Or.inr hbad) with h | h | h
  · exact absurd h (by simp [s'])
  · exact Or.inl h
  · exact Or.inr h

/-- **`detGame_badH_le_avg`.** EXT-10's `detGame_bad_le_avg` with the `other` queries charged as a cost
    `c · E[#other]` instead of an event: for every `0 < θ < ∞`,
    `Pr[detBadH] + c·E[#other] ≤ Q·E_t[max(c, Ycov t)] + Pr[N < K] + θ·E[K²] + θ⁻¹·E_t[cov(t)²]`.
    No hypothesis on `P.oth` is needed. -/
theorem detGame_badH_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    Pr[detBadH covered | detGame P adv Q L] +
        cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤
      (Q : ℝ≥0∞) * expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2)) := by
  classical
  have hJ := detGame_eq_blind P adv Q L N
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := by
    intro q
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b
    rw [expectedValue_bind]
    apply congrArg; funext e
    rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s
    rw [expectedValue_pure]
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := by
    intro F
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b
    rw [expectedValue_bind]
    apply congrArg; funext e
    rw [expectedValue_bind]
    apply congrArg; funext s
    rw [expectedValue_pure]
  have hN : expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) := by
    rw [ev_congr_S (detGameO_eq_blind P adv Q L N), expectedValue_bind]
    apply congrArg; funext b
    rw [expectedValue_bind]
    apply congrArg; funext e
    rw [expectedValue_bind]
    apply congrArg; funext p
    rw [expectedValue_pure]
  rw [hPr (detBadH covered), hPr (fun c => N < c.early.length), hEv, hN]
  -- merge the two left-hand terms under the tape averages
  have hcomb : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)])) +
      cc * expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
          cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) := by
    rw [← ev_const_mul, ← expectedValue_add]
    apply congrArg; funext b
    rw [← ev_const_mul, ← expectedValue_add]
  rw [hcomb]
  -- the per-tape decomposition (EXT-10's `F`)
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) +
      Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
        cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    let A : St G Msg D → Prop := fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2
    let Bv : St G Msg D → Prop := fun s => N < s.core.early.length
    let Cv : St G Msg D → Prop := fun s =>
      ∃ k, k < N ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), detBadH covered s.core →
        (A s ∨ Bv s) ∨ Cv s := by
      intro s hs hbad
      obtain ⟨srem', hI⟩ := run_inv P b e adv Q L (initSt b e) (inv_init b e L (by omega)) s hs
      by_cases hK : s.core.early.length ≤ e.length
      · rcases detBadH_imp covered hmono hI hK hbad with h1 | ⟨k, hk, hX⟩
        · exact Or.inl (Or.inl h1)
        · have hel : e.length = N := sampleList_length_of_mem P.dist N e he
          refine Or.inr ⟨k, by omega, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
      · have hel : e.length = N := sampleList_length_of_mem P.dist N e he
        exact Or.inl (Or.inr (by simp only [Bv]; omega))
    have hA : Pr[A | run P adv Q L (initSt b e)] ≤
        expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) := by
      calc Pr[A | run P adv Q L (initSt b e)]
          ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => phiH covered (b ++ e) s.core) := by
            apply probEvent_le_ev_ind'
            intro s _ hA'
            obtain ⟨e', he', hc⟩ := hA'
            exact one_le_sum_of_mem' (f := fun x : G × Msg × D => ind (covered (b ++ e) x.2.2)) he'
              (by simp only [ind_of hc, le_refl])
        _ = expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) := by
            rw [← runO_fst P adv Q L (initSt b e), expectedValue_bind]
            simp only [expectedValue_pure]
    have hpot : expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) +
        cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) ≤
        (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) := by
      rw [← ev_const_mul, ← expectedValue_add]
      refine (runO_phiH_le covered (b ++ e) P cc adv Q L (initSt b e)).trans (le_of_eq ?_)
      simp [phiH, initSt, emptyCore]
    have hC : Pr[Cv | run P adv Q L (initSt b e)] ≤
        ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k) := by
      calc Pr[Cv | run P adv Q L (initSt b e)]
          ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
              run P adv Q L (initSt b e)] :=
            probEvent_exists_range_le' _
              (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
        _ ≤ ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k) := by
            apply Finset.sum_le_sum; intro k _
            by_cases hX : XkT covered L (b ++ e) k
            · rw [ind_of hX, mul_one]
              exact probEvent_mono fun s _ h => h.1
            · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
              intro s _ h; exact hX h.2
    calc Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
          cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞))
        ≤ ((Pr[A | run P adv Q L (initSt b e)] + Pr[Bv | run P adv Q L (initSt b e)]) +
            Pr[Cv | run P adv Q L (initSt b e)]) +
          cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) := by
          refine add_le_add ?_ le_rfl
          exact (probEvent_mono hincl).trans
            ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl))
      _ = (Pr[A | run P adv Q L (initSt b e)] +
            cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞))) +
          Pr[Bv | run P adv Q L (initSt b e)] + Pr[Cv | run P adv Q L (initSt b e)] := by ring
      _ ≤ F b e := by
          refine add_le_add (add_le_add ?_ le_rfl) hC
          exact (add_le_add hA le_rfl).trans hpot
  -- average the per-tape bound
  have hstep : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
          cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) ≤
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) := by
    apply expectedValue_mono_of_support; intro b hb
    exact expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  -- from here on: EXT-10's averaging of `F`, verbatim
  have hsplit : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) =
      (Q : ℝ≥0∞) * expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) +
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (sampleList P.dist N) (fun e => F b e) =
        expectedValue (sampleList P.dist N) (fun e => (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e))) +
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (sampleList P.dist N) (fun e =>
          ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)) := by
      intro b
      rw [← expectedValue_add, ← expectedValue_add]
    simp_rw [e1]
    rw [expectedValue_add, expectedValue_add]
    congr 1
    congr 1
    · rw [ev_cat P L N (fun t => (Q : ℝ≥0∞) * max cc (Ycov P covered t)), ev_const_mul]
    · simp_rw [expectedValue_finset_sum']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ev_cat2 P L N (fun b e => fK P adv Q L k b e * ind (XkT covered L (b ++ e) k))]
      apply expectedValue_congr_of_support; intro t _
      rw [List.take_append_drop]
  rw [hsplit]
  have hC : ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) ≤
      θ * expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2))) +
      θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2) := by
    calc ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
          (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k))
        ≤ ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
          (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) := by
          apply Finset.sum_le_sum; intro k hk
          exact ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
      _ = expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
            (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e))) := by
          rw [ev_cat2 P L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)),
            ← expectedValue_finset_sum']
          apply expectedValue_congr_of_support; intro t _
          rw [Finset.sum_mul, List.take_append_drop]
      _ ≤ expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
            θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
              θ⁻¹ * cov P covered (b ++ e) ^ 2)) := by
          apply expectedValue_mono; intro b
          apply expectedValue_mono; intro e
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
  exact add_le_add le_rfl hC

/-- **The refined final bound** (cap `N = 2^31 + 2^20`): EXT-10's `ideal_secure_maxform_r97_avg` for the
    cost `Pr[detBadH] + c·E[#other]`, under EXT-10's exact hypotheses (and no `hoth`). -/
theorem refined_maxform_r97_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P covered L (2 ^ 31 + 2 ^ 20) cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31)
    (hC2 : Cov2Hyp P covered L (2 ^ 31 + 2 ^ 20) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    Pr[detBadH covered | detGame P adv Q L] +
        cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) := by
  refine (detGame_badH_le_avg P covered hmono adv Q L (2 ^ 31 + 2 ^ 20) cc θ hθ0 hθt).trans ?_
  refine add_le_add (add_le_add (mul_le_mul' le_rfl hMF) (tail_cap_le hFM hq hQq))
    (add_le_add (mul_le_mul' le_rfl (ev_sq_le_of_FM hFM)) (mul_le_mul' le_rfl hC2))

/-- The R97 cost of one adversary: the `H_msg` failure plus `c` per `other` query. -/
noncomputable def r97Cost (P : Prm G D) (covered : List D → D → Prop) (cc : ℝ≥0∞) (adv : Adv G Msg D)
    (Q L : Nat) : ℝ≥0∞ :=
  Pr[detBadH covered | detGame P adv Q L] + cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))

theorem r97Cost_le (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P covered L (2 ^ 31 + 2 ^ 20) cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31)
    (hC2 : Cov2Hyp P covered L (2 ^ 31 + 2 ^ 20) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) :=
  refined_maxform_r97_avg P covered hmono adv Q L hMF hFM hq hQq hC2 θ hθ0 hθt

/-- **Mixture bound.** For any mixture `ω ← μ` of (parameters, adversary) pairs whose hypotheses hold on the
    support, the averaged cost obeys the same bound (the right-hand side is `ω`-free). -/
theorem mixture_r97Cost_le {Ω : Type} (μ : ProbComp Ω) (P : Ω → Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (A : Ω → Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hMF : ∀ ω ∈ support μ, MaxFormHyp (P ω) covered L (2 ^ 31 + 2 ^ 20) cc B)
    (hFM : ∀ ω ∈ support μ, DetFMHyp (P ω) (A ω) Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31)
    (hC2 : ∀ ω ∈ support μ, Cov2Hyp (P ω) covered L (2 ^ 31 + 2 ^ 20) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue μ (fun ω => r97Cost (P ω) covered cc (A ω) Q L) ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) :=
  (expectedValue_mono_of_support fun ω hω =>
    r97Cost_le (P ω) covered hmono (A ω) Q L (hMF ω hω) (hFM ω hω) hq hQq (hC2 ω hω) θ hθ0 hθt).trans
    (le_of_eq (ev_const μ _))

/-- **Mixture bound with per-point constants.** As `mixture_r97Cost_le`, but `B` and `m₂` may depend on the
    mixture point and enter averaged (`θ` is fixed): for parameter families whose max-form constant is worse on
    a rare set of points (e.g. a path-rejection pattern with a dead top-layer leaf). -/
theorem mixture_r97Cost_le_avg {Ω : Type} (μ : ProbComp Ω) (P : Ω → Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (A : Ω → Adv G Msg D) (Q L : Nat) {cc q : ℝ≥0∞} (B m₂ : Ω → ℝ≥0∞)
    (hMF : ∀ ω ∈ support μ, MaxFormHyp (P ω) covered L (2 ^ 31 + 2 ^ 20) cc (B ω))
    (hFM : ∀ ω ∈ support μ, DetFMHyp (P ω) (A ω) Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31)
    (hC2 : ∀ ω ∈ support μ, Cov2Hyp (P ω) covered L (2 ^ 31 + 2 ^ 20) (m₂ ω))
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue μ (fun ω => r97Cost (P ω) covered cc (A ω) Q L) ≤
      (Q : ℝ≥0∞) * expectedValue μ B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * expectedValue μ m₂) := by
  refine (expectedValue_mono_of_support fun ω hω =>
    r97Cost_le (P ω) covered hmono (A ω) Q L (hMF ω hω) (hFM ω hω) hq hQq (hC2 ω hω) θ hθ0 hθt).trans
    (le_of_eq ?_)
  rw [expectedValue_add, expectedValue_add, expectedValue_add, ev_const_mul, ev_const, ev_const,
    ev_const_mul]

/-! ### 4. The event seam implies the cost seam -/

/-- An `other` step raises `[otherBad]` by at most `E[oth]` in expectation; all other steps keep it. -/
theorem runO_otherBad_le (P : Prm G D) (cc : ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      expectedValue (runO P adv rem srem s) (fun p => ind (p.1.core.otherBad = true)) ≤
        ind (s.core.otherBad = true) + expectedValue (runO P adv rem srem s) (fun p => cc * (p.2 : ℝ≥0∞)) := by
  intro adv
  induction adv with
  | done => intro rem srem s; simp only [runO, expectedValue_pure]; exact le_self_add
  | hq r m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [runO, expectedValue_pure]; exact le_self_add
    | succ rem =>
      simp only [runO]
      rw [expectedValue_bind, expectedValue_bind]
      calc expectedValue (hqStep P r m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
              (fun q => ind (q.1.core.otherBad = true)))
          ≤ expectedValue (hqStep P r m s) (fun p => ind (s.core.otherBad = true) +
              expectedValue (runO P (k p.1) rem srem p.2) (fun q => cc * (q.2 : ℝ≥0∞))) := by
            apply expectedValue_mono_of_support; intro p hp
            rw [← hqStep_otherBad P r m s p hp]; exact ih p.1 rem srem p.2
        _ = _ := by rw [expectedValue_add, ev_const]
  | sign m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [runO, expectedValue_pure]; exact le_self_add
    | succ rem =>
      cases srem with
      | zero => simp only [runO, expectedValue_pure]; exact le_self_add
      | succ srem =>
        simp only [runO]
        rw [expectedValue_bind, expectedValue_bind]
        calc expectedValue (signStep P m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
                (fun q => ind (q.1.core.otherBad = true)))
            ≤ expectedValue (signStep P m s) (fun p => ind (s.core.otherBad = true) +
                expectedValue (runO P (k p.1) rem srem p.2) (fun q => cc * (q.2 : ℝ≥0∞))) := by
              apply expectedValue_mono_of_support; intro p hp
              rw [← signStep_otherBad P m s p hp]; exact ih p.1 rem srem p.2
          _ = _ := by rw [expectedValue_add, ev_const]
  | other k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [runO, expectedValue_pure]; exact le_self_add
    | succ rem =>
      simp only [runO]
      rw [expectedValue_bind, expectedValue_bind]
      simp only [expectedValue_bind, expectedValue_pure]
      have hcnt : ∀ s1 : St G Msg D, expectedValue (runO P k rem srem s1)
          (fun q => cc * ((q.2 + 1 : Nat) : ℝ≥0∞)) =
          expectedValue (runO P k rem srem s1) (fun q => cc * (q.2 : ℝ≥0∞)) + cc := by
        intro s1
        have hf : (fun q : St G Msg D × Nat => cc * ((q.2 + 1 : Nat) : ℝ≥0∞)) =
            (fun q => cc * (q.2 : ℝ≥0∞) + cc) := by
          funext q; push_cast; ring
        rw [hf, expectedValue_add, ev_const]
      simp_rw [hcnt]
      have hob : expectedValue (otherStep P s) (fun s1 => ind (s1.core.otherBad = true)) ≤
          ind (s.core.otherBad = true) + cc := by
        unfold otherStep
        rw [expectedValue_bind]
        simp only [expectedValue_pure]
        calc expectedValue P.oth (fun b => ind ((s.core.otherBad || b) = true))
            ≤ expectedValue P.oth (fun b => ind (s.core.otherBad = true) + ind (b = true)) := by
              apply expectedValue_mono; intro b
              cases hs : s.core.otherBad <;> cases b <;> simp [ind_of, ind_of_not]
          _ = ind (s.core.otherBad = true) + expectedValue P.oth (fun b => ind (b = true)) := by
              rw [expectedValue_add, ev_const]
          _ ≤ _ := add_le_add le_rfl hoth
      calc expectedValue (otherStep P s) (fun s1 => expectedValue (runO P k rem srem s1)
              (fun q => ind (q.1.core.otherBad = true)))
          ≤ expectedValue (otherStep P s) (fun s1 => ind (s1.core.otherBad = true) +
              expectedValue (runO P k rem srem s1) (fun q => cc * (q.2 : ℝ≥0∞))) :=
            expectedValue_mono _ fun s1 => ih rem srem s1
        _ = expectedValue (otherStep P s) (fun s1 => ind (s1.core.otherBad = true)) +
              expectedValue (otherStep P s) (fun s1 =>
                expectedValue (runO P k rem srem s1) (fun q => cc * (q.2 : ℝ≥0∞))) :=
            expectedValue_add _ _ _
        _ ≤ (ind (s.core.otherBad = true) + cc) + expectedValue (otherStep P s) (fun s1 =>
                expectedValue (runO P k rem srem s1) (fun q => cc * (q.2 : ℝ≥0∞))) :=
            add_le_add hob le_rfl
        _ = ind (s.core.otherBad = true) + expectedValue (otherStep P s) (fun s1 =>
              expectedValue (runO P k rem srem s1) (fun q => cc * (q.2 : ℝ≥0∞)) + cc) := by
            rw [expectedValue_add, ev_const]; ring

/-- **Event seam ⇒ cost seam.** If the `other` coin has mean `≤ c`, EXT-10's event is dominated by the cost. -/
theorem detBad_le_r97Cost (P : Prm G D) (covered : List D → D → Prop) (adv : Adv G Msg D) (Q L : Nat)
    {cc : ℝ≥0∞} (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc) :
    Pr[detBad covered | detGame P adv Q L] ≤ r97Cost P covered cc adv Q L := by
  have h1 : Pr[detBad covered | detGame P adv Q L] ≤
      Pr[fun c => c.otherBad = true | detGame P adv Q L] + Pr[detBadH covered | detGame P adv Q L] :=
    (probEvent_mono fun c _ h => (detBad_iff covered c).mp h).trans (probEvent_or_le _ _ _)
  have h2 : Pr[fun c => c.otherBad = true | detGame P adv Q L] ≤
      cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) := by
    rw [probEvent_eq_ev_ind, detGame_eq_detGameO, expectedValue_bind]
    simp only [expectedValue_pure]
    unfold detGameO
    rw [expectedValue_bind, expectedValue_bind]
    simp only [expectedValue_pure]
    refine (runO_otherBad_le P cc hoth adv Q L (initSt [] [])).trans (le_of_eq ?_)
    rw [ev_const_mul]
    simp [ind_of_not, initSt, emptyCore]
  unfold r97Cost
  rw [add_comm (Pr[detBadH covered | detGame P adv Q L])]
  exact h1.trans (add_le_add h2 le_rfl)

end ShrincsGolfCandidate.Lib.R97.Refined
