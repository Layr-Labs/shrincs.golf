import ShrincsGolfCandidate.M167_2832.CenteredMax
import ShrincsGolfCandidate.M167_2832.OccComplete
import ShrincsGolfCandidate.M167_2832.PRTail
import ShrincsGolfCandidate.M167_2832.TruncMaxForm
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMBridge2899
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTailBridge2899

/-!
# `M167_2832` Truncated Quadratic `R = 97` MaxForm, Early-Hit Tail, & `O5` Closure (`MaxFormClosure.lean`)

Path B (`S = 2,824 B`, `R = 96`, `HI_A = 132`, `Q_SPLIT = 17`; weighted codeword law `Wt0 = 512` / `WtM = 2000`) security closure:
1. Generic `R97` Refined Cost (`runO`, `detGameO`, `detBadH`, `r97Cost`, `detGame_badH_le_avg`)
   — 100% polymorphic over `{G Msg D}` with zero `Bgs4.Scheme` dependency.
2. `R = 97` Chernoff early-hit tail at cap `N = 2^31 + 2^20` (`w = 1/2048`, `Q·q ≤ 2^31`):
   `Pr[2^31 + 2^20 < K] ≤ e^-255 ≤ 2^-367`, plus `detFMHyp_r97` for `G = ZMod (2^97)`.
3. Truncated `λ = 0` Pure-Quadratic `MaxFormHyp`:
   `max cMax (aAcc · (covLo + covHi)) ≤ cMax + (aAcc² / (4·cMax)) · covLo² + aAcc · covHi`,
   with `E[covHi] ≤ MU_HI_160 / 2^160` proved directly from `OccSummary160.avg_occ_mean_hi_le`,
   and `E[covLo²] ≤ M2_LO_CAP_256 / 2^256` cleanly parameterized via `PairLoHyp` (plus the
   ready-made `PairDPSummary` bridge `pairLoHyp_of_pairCoverDirect`!).
4. 2-piece constant `θ` (`θ₁ = 2^-46` for `65,741 ≤ Q ≤ 2^96`; `θ₂ = 2^-101` for `2^96 < Q ≤ 2^127`)
   closing `O5_m167`:
   `betaM167 Q + 2 · epsPR + 2^-145 ≤ Q / 2^127`.
-/

namespace ShrincsGolfCandidate.M167_2832.MaxFormClosure

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccSummary160
  (Q_SPLIT MU_LO_160 MU_HI_160 MU_TOT_160 M2_B6_256 diagTbl buRow
   diagTbl_eq_diagVal binomPmfR avg_eq_sum_binom sum_binom_lo_le avg_occ_mean_hi_le)
open ShrincsGolfCandidate.M167_2832.OccFirewall
  (ForgeDirectFrom BU PS bgsCovered bgsCovered_partition_disjoint
   umean umean_nonneg umean_congr umean_equiv umean_prod umean_const)
open ShrincsGolfCandidate.M167_2832.OccDP (Q_CUT)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_forgeDirectFrom_0_le)
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.PRTail (epsPR)
open ShrincsGolfCandidate.M167_2832.VarDecomp
  (digestD covDen cfun cover1 cover1R pairCover pairCoverR
   cover1R_nonneg cover1R_le_one cover1R_zero pairCoverR_nonneg
   mean_covDen_eq ev_sampleList_zero ev_sampleList_succ)
open ShrincsGolfCandidate.M167_2832.TruncMaxForm
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000
set_option linter.unusedSectionVars false

/-! ### 1. Generic `R97` Refined Cost (`runO`, `detGameO`, `detBadH`, `r97Cost`) -/

section RefinedCost

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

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

theorem runO_snd_le (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D) (p : St G Msg D × Nat),
      p ∈ support (runO P adv rem srem s) → p.2 ≤ rem := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s p hp
    simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Nat.zero_le _
  | hq r m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
    | succ rem =>
      simp only [runO, mem_support_bind_iff] at hp
      obtain ⟨q, -, hp⟩ := hp
      exact (ih q.1 rem srem q.2 p hp).trans (Nat.le_succ _)
  | sign m k ih =>
    intro rem srem s p hp
    cases rem with
    | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
    | succ rem =>
      cases srem with
      | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Nat.zero_le _
      | succ srem =>
        simp only [runO, mem_support_bind_iff] at hp
        obtain ⟨q, -, hp⟩ := hp
        exact (ih q.1 rem srem q.2 p hp).trans (Nat.le_succ _)
  | other k ih =>
    intro rem srem s p hp
    cases rem with
    | zero => simp only [runO, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
    | succ rem =>
      simp only [runO, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨s', -, q, hq, rfl⟩ := hp
      exact Nat.succ_le_succ (ih rem srem s' q hq)

private theorem swap3' {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a => B >>= fun b => X >>= fun x => f a b x] =
      𝒮[X >>= fun x => A >>= fun a => B >>= fun b => f a b x] := by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _

private theorem const2' {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _ => B >>= fun _ => Y] = 𝒮[Y] := by
  rw [evalSPMF_bind_congr' A (fun _ =>
    ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero A (by simp) Y

theorem runO_stream_law (P : Prm G D) {β : Type} :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (nb ne : Nat)
      (F : Core G Msg D × Nat → β),
      𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist nb >>= fun bR =>
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne >>= fun eR =>
          runO P adv rem srem ⟨c, bR, eR⟩ >>= fun p => pure (F (p.1.core, p.2))] =
      𝒮[runO P adv rem srem ⟨c, [], []⟩ >>= fun p => pure (F (p.1.core, p.2))] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c nb ne F
    simp only [runO, pure_bind]; exact const2' _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO, hqStep, bind_assoc]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1 => simp only [pure_bind]; exact ih a rem srem c1 nb ne F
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
        | fin a c1 => simp only [pure_bind]; exact ih a rem srem c1 nb ne F
        | fresh x c1 =>
          simp only [bind_assoc, pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap
            (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne)
            (popOr P.dist a) (fun eR p =>
              runO P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2))))]
          rw [sampleList_pop_law P.dist nb
            (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne >>= fun eR =>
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

def detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D × Nat) :=
  runO P adv Q L (initSt [] []) >>= fun p => pure (p.1.core, p.2)

theorem detGame_eq_detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) :
    detGame P adv Q L = detGameO P adv Q L >>= fun p => pure p.1 := by
  unfold detGame detGameO
  rw [← runO_fst P adv Q L (initSt [] [])]
  simp only [bind_assoc, pure_bind]

theorem detGameO_eq_blind (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) :
    𝒮[detGameO P adv Q L] =
      𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L >>= fun b =>
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N >>= fun e =>
          runO P adv Q L (initSt b e) >>= fun p => pure (p.1.core, p.2)] :=
  (runO_stream_law P adv Q L emptyCore L N (fun z => z)).symm

noncomputable def phiH (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) : ℝ≥0∞ :=
  (c.tag3.map fun e => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered C e.2.2)).sum

private theorem hqStep_otherBad (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (hqStep P r m s), p.2.core.otherBad = s.core.otherBad := by
  intro p hp
  unfold hqStep hqPre at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨pre, hpre, hp⟩ := hp
  rw [mem_support_bind_iff] at hpre; obtain ⟨c1, hc1, hpre⟩ := hpre
  have h1 : c1.otherBad = s.core.otherBad := (touch_support P m s.core c1 hc1).2.2.2.2.1
  rcases hqLookup_support P r m c1 pre hpre with ⟨a, c2, rfl, -, -, -, -, h2⟩ | ⟨x, rfl, -⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact h2.trans h1
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp; exact h1

private theorem signLookup_otherBad (m : Msg) (c : Core G Msg D) :
    (signLookup m c).core.otherBad = c.otherBad := by
  unfold signLookup; cases c.mst m <;> rfl

private theorem signStep_otherBad (P : Prm G D) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (signStep P m s), p.2.core.otherBad = s.core.otherBad := by
  intro p hp
  unfold signStep sgPre at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨pre, hpre, hp⟩ := hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
  obtain ⟨c1, hc1, rfl⟩ := hpre
  have h1 : c1.otherBad = s.core.otherBad := (touch_support P m s.core c1 hc1).2.2.2.2.1
  have h2 := signLookup_otherBad m c1
  cases hpre : signLookup m c1 with
  | fin a c2 =>
    rw [hpre] at hp h2; simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact h2.trans h1
  | fresh x c2 =>
    rw [hpre] at hp h2; simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp; exact h2.trans h1

private theorem ind_ne_top' (p : Prop) : ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one p)

private theorem hqStep_phiH_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (s : St G Msg D) :
    expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core) ≤
      phiH covered C s.core + Ycov P covered C := by
  have h := hqStep_phi_le covered C P r m s
  have hsupp : ∀ p ∈ support (hqStep P r m s),
      phi covered C p.2.core =
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + phiH covered C p.2.core := by
    intro p hp; unfold phi phiH; rw [hqStep_otherBad P r m s p hp]
  rw [expectedValue_congr_of_support hsupp, expectedValue_add, ev_const] at h
  change ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + _ ≤
      (ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + phiH covered C s.core) + _ at h
  rw [add_assoc] at h
  exact (ENNReal.add_le_add_iff_left (ind_ne_top' _)).mp h

private theorem signStep_phiH_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (m : Msg)
    (s : St G Msg D) :
    expectedValue (signStep P m s) (fun p => phiH covered C p.2.core) ≤ phiH covered C s.core := by
  have h := signStep_phi_le covered C P m s
  have hsupp : ∀ p ∈ support (signStep P m s),
      phi covered C p.2.core =
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + phiH covered C p.2.core := by
    intro p hp; unfold phi phiH; rw [signStep_otherBad P m s p hp]
  rw [expectedValue_congr_of_support hsupp, expectedValue_add, ev_const] at h
  exact (ENNReal.add_le_add_iff_left (ind_ne_top' _)).mp h

private theorem natsucc_mul' (rem : Nat) (M : ℝ≥0∞) :
    ((rem + 1 : Nat) : ℝ≥0∞) * M = (rem : ℝ≥0∞) * M + M := by
  push_cast; ring

theorem runO_phiH_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc : ℝ≥0∞) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      expectedValue (runO P adv rem srem s) (fun p => phiH covered C p.1.core + cc * (p.2 : ℝ≥0∞)) ≤
        phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s
    simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]; exact le_self_add
  | hq r m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]; exact le_self_add
    | succ rem =>
      simp only [runO]; rw [expectedValue_bind]
      calc expectedValue (hqStep P r m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
              (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
          ≤ expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core +
              (rem : ℝ≥0∞) * max cc (Ycov P covered C)) := expectedValue_mono _ fun p => ih p.1 rem srem p.2
        _ = expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core) +
              (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by rw [expectedValue_add, ev_const]
        _ ≤ (phiH covered C s.core + Ycov P covered C) + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
            add_le_add (hqStep_phiH_le covered C P r m s) le_rfl
        _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
            rw [natsucc_mul', add_assoc]
            exact add_le_add le_rfl (by rw [add_comm]; exact add_le_add le_rfl (le_max_right _ _))
  | sign m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]; exact le_self_add
    | succ rem =>
      cases srem with
      | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]; exact le_self_add
      | succ srem =>
        simp only [runO]; rw [expectedValue_bind]
        calc expectedValue (signStep P m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
                (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
            ≤ expectedValue (signStep P m s) (fun p => phiH covered C p.2.core +
                (rem : ℝ≥0∞) * max cc (Ycov P covered C)) := expectedValue_mono _ fun p => ih p.1 rem srem p.2
          _ = expectedValue (signStep P m s) (fun p => phiH covered C p.2.core) +
                (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by rw [expectedValue_add, ev_const]
          _ ≤ phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
              add_le_add (signStep_phiH_le covered C P m s) le_rfl
          _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
              rw [natsucc_mul']; exact add_le_add le_rfl le_self_add
  | other k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero]; exact le_self_add
    | succ rem =>
      simp only [runO]; rw [expectedValue_bind]
      have hstep : ∀ s1 ∈ support (otherStep P s),
          expectedValue (runO P k rem srem s1 >>= fun p => pure (p.1, p.2 + 1))
            (fun q => phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) ≤
          phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc := by
        intro s1 hs1
        have hphi : phiH covered C s1.core = phiH covered C s.core := by
          unfold otherStep at hs1
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs1
          obtain ⟨b, -, rfl⟩ := hs1; rfl
        rw [expectedValue_bind]; simp only [expectedValue_pure]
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

/-- The `H_msg`-only bad event of the detached game. -/
def detBadH (covered : List D → D → Prop) (c : Core G Msg D) : Prop :=
  ∃ e ∈ advSeen c, ¬ isHonestSig c e.1 e.2.1 e.2.2 ∧ covered c.sd e.2.2

/-- Total cost seam: `Pr[detBadH] + cc · E[#other]`. -/
noncomputable def r97Cost (P : Prm G D) (covered : List D → D → Prop) (cc : ℝ≥0∞)
    (adv : Adv G Msg D) (Q L : Nat) : ℝ≥0∞ :=
  Pr[detBadH covered | detGame P adv Q L] +
    cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))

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

theorem detGame_badH_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      (Q : ℝ≥0∞) * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
          (fun t => max cc (Ycov P covered t)) +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => cov P covered t ^ 2)) := by
  classical
  unfold r97Cost
  have hJ := detGame_eq_blind P adv Q L N
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := by
    intro q
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s; rw [expectedValue_pure]
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := by
    intro F
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext s; rw [expectedValue_pure]
  have hN : expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) := by
    rw [ev_congr_S (detGameO_eq_blind P adv Q L N), expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext p; rw [expectedValue_pure]
  rw [hPr (detBadH covered), hPr (fun c => N < c.early.length), hEv, hN]
  have hcomb : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)])) +
      cc * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
            cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) := by
    rw [← ev_const_mul, ← expectedValue_add]
    apply congrArg; funext b; rw [← ev_const_mul, ← expectedValue_add]
  rw [hcomb]
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) +
      Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range N, fK P adv Q L k b e *
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L),
      ∀ e ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N),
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
            apply probEvent_le_ev_ind'; intro s _ hA'
            obtain ⟨e', he', hc⟩ := hA'
            exact one_le_sum_of_mem'
              (f := fun x : G × Msg × D => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered (b ++ e) x.2.2))
              he' (by simp only [ind_of hc, le_refl])
        _ = expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) := by
            rw [← runO_fst P adv Q L (initSt b e), expectedValue_bind]; simp only [expectedValue_pure]
    have hpot : expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) +
        cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) ≤
        (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) := by
      rw [← ev_const_mul, ← expectedValue_add]
      refine (runO_phiH_le covered (b ++ e) P cc adv Q L (initSt b e)).trans (le_of_eq ?_)
      simp [phiH, initSt, emptyCore]
    have hC : Pr[Cv | run P adv Q L (initSt b e)] ≤
        ∑ k ∈ Finset.range N, fK P adv Q L k b e *
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k) := by
      calc Pr[Cv | run P adv Q L (initSt b e)]
          ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
              run P adv Q L (initSt b e)] :=
            probEvent_exists_range_le' _
              (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
        _ ≤ ∑ k ∈ Finset.range N, fK P adv Q L k b e *
              ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k) := by
            apply Finset.sum_le_sum; intro k _
            by_cases hX : XkT covered L (b ++ e) k
            · rw [ind_of hX, mul_one]; exact probEvent_mono fun s _ h => h.1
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
      _ ≤ F b e := add_le_add (add_le_add ((add_le_add hA le_rfl).trans hpot) le_rfl) hC
  have hstep : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
            cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) ≤
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e => F b e)) := by
    apply expectedValue_mono_of_support; intro b hb
    exact expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  have hsplit : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e => F b e)) =
      (Q : ℝ≥0∞) * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
        (fun t => max cc (Ycov P covered t)) +
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range N, expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) *
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e => F b e) =
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
          (fun e => (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e))) +
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
          (fun e => Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
          (fun e => ∑ k ∈ Finset.range N, fK P adv Q L k b e *
            ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k)) := by
      intro b; rw [← expectedValue_add, ← expectedValue_add]
    simp_rw [e1]; rw [expectedValue_add, expectedValue_add]
    congr 1; congr 1
    · rw [ev_cat P L N (fun t => (Q : ℝ≥0∞) * max cc (Ycov P covered t)), ev_const_mul]
    · simp_rw [expectedValue_finset_sum']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ev_cat2 P L N (fun b e => fK P adv Q L k b e *
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k))]
      apply expectedValue_congr_of_support; intro t _; rw [List.take_append_drop]
  rw [hsplit]
  have hC : ∑ k ∈ Finset.range N,
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
          (fun t => fK P adv Q L k (t.take L) (t.drop L) *
            ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k)) ≤
      θ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2))) +
      θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
        (fun t => cov P covered t ^ 2) := by
    calc ∑ k ∈ Finset.range N,
          expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => fK P adv Q L k (t.take L) (t.drop L) *
              ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k))
        ≤ ∑ k ∈ Finset.range N,
          expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) := by
          apply Finset.sum_le_sum; intro k hk
          exact ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
      _ = expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
            expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
              (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e))) := by
          rw [ev_cat2 P L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)),
            ← expectedValue_finset_sum']
          apply expectedValue_congr_of_support; intro t _
          rw [Finset.sum_mul, List.take_append_drop]
      _ ≤ expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
            expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
              θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                θ⁻¹ * cov P covered (b ++ e) ^ 2)) := by
          apply expectedValue_mono; intro b; apply expectedValue_mono; intro e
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
          rw [show (fun b => expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                  θ⁻¹ * cov P covered (b ++ e) ^ 2)) =
              (fun b => θ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2)) +
                θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                  cov P covered (b ++ e) ^ 2)) by
              funext b; rw [expectedValue_add, ev_const_mul, ev_const_mul]]
          rw [expectedValue_add, ev_const_mul, ev_const_mul, ev_cat P L N (fun t => cov P covered t ^ 2)]
  exact add_le_add le_rfl hC

theorem r97Cost_le_two_of_mul_le_one (P : Prm G D) (covered : List D → D → Prop)
    (adv : Adv G Msg D) {cc : ℝ≥0∞} {Q L : Nat} (hccQ : cc * (Q : ℝ≥0∞) ≤ 1) :
    r97Cost P covered cc adv Q L ≤ 2 := by
  unfold r97Cost
  have h1 : Pr[detBadH covered | detGame P adv Q L] ≤ 1 := probEvent_le_one
  have h2 : expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) := by
    have hsupp : ∀ p ∈ support (detGameO P adv Q L), (p.2 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) := by
      intro p hp
      unfold detGameO at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact_mod_cast runO_snd_le P adv Q L (initSt [] []) q hq
    calc expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
        ≤ expectedValue (detGameO P adv Q L) (fun _ => (Q : ℝ≥0∞)) := expectedValue_mono_of_support hsupp
      _ = (Q : ℝ≥0∞) := ev_const _ _
  calc Pr[detBadH covered | detGame P adv Q L] +
        cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
      ≤ 1 + cc * (Q : ℝ≥0∞) := add_le_add h1 (mul_le_mul' le_rfl h2)
    _ ≤ 1 + 1 := add_le_add le_rfl hccQ
    _ = 2 := by norm_num

end RefinedCost

/-! ### 2. `R = 97` Early-Hit Chernoff Tail (`N = 2^31 + 2^20`, `w = 1/2048`, `Q·q ≤ 2^31`) -/

abbrev R97_EARLY_CAP : Nat := 2 ^ 33 + 2 ^ 21

theorem load_r97_eq : 2 ^ 40 + R97_EARLY_CAP = LOAD_R97 := by
  unfold R97_EARLY_CAP LOAD_R97; decide

theorem exp_w_le_r97 : Real.exp (1 / 4096 - (1 / 4096) ^ 2 / 2) ≤ 1 + 1 / 4096 := by
  set x : ℝ := 1 / 4096 - (1 / 4096) ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; norm_num
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0, hx]; norm_num
  have hb := Real.exp_bound hx1 (n := 3) (by norm_num)
  have hb' := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg hx0] at hb'
  norm_num at hb'
  rw [hx]; norm_num; linarith

theorem cap_ratio_le_r97 (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 33) :
    (1 + ENNReal.ofReal (1 / 4096) * q) ^ Q / (1 + ENNReal.ofReal (1 / 4096)) ^ (R97_EARLY_CAP + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ 2 ^ 33 := by
    have h := ENNReal.toReal_mono (by norm_num) hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    simpa using h
  set n : ℕ := R97_EARLY_CAP + 1 with hn
  have hnum : (1 + ENNReal.ofReal (1 / 4096) * q) ^ Q = ENNReal.ofReal ((1 + qr / 4096) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hnum_le : (1 + qr / 4096) ^ Q ≤ Real.exp (2 ^ 21) := by
    calc (1 + qr / 4096) ^ Q ≤ Real.exp (qr / 4096) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (qr / 4096)]
      _ = Real.exp (Q * (qr / 4096)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 ^ 21) := by apply Real.exp_le_exp.mpr; nlinarith
  have hden : (1 + ENNReal.ofReal (1 / 4096)) ^ n = ENNReal.ofReal ((1 + 1 / 4096) ^ n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
  have hden_ge : Real.exp (n * (1 / 4096 - (1 / 4096) ^ 2 / 2)) ≤ (1 + 1 / 4096) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_w_le_r97 n
  have hdpos : 0 < ((1 : ℝ) + 1 / 4096) ^ n := by positivity
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + qr / 4096) ^ Q / (1 + 1 / 4096) ^ n
      ≤ Real.exp (2 ^ 21) / Real.exp (n * (1 / 4096 - (1 / 4096) ^ 2 / 2)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (2 ^ 21 - n * (1 / 4096 - (1 / 4096) ^ 2 / 2)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr
        rw [hn]; unfold R97_EARLY_CAP; push_cast; norm_num

theorem tail_cap_le_r97 {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 33) :
    Pr[fun x => R97_EARLY_CAP < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 4096)) ENNReal.ofReal_ne_top R97_EARLY_CAP).trans
    (cap_ratio_le_r97 Q q hq hQq)

theorem r97Cost_le_r97 {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P covered L R97_EARLY_CAP cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 33)
    (hC2 : Cov2Hyp P covered L R97_EARLY_CAP m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) := by
  refine (detGame_badH_le_avg P covered hmono adv Q L R97_EARLY_CAP cc θ hθ0 hθt).trans ?_
  refine add_le_add (add_le_add (mul_le_mul' le_rfl hMF) (tail_cap_le_r97 hFM hq hQq))
    (add_le_add (mul_le_mul' le_rfl (ev_sq_le_of_FM hFM)) (mul_le_mul' le_rfl hC2))

/-- `DetFMHyp` at `G = ZMod (2^97)` (`R = 97`), `Msg = Message`, `Q ≤ 2^127`:
    rate `q = (2 - p) / 2^97 ≤ 2^-96`, `Q · q ≤ 2^31`. -/
theorem detFMHyp_r97 {D : Type} (P : Prm (ZMod (2 ^ 95)) D)
    (hline : ∀ r i, P.line r i = r + (i : ZMod (2 ^ 95)))
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 95)⁻¹)
    (adv : Adv (ZMod (2 ^ 95)) ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) :
    DetFMHyp P adv Q L ((2 - P.accProb) / 2 ^ 95) ∧
      (2 - P.accProb) / 2 ^ 95 ≠ ⊤ ∧
      (2 - P.accProb) / 2 ^ 95 ≤ ((2 : ℝ≥0∞) ^ 94)⁻¹ ∧
      (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 95) ≤ 2 ^ 33 := by
  have hcardN : Fintype.card (ZMod (2 ^ 95)) = 2 ^ 95 := ZMod.card _
  have hcard : (Fintype.card (ZMod (2 ^ 95)) : ℝ≥0∞) = 2 ^ 95 := by
    rw [hcardN, Nat.cast_pow, Nat.cast_ofNat]
  have hq_le : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 95 ≤ ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
    calc (2 - P.accProb) / (2 : ℝ≥0∞) ^ 95
        ≤ 2 / (2 : ℝ≥0∞) ^ 95 := ENNReal.div_le_div_right tsub_le_self _
      _ = ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 95 = 2 * 2 ^ 94 by rw [← pow_succ'],
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hq_top : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 95 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hq_le
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 95) ≤ 2 ^ 33 := by
    calc (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 95)
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 94)⁻¹ := mul_le_mul' (by exact_mod_cast hQ) hq_le
      _ = 2 ^ 33 := by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 33 * 2 ^ 94 by rw [← pow_add],
            mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  refine ⟨?_, hq_top, hq_le, hQq⟩
  have hFM := detFMHyp_of_adaptiveEarlyHit P (1 : ZMod (2 ^ 95))
    (fun r i => by simpa using hline r i)
    (fun r => by rw [hr0 r, hcard]) adv Q L
  rwa [hcard] at hFM

/-! ### 3. Truncated `λ = 0` Pure-Quadratic `M167_2832` Constants, `MaxFormHyp`, `Cov2Hyp`, & `O5_m167` -/

/-- Worst-case per-query non-`H_msg` site cost `c_max = 1 / M_a + 2^-179 = (2^59 + 148) / (144 · 2^179)`,
    matching `SiteMass.cNum / SiteMass.cDen` with `2^-182` FRAC-bias slack (`0.9770992 · 2^-127`). -/
abbrev cNumM167 : Nat := 2 ^ 59 + 141
abbrev cDenM167 : Nat := 141 * 2 ^ 179

noncomputable def cMaxR : ℝ := (cNumM167 : ℝ) / (cDenM167 : ℝ)

noncomputable def cMax : ℝ≥0∞ := ENNReal.ofReal cMaxR

/-- Exact maximum `H_msg` acceptance rate `a_acc = HT_INST · |BgsChoice| · HMSG_MULT / 2^256`. -/
noncomputable def aAccR : ℝ :=
  ((HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT : Nat) : ℝ) / (2 : ℝ) ^ 256

/-- Total occupancy mean `MU_TOT_160 / 2^160` and high/BU/tail mean `MU_HI_160 / 2^160`. -/
noncomputable def muTotR : ℝ := (OccSummary160.MU_TOT_160 : ℝ) / (UNIT : ℝ)
noncomputable def muHiR : ℝ := (OccSummary160.MU_HI_160 : ℝ) / (UNIT : ℝ)

/-- Bound on the centered variance of clean-head coverage, scaled by `2^256`. -/
abbrev M2_LO_CAP_256 : Nat := 8577302995

noncomputable def m2LoCapR : ℝ := (M2_LO_CAP_256 : ℝ) / (2 : ℝ) ^ 256

noncomputable def muLoR : ℝ := ((1001 : ℝ) / 1000) * ((OccSummary160.MU_LO_160 : ℝ) / (UNIT : ℝ))

noncomputable def centerTR : ℝ := (10343737596075782709 : ℝ) / 3138550867693340381917894711603833208051177722232017256448

noncomputable def B_m167R : ℝ :=
  (cMaxR + aAccR * muLoR) / 2 + centerTR / 4 +
    ((cMaxR - aAccR * muLoR) ^ 2 + aAccR ^ 2 * m2LoCapR) / (4 * centerTR) +
    aAccR * muHiR

/-- Deterministic `B6` full second-moment bound `M2_B6_256 / 2^256` (for `Cov2Hyp`). -/
noncomputable def m2R : ℝ := (OccSummary160.M2_B6_256 : ℝ) / (2 : ℝ) ^ 256

theorem cMaxR_pos : 0 < cMaxR := by unfold cMaxR cNumM167 cDenM167; positivity
theorem cMaxR_nonneg : 0 ≤ cMaxR := cMaxR_pos.le
theorem aAccR_nonneg : 0 ≤ aAccR := by unfold aAccR; positivity
theorem muTotR_nonneg : 0 ≤ muTotR := by unfold muTotR; positivity
theorem muHiR_nonneg : 0 ≤ muHiR := by unfold muHiR; positivity
theorem m2LoCapR_nonneg : 0 ≤ m2LoCapR := by unfold m2LoCapR; positivity
theorem B_m167R_nonneg : 0 ≤ B_m167R := by
  unfold B_m167R
  have hc := cMaxR_pos
  have ha := aAccR_nonneg
  have hm := m2LoCapR_nonneg
  have hhi := muHiR_nonneg
  unfold centerTR muLoR
  positivity
theorem m2R_nonneg : 0 ≤ m2R := by unfold m2R; positivity

theorem cMax_mul_le_one {Q : Nat} (hQ : Q ≤ 2 ^ 127) : cMax * (Q : ℝ≥0∞) ≤ 1 := by
  unfold cMax
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul cMaxR_nonneg, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hQr : (Q : ℝ) ≤ (2 : ℝ) ^ 127 := by exact_mod_cast hQ
  refine (mul_le_mul_of_nonneg_left hQr cMaxR_nonneg).trans ?_
  unfold cMaxR cNumM167 cDenM167; push_cast; norm_num

/-- Coordinate-product coverage predicate on `Pos × BgsChoice` matching `VarDecomp.covDen`. -/
def covPair {Pos : Type} [DecidableEq Pos] (t : List (Pos × BgsChoice)) (x : Pos × BgsChoice) : Prop :=
  bgsCoveredList (VarDecomp.bodiesAt x.1 t) x.2

private theorem mem_bodiesAt_iff {Pos Body : Type} [DecidableEq Pos] (p : Pos) (b : Body) :
    ∀ l : List (Pos × Body), b ∈ VarDecomp.bodiesAt p l ↔ (p, b) ∈ l
  | [] => by simp [VarDecomp.bodiesAt]
  | (p', b') :: t => by
    unfold VarDecomp.bodiesAt
    by_cases h : p' = p
    · subst h; simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and, mem_bodiesAt_iff]
    · rw [if_neg h, mem_bodiesAt_iff]
      simp [Ne.symm h]

theorem covPair_mono {Pos : Type} [DecidableEq Pos]
    (l1 l2 : List (Pos × BgsChoice)) (x : Pos × BgsChoice)
    (hsub : ∀ y ∈ l1, y ∈ l2) (hc : covPair l1 x) : covPair l2 x :=
  bgsCoveredList_mono _ _ _ (fun b hb =>
    (mem_bodiesAt_iff x.1 b l2).mpr (hsub (x.1, b) ((mem_bodiesAt_iff x.1 b l1).mp hb))) hc

theorem sampleList_r97_eq_varDecomp {α : Type} (d : ProbComp α) :
    ∀ n : Nat, ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList d n = VarDecomp.sampleList d n
  | 0 => rfl
  | n + 1 => by
    show (d >>= fun x => ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList d n >>= fun xs => pure (x :: xs)) =
         (d >>= fun x => VarDecomp.sampleList d n >>= fun xs => pure (x :: xs))
    rw [sampleList_r97_eq_varDecomp d n]

theorem cov_eq_covDen {G Pos : Type} [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice) (t : List (Pos × BgsChoice)) :
    cov P covPair t = covDen posD sampleBgsChoice bgsCoveredList t := by
  unfold cov covDen; rw [hdist]
  rfl

theorem Ycov_eq_accProb_mul_cov {G D : Type} (P : Prm G D) (covered : List D → D → Prop) (t : List D) :
    Ycov P covered t = P.accProb * cov P covered t := by
  unfold Ycov Prm.accProb cov
  rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
  simp

/-! ### 3a. Clean-Head (`q ≤ 17`, Direct) vs High/BU Firewall Split -/

/-- List-indexed direct coverage (`ForgeDirectFrom` on `hist[i]`). -/
def ForgeDirectList (hist : List BgsChoice) (t : BgsChoice) : Prop :=
  ForgeDirectFrom (fun i : Fin hist.length => hist[i]) t 0

/-- List-indexed break-up event (`BU` on `hist[i]`). -/
def BUList (hist : List BgsChoice) : Prop :=
  BU (fun i : Fin hist.length => hist[i])

/-- Clean-head coverage (`q ≤ Q_SPLIT = 17` and direct coverage). -/
def bgsCovLo (hist : List BgsChoice) (t : BgsChoice) : Prop :=
  hist.length ≤ Q_SPLIT ∧ ForgeDirectList hist t

/-- High-load (`q > Q_SPLIT`) or break-up (`BU`) coverage. -/
def bgsCovHi (hist : List BgsChoice) (t : BgsChoice) : Prop :=
  (Q_SPLIT < hist.length ∧ bgsCoveredList hist t) ∨ (BUList hist ∧ bgsCoveredList hist t)

private theorem forgeDirectFrom_iff_of_bij {I J : Type*} (e : I ≃ J)
    {H₁ : I → BgsChoice} {H₂ : J → BgsChoice} (heq : ∀ i, H₁ i = H₂ (e i)) (t : BgsChoice) :
    ForgeDirectFrom H₁ t 0 ↔ ForgeDirectFrom H₂ t 0 := by
  unfold ForgeDirectFrom OccFirewall.coveredGLDirect OccFirewall.covered11
  refine and_congr (forall_congr' fun r => imp_congr_right fun _ => forall_congr' fun d => or_congr ?_ ?_)
    (forall_congr' fun j => ?_)
  · exact ⟨fun ⟨i, h1, h2⟩ => ⟨e i, heq i ▸ h1, heq i ▸ h2⟩,
           fun ⟨j, h1, h2⟩ => ⟨e.symm j, by simpa [heq] using h1, by simpa [heq] using h2⟩⟩
  · exact forall_congr' fun x => imp_congr_right fun _ =>
      ⟨fun ⟨i, h1⟩ => ⟨e i, heq i ▸ h1⟩, fun ⟨j, h1⟩ => ⟨e.symm j, by simpa [heq] using h1⟩⟩
  · exact ⟨fun ⟨i, h1, h2⟩ => ⟨e i, heq i ▸ h1, heq i ▸ h2⟩,
           fun ⟨j, h1, h2⟩ => ⟨e.symm j, by simpa [heq] using h1, by simpa [heq] using h2⟩⟩

private theorem bu_iff_of_bij {I J : Type*} (e : I ≃ J)
    {H₁ : I → BgsChoice} {H₂ : J → BgsChoice} (heq : ∀ i, H₁ i = H₂ (e i)) :
    BU H₁ ↔ BU H₂ := by
  unfold BU PS OccFirewall.PairSurj
  refine exists_congr fun s => exists_congr fun x => forall_congr' fun y => ?_
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨e i, by simpa [heq] using h1, by simpa [heq] using h2⟩,
         fun ⟨j, h1, h2⟩ => ⟨e.symm j, by simpa [heq] using h1, by simpa [heq] using h2⟩⟩

theorem forgeDirectList_ofFn_iff {q : Nat} (H : Fin q → BgsChoice) (t : BgsChoice) :
    ForgeDirectList (List.ofFn H) t ↔ ForgeDirectFrom H t 0 := by
  unfold ForgeDirectList
  let e : Fin (List.ofFn H).length ≃ Fin q := finCongr (List.length_ofFn (f := H))
  exact forgeDirectFrom_iff_of_bij e (fun i => by simp [e]; rfl) t

theorem buList_ofFn_iff {q : Nat} (H : Fin q → BgsChoice) :
    BUList (List.ofFn H) ↔ BU H := by
  unfold BUList
  let e : Fin (List.ofFn H).length ≃ Fin q := finCongr (List.length_ofFn (f := H))
  exact bu_iff_of_bij e (fun i => by simp [e]; rfl)

theorem buList_cons {x : BgsChoice} {l : List BgsChoice} (h : BUList l) : BUList (x :: l) := by
  rcases h with ⟨s, a, ha⟩
  refine ⟨s, a, fun y => ?_⟩
  obtain ⟨i, h1, h2⟩ := ha y
  exact ⟨i.succ, h1, h2⟩

theorem bgsCovHi_cons (x : BgsChoice) (l : List BgsChoice) (t : BgsChoice) (h : bgsCovHi l t) :
    bgsCovHi (x :: l) t := by
  have hcov : bgsCoveredList l t → bgsCoveredList (x :: l) t :=
    bgsCoveredList_mono l (x :: l) t fun _ hy => List.mem_cons_of_mem x hy
  rcases h with ⟨hlen, hc⟩ | ⟨hbu, hc⟩
  · exact Or.inl ⟨by simp; omega, hcov hc⟩
  · exact Or.inr ⟨buList_cons hbu, hcov hc⟩

theorem bgsCovHi_nil (t : BgsChoice) : ¬ bgsCovHi [] t := by
  rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;> exact bgsCoveredList_nil t hc

theorem bgsCovLo_nil (t : BgsChoice) : ¬ bgsCovLo [] t := by
  rintro ⟨_, _, h11⟩
  obtain ⟨i, _⟩ := h11 ⟨0, by decide⟩
  exact i.elim0

theorem bgsCoveredList_split (hist : List BgsChoice) (t : BgsChoice) (hcov : bgsCoveredList hist t) :
    bgsCovLo hist t ∨ bgsCovHi hist t := by
  by_cases hlen : hist.length ≤ Q_SPLIT
  · let H : Fin hist.length → BgsChoice := fun i => hist[i]
    have hof : List.ofFn H = hist := List.ofFn_getElem
    have hcovH : bgsCovered H t := (bgsCoveredList_ofFn_iff H t).mp (hof.symm ▸ hcov)
    rcases bgsCovered_partition_disjoint H t hcovH with ⟨_, hdir⟩ | ⟨s, hps, _⟩
    · exact Or.inl ⟨hlen, hdir⟩
    · exact Or.inr (Or.inr ⟨⟨s, hps⟩, hcov⟩)
  · exact Or.inr (Or.inl ⟨Nat.lt_of_not_ge hlen, hcov⟩)

section ProbRatBridge
attribute [local instance 10] Classical.propDecidable

private theorem ev_sampleBgsChoice_ofRat' {f : BgsChoice → ℚ} (hf : ∀ b, 0 ≤ f b) :
    expectedValue sampleBgsChoice (fun b => ENNReal.ofReal (f b : ℝ)) =
      ENNReal.ofReal ((umean BgsChoice f : ℚ) : ℝ) := by
  rw [expectedValue_def]
  simp_rw [probOutput_sampleBgsChoice, tsum_fintype]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun b _ => by exact_mod_cast hf b)]
  have hcard : (0 : ℝ) < (Fintype.card BgsChoice : ℝ) := by
    have : 0 < Fintype.card BgsChoice := Fintype.card_pos
    exact_mod_cast this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hcard,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hcard.le)]
  congr 1
  unfold umean
  rw [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, inv_mul_eq_div]

private theorem ev_sampleList_bgs_ofRat' :
    ∀ (q : Nat) {g : List BgsChoice → ℚ}, (∀ l, 0 ≤ g l) →
      expectedValue (VarDecomp.sampleList sampleBgsChoice q) (fun l => ENNReal.ofReal (g l : ℝ)) =
        ENNReal.ofReal ((umean (Fin q → BgsChoice) (fun H => g (List.ofFn H)) : ℚ) : ℝ)
  | 0, g, _ => by
    rw [ev_sampleList_zero]
    have huniq : umean (Fin 0 → BgsChoice) (fun H => g (List.ofFn H)) = g [] := by
      have hc : umean (Fin 0 → BgsChoice) (fun _ => g []) = g [] := umean_const _ _
      refine (umean_congr fun H => ?_).trans hc
      rw [List.ofFn_zero]
    rw [huniq]
  | q + 1, g, hg => by
    rw [ev_sampleList_succ]
    have hinner : ∀ x : BgsChoice,
        expectedValue (VarDecomp.sampleList sampleBgsChoice q) (fun xs => ENNReal.ofReal (g (x :: xs) : ℝ)) =
        ENNReal.ofReal ((umean (Fin q → BgsChoice) (fun Hs => g (x :: List.ofFn Hs)) : ℚ) : ℝ) :=
      fun x => ev_sampleList_bgs_ofRat' q (fun xs => hg (x :: xs))
    simp_rw [hinner]
    rw [ev_sampleBgsChoice_ofRat' (fun x => umean_nonneg fun Hs => hg _)]
    refine congrArg ENNReal.ofReal (congrArg Rat.cast ?_)
    let eCons : (Fin (q + 1) → BgsChoice) ≃ BgsChoice × (Fin q → BgsChoice) :=
      { toFun := fun H => (H 0, fun i => H i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun H => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨x, xs⟩ => Prod.ext rfl (by funext i; rfl) }
    rw [← umean_equiv eCons.symm, umean_prod]
    exact umean_congr fun x => umean_congr fun xs => by
      change g (x :: List.ofFn xs) = g (List.ofFn (Fin.cons x xs))
      rw [List.ofFn_succ]; rfl

private theorem cfun_eq_umean_gen (covP : List BgsChoice → BgsChoice → Prop) (l : List BgsChoice) :
    cfun sampleBgsChoice covP l =
      ENNReal.ofReal ((umean BgsChoice (fun t => if covP l t then (1 : ℚ) else 0) : ℚ) : ℝ) := by
  unfold cfun
  have hpt : (fun b => VarDecomp.ind (covP l b)) =
      fun b => ENNReal.ofReal (((if covP l b then (1 : ℚ) else 0) : ℚ) : ℝ) := by
    funext b; unfold VarDecomp.ind
    by_cases h : covP l b
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; simp
  rw [hpt]
  exact ev_sampleBgsChoice_ofRat' (fun _ => by split_ifs <;> norm_num)

theorem cover1R_eq_umean_gen (covP : List BgsChoice → BgsChoice → Prop) (q : Nat) :
    cover1R sampleBgsChoice covP q =
      ((umean (Fin q → BgsChoice) fun H =>
        umean BgsChoice fun t => if covP (List.ofFn H) t then (1 : ℚ) else 0) : ℝ) := by
  unfold cover1R cover1
  rw [show cfun sampleBgsChoice covP =
      fun l => ENNReal.ofReal ((umean BgsChoice (fun t => if covP l t then (1 : ℚ) else 0) : ℚ) : ℝ)
      from funext (cfun_eq_umean_gen covP)]
  rw [ev_sampleList_bgs_ofRat' q (fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)]
  rw [ENNReal.toReal_ofReal (by exact_mod_cast umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)]

theorem pairCoverR_eq_umean_gen (covP : List BgsChoice → BgsChoice → Prop) (q : Nat) :
    pairCoverR sampleBgsChoice covP q =
      ((umean (Fin q → BgsChoice) fun H =>
        (umean BgsChoice fun t => if covP (List.ofFn H) t then (1 : ℚ) else 0) ^ 2) : ℝ) := by
  unfold pairCoverR pairCover
  have hsq : ∀ l : List BgsChoice,
      cfun sampleBgsChoice covP l ^ 2 =
      ENNReal.ofReal (((umean BgsChoice (fun t => if covP l t then (1 : ℚ) else 0) ^ 2 : ℚ) : ℝ)) := fun l => by
    rw [cfun_eq_umean_gen, ← ENNReal.ofReal_pow (by exact_mod_cast umean_nonneg fun _ => by split_ifs <;> norm_num)]
    congr 1; push_cast; rfl
  simp_rw [hsq]
  rw [ev_sampleList_bgs_ofRat' q (fun _ => sq_nonneg _)]
  rw [ENNReal.toReal_ofReal (by exact_mod_cast umean_nonneg fun _ => sq_nonneg _)]

/-- **Certified High/BU/Tail Mean (`OccSummary160.MU_HI_160`):**
    For any uniform surviving-position distribution `posD` with `|Pos| ≥ M_PR`,
    `E[covDen posD sampleBgsChoice bgsCovHi] ≤ MU_HI_160 / 2^160`. -/
theorem occ_mean_hi_le {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) :
    expectedValue (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
        (covDen posD sampleBgsChoice bgsCovHi) ≤
      ENNReal.ofReal muHiR := by
  have h1 : 1 ≤ Fintype.card Pos := le_trans (by unfold M_PR; decide) hN
  rw [mean_covDen_eq posD sampleBgsChoice bgsCovHi hpos h1 LOAD_R97]
  apply ENNReal.ofReal_le_ofReal
  refine avg_occ_mean_hi_le hN
    (cover1R_mono_of_cons sampleBgsChoice bgsCovHi_cons)
    (cover1R_zero sampleBgsChoice bgsCovHi_nil)
    (cover1R_nonneg sampleBgsChoice)
    (cover1R_le_one sampleBgsChoice) ?_ ?_
  · intro q _ hq
    rw [cover1R_eq_umean_gen bgsCovHi q]
    have hiff : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
        bgsCovHi (List.ofFn H) t ↔ BU H ∧ bgsCovered H t := fun H t => by
      unfold bgsCovHi
      rw [List.length_ofFn, buList_ofFn_iff, bgsCoveredList_ofFn_iff]
      have hnot : ¬ (Q_SPLIT < q) := by omega
      simp [hnot]
    have hcongr : umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice fun t => if bgsCovHi (List.ofFn H) t then (1 : ℚ) else 0) =
        umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) :=
      umean_congr fun H => umean_congr fun t => if_congr (hiff H t) rfl rfl
    rw [hcongr]
    have hq_cut : q ≤ Q_CUT := le_trans hq (by decide)
    have hle : ((umean (Fin q → BgsChoice) fun H =>
          umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0 : ℚ) : ℝ) ≤
        (((buRow q : ℚ) / (UNIT : ℚ) : ℚ) : ℝ) := by exact_mod_cast umean_bu_cov_le hq_cut
    simpa only [Rat.cast_div, Rat.cast_natCast] using hle
  · intro q hq_gt hq_cut
    rw [cover1R_eq_umean_gen bgsCovHi q]
    have hiff : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
        bgsCovHi (List.ofFn H) t ↔ bgsCovered H t := fun H t => by
      unfold bgsCovHi
      rw [List.length_ofFn, buList_ofFn_iff, bgsCoveredList_ofFn_iff]
      constructor
      · rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;> exact hc
      · intro hc; exact Or.inl ⟨hq_gt, hc⟩
    have hcongr : umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice fun t => if bgsCovHi (List.ofFn H) t then (1 : ℚ) else 0) =
        umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) :=
      umean_congr fun H => umean_congr fun t => if_congr (hiff H t) rfl rfl
    rw [hcongr]
    have hle : ((umean (Fin q → BgsChoice) fun H =>
          umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0 : ℚ) : ℝ) ≤
        ((((diagTbl q 0 : ℚ) + (buRow q : ℚ)) / (UNIT : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast umean_bgsCovered_le hq_cut
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast] using hle

/-- Clean-head mean bound for ANY `M_PR ≤ m ≤ HT_INST` (`≤ 1.001 · MU_LO_160 / UNIT`). -/
theorem avg_cover1_bgsCovLo_le {m : Nat} (hlo : M_PR ≤ m) (hhi : m ≤ HT_INST) :
    ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (m : ℝ)) LOAD_R97
        (cover1R sampleBgsChoice bgsCovLo) ≤
      ((1001 : ℝ) / 1000) * ((MU_LO_160 : ℝ) / (UNIT : ℝ)) := by
  rw [avg_eq_sum_binom]
  have hQ_le : Q_SPLIT + 1 ≤ LOAD_R97 + 1 := by decide
  have htrunc : ∑ k ∈ Finset.range (LOAD_R97 + 1),
        binomPmfR (1 / (m : ℝ)) LOAD_R97 k * cover1R sampleBgsChoice bgsCovLo k =
      ∑ i ∈ Finset.range Q_SPLIT,
        binomPmfR (1 / (m : ℝ)) LOAD_R97 (i + 1) * cover1R sampleBgsChoice bgsCovLo (i + 1) := by
    rw [← Finset.sum_subset (Finset.range_mono hQ_le)]
    · rw [Finset.sum_range_succ', cover1R_zero sampleBgsChoice bgsCovLo_nil, mul_zero, add_zero]
    · intro k _ hnk
      have hgt : Q_SPLIT < k := by rw [Finset.mem_range] at hnk; omega
      have hzero : cover1R sampleBgsChoice bgsCovLo k = 0 :=
        cover1R_eq_zero_of_gt sampleBgsChoice (fun _ _ hlt h => (not_lt.mpr h.1) hlt) hgt
      rw [hzero, mul_zero]
  rw [htrunc]
  have hterm : ∀ i ∈ Finset.range Q_SPLIT,
      binomPmfR (1 / (m : ℝ)) LOAD_R97 (i + 1) * cover1R sampleBgsChoice bgsCovLo (i + 1) ≤
      ((1001 : ℝ) / 1000) *
        (binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * cover1R sampleBgsChoice bgsCovLo (i + 1)) := by
    intro i hi
    have hiq : i + 1 ≤ Q_SPLIT := Finset.mem_range.mp hi
    have hkL : i + 1 ≤ LOAD_R97 := le_trans hiq (by decide)
    have hbm := binom_load_m_le hlo hhi hkL
    have hfac_le : (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) ≤ (1001 : ℝ) / 1000 := by
      split_ifs <;> norm_num
    have hpmf : binomPmfR (1 / (m : ℝ)) LOAD_R97 (i + 1) ≤
        ((1001 : ℝ) / 1000) * binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) := by
      unfold binomPmfR
      have hbase_nn : 0 ≤ (1 / (M_PR : ℝ)) ^ (i + 1) * (1 - 1 / (M_PR : ℝ)) ^ (LOAD_R97 - (i + 1)) := by
        have h1mp : 0 ≤ 1 - 1 / (M_PR : ℝ) := by unfold M_PR; norm_num
        exact mul_nonneg (pow_nonneg (by unfold M_PR; positivity) _) (pow_nonneg h1mp _)
      have h1 : (1 / (m : ℝ)) ^ (i + 1) * (1 - 1 / (m : ℝ)) ^ (LOAD_R97 - (i + 1)) ≤
          ((1001 : ℝ) / 1000) * ((1 / (M_PR : ℝ)) ^ (i + 1) * (1 - 1 / (M_PR : ℝ)) ^ (LOAD_R97 - (i + 1))) :=
        hbm.trans (mul_le_mul_of_nonneg_right hfac_le hbase_nn)
      have hc_nn : (0 : ℝ) ≤ (LOAD_R97.choose (i + 1) : ℝ) := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
      linarith
    have hcov_nn : 0 ≤ cover1R sampleBgsChoice bgsCovLo (i + 1) := cover1R_nonneg _ _
    have h3 := mul_le_mul_of_nonneg_right hpmf hcov_nn
    linarith
  calc ∑ i ∈ Finset.range Q_SPLIT,
        binomPmfR (1 / (m : ℝ)) LOAD_R97 (i + 1) * cover1R sampleBgsChoice bgsCovLo (i + 1)
      ≤ ∑ i ∈ Finset.range Q_SPLIT, ((1001 : ℝ) / 1000) *
          (binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * cover1R sampleBgsChoice bgsCovLo (i + 1)) :=
        Finset.sum_le_sum hterm
    _ = ((1001 : ℝ) / 1000) * ∑ i ∈ Finset.range Q_SPLIT,
          binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * cover1R sampleBgsChoice bgsCovLo (i + 1) := by
        rw [Finset.mul_sum]
    _ ≤ ((1001 : ℝ) / 1000) * ((MU_LO_160 : ℝ) / (UNIT : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_binom_lo_le (cover1R_nonneg sampleBgsChoice) ?_) (by norm_num)
        intro q _ hq
        rw [cover1R_eq_umean_gen bgsCovLo q]
        have hiff : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
            bgsCovLo (List.ofFn H) t ↔ ForgeDirectFrom H t 0 := fun H t => by
          unfold bgsCovLo
          rw [List.length_ofFn, forgeDirectList_ofFn_iff]
          simp [hq]
        have hcongr : umean (Fin q → BgsChoice) (fun H =>
              umean BgsChoice fun t => if bgsCovLo (List.ofFn H) t then (1 : ℚ) else 0) =
            umean (Fin q → BgsChoice) (fun H =>
              umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) :=
          umean_congr fun H => umean_congr fun t => if_congr (hiff H t) rfl rfl
        rw [hcongr]
        have hq_cut : q ≤ Q_CUT := le_trans hq (by decide)
        have h0 := umean_forgeDirectFrom_0_le OccDPBridge.glLocal0 OccDPBridge.glLocalM q
        rw [← diagTbl_eq_diagVal hq_cut (Or.inl rfl)] at h0
        have hle : ((umean (Fin q → BgsChoice) fun H =>
              umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0 : ℚ) : ℝ) ≤
            (((diagTbl q 0 : ℚ) / (UNIT : ℚ) : ℚ) : ℝ) := by exact_mod_cast h0
        simpa only [Rat.cast_div, Rat.cast_natCast] using hle

/-- **Clean-Head Pair-DP Second-Moment Contract (`PairLoHyp`):**
    Satisfied directly by `PairDPSummary` via `pairLoHyp_of_pairCoverDirect` below! -/
def PairLoHyp (m2LoR : ℝ) : Prop :=
  ∀ {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos),
    (∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) →
    M_PR ≤ Fintype.card Pos → Fintype.card Pos ≤ HT_INST →
    expectedValue (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
      (fun t => covDen posD sampleBgsChoice bgsCovLo t ^ 2) ≤ ENNReal.ofReal
        (ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (Fintype.card Pos : ℝ))
          LOAD_R97 (cover1R sampleBgsChoice bgsCovLo) ^ 2 + m2LoR)

/-- Ready-made bridge from `PairDPSummary`'s `q = 1..Q_SPLIT` per-`q` `pairCoverDirect` bound
    directly to `PairLoHyp m2LoR` (zero `ProbComp` work needed in `PairDPSummary`!). -/
theorem pairLoHyp_of_pairCoverDirect {pairBound : Nat → ℝ} {ep2LoR m2LoR : ℝ}
    (hpair_le : ∀ q, 1 ≤ q → q ≤ Q_SPLIT →
      ((umean (Fin q → BgsChoice) fun H =>
        (umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) ^ 2 : ℚ) : ℝ) ≤
        pairBound q)
    (hsum : ∑ i ∈ Finset.range Q_SPLIT,
      (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) *
        binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * pairBound (i + 1) ≤ ep2LoR)
    (hcomb : ((1 : ℝ) / 1000000) * (((1001 : ℝ) / 1000) * ((MU_LO_160 : ℝ) / (UNIT : ℝ))) ^ 2 +
      (1 / (M_PR : ℝ)) * ep2LoR ≤ m2LoR) :
    PairLoHyp m2LoR := by
  intro Pos _ _ posD hpos hN hN_le
  set N := Fintype.card Pos
  have hN2 : 2 ≤ N := le_trans (by unfold M_PR; decide) hN
  have hQ1 : 1 ≤ Q_SPLIT := by decide
  have hK : ∀ l b, Q_SPLIT < l.length → ¬ bgsCovLo l b := fun _ _ hlt h => (not_lt.mpr h.1) hlt
  refine (secondMoment_covDen_trunc_le posD sampleBgsChoice bgsCovLo hpos hN2 hQ1 hK LOAD_R97).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmpr_pos : (0 : ℝ) < (M_PR : ℝ) := by unfold M_PR; positivity
  have hp0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have hp1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (show 1 ≤ N by omega)
  have havg1_nn : 0 ≤ ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
      (cover1R sampleBgsChoice bgsCovLo) := VarDecomp.avg_nonneg' hp0 hp1 LOAD_R97 (cover1R_nonneg sampleBgsChoice)
  have havg1_le := avg_cover1_bgsCovLo_le hN hN_le
  have havg1_sq : ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
      (cover1R sampleBgsChoice bgsCovLo) ^ 2 ≤
      (((1001 : ℝ) / 1000) * ((MU_LO_160 : ℝ) / (UNIT : ℝ))) ^ 2 :=
    pow_le_pow_left₀ havg1_nn havg1_le 2
  have hpowK : ((1 - 1 / (N : ℝ))⁻¹) ^ (2 * Q_SPLIT - 1) ≤ (1000001 : ℝ) / 1000000 :=
    inv_one_sub_pow_le hN (by decide)
  have hterm1 : ((1 - 1 / (N : ℝ))⁻¹) ^ (2 * Q_SPLIT - 1) *
      ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
        (cover1R sampleBgsChoice bgsCovLo) ^ 2 ≤
      ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
          (cover1R sampleBgsChoice bgsCovLo) ^ 2 +
        ((1 : ℝ) / 1000000) * (((1001 : ℝ) / 1000) * ((MU_LO_160 : ℝ) / (UNIT : ℝ))) ^ 2 := by
    have ha := mul_le_mul_of_nonneg_right hpowK (sq_nonneg
      (ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
        (cover1R sampleBgsChoice bgsCovLo)))
    have hb := mul_le_mul_of_nonneg_left havg1_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    linarith
  have havg2_nn : 0 ≤ ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
      (pairCoverR sampleBgsChoice bgsCovLo) := VarDecomp.avg_nonneg' hp0 hp1 LOAD_R97 (pairCoverR_nonneg sampleBgsChoice)
  have havg2_le : ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
      (pairCoverR sampleBgsChoice bgsCovLo) ≤ ep2LoR := by
    rw [avg_eq_sum_binom]
    have hQ_le : Q_SPLIT + 1 ≤ LOAD_R97 + 1 := by decide
    have htrunc : ∑ k ∈ Finset.range (LOAD_R97 + 1),
          binomPmfR (1 / (N : ℝ)) LOAD_R97 k * pairCoverR sampleBgsChoice bgsCovLo k =
        ∑ i ∈ Finset.range Q_SPLIT,
          binomPmfR (1 / (N : ℝ)) LOAD_R97 (i + 1) * pairCoverR sampleBgsChoice bgsCovLo (i + 1) := by
      rw [← Finset.sum_subset (Finset.range_mono hQ_le)]
      · rw [Finset.sum_range_succ', VarDecomp.pairCoverR_zero sampleBgsChoice bgsCovLo_nil, mul_zero, add_zero]
      · intro k _ hnk
        have hgt : Q_SPLIT < k := by rw [Finset.mem_range] at hnk; omega
        rw [pairCoverR_eq_zero_of_gt sampleBgsChoice hK hgt, mul_zero]
    rw [htrunc]
    refine (Finset.sum_le_sum fun i hi => ?_).trans hsum
    have hiq : i + 1 ≤ Q_SPLIT := Finset.mem_range.mp hi
    have hkL : i + 1 ≤ LOAD_R97 := le_trans hiq (by decide)
    have hpmf : binomPmfR (1 / (N : ℝ)) LOAD_R97 (i + 1) ≤
        (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) * binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) := by
      unfold binomPmfR
      have h1 := binom_load_m_le hN hN_le hkL
      have hc_nn : (0 : ℝ) ≤ (LOAD_R97.choose (i + 1) : ℝ) := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
      linarith
    have hpc : pairCoverR sampleBgsChoice bgsCovLo (i + 1) ≤ pairBound (i + 1) := by
      rw [pairCoverR_eq_umean_gen bgsCovLo (i + 1)]
      have hiff : ∀ (H : Fin (i + 1) → BgsChoice) (t : BgsChoice),
          bgsCovLo (List.ofFn H) t ↔ ForgeDirectFrom H t 0 := fun H t => by
        unfold bgsCovLo; rw [List.length_ofFn, forgeDirectList_ofFn_iff]; simp [hiq]
      have hcongr : umean (Fin (i + 1) → BgsChoice) (fun H =>
            (umean BgsChoice fun t => if bgsCovLo (List.ofFn H) t then (1 : ℚ) else 0) ^ 2) =
          umean (Fin (i + 1) → BgsChoice) (fun H =>
            (umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) ^ 2) :=
        umean_congr fun H => by rw [umean_congr fun t => if_congr (hiff H t) rfl rfl]
      rw [hcongr]
      exact hpair_le (i + 1) (by omega) hiq
    have hpmf_rhs_nn : 0 ≤ (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) *
        binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) := by
      have h1mp : 0 ≤ 1 - 1 / (M_PR : ℝ) := by unfold M_PR; norm_num
      have hfac_nn : 0 ≤ (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) := by split_ifs <;> norm_num
      unfold binomPmfR
      exact mul_nonneg hfac_nn (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by unfold M_PR; positivity) _))
        (pow_nonneg h1mp _))
    exact mul_le_mul hpmf hpc (pairCoverR_nonneg _ _) hpmf_rhs_nn
  have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 1 / (M_PR : ℝ) :=
    one_div_le_one_div_of_le hmpr_pos (by exact_mod_cast hN)
  have hterm2 : (1 / (N : ℝ)) * ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (N : ℝ)) LOAD_R97
      (pairCoverR sampleBgsChoice bgsCovLo) ≤ (1 / (M_PR : ℝ)) * ep2LoR :=
    mul_le_mul hinv_le havg2_le havg2_nn (by positivity)
  linarith

end ProbRatBridge

/-- **Truncated `λ = 0` Pure-Quadratic `MaxFormHyp` (`M167_2832`, `S = 2,824 B`):**
    `E[max cMax (aAcc · cov)] ≤ cMax + (aAcc² / (4 · cMax)) · m2LoCap + aAcc · μ_hi = B_m167R`. -/
theorem maxFormHyp_m167 {G Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) (hN_le : Fintype.card Pos ≤ HT_INST)
    (hacc : P.accProb ≤ ENNReal.ofReal aAccR)
    (hPair : PairLoHyp m2LoCapR) :
    MaxFormHyp P covPair (2 ^ 40) R97_EARLY_CAP cMax (ENNReal.ofReal B_m167R) := by
  unfold MaxFormHyp
  rw [load_r97_eq, hdist, sampleList_r97_eq_varDecomp]
  have hmono : ∀ t, max cMax (Ycov P covPair t) ≤
      max (ENNReal.ofReal cMaxR) (ENNReal.ofReal aAccR * covDen posD sampleBgsChoice bgsCoveredList t) := fun t => by
    rw [Ycov_eq_accProb_mul_cov, cov_eq_covDen P posD hdist t]
    exact max_le_max_left _ (mul_le_mul' hacc le_rfl)
  refine (expectedValue_mono _ hmono).trans ?_
  let d := VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97
  let low := covDen posD sampleBgsChoice bgsCovLo
  let high := covDen posD sampleBgsChoice bgsCovHi
  let m := ShrincsGolfCandidate.Fable.T1.NegAssoc.avg (1 / (Fintype.card Pos : ℝ))
    LOAD_R97 (cover1R sampleBgsChoice bgsCovLo)
  have hm0 : 0 ≤ m := by
    have hN1 : 1 ≤ Fintype.card Pos := le_trans (by decide : 1 ≤ M_PR) hN
    have hn : (0 : ℝ) < Fintype.card Pos := by exact_mod_cast (show 0 < Fintype.card Pos by omega)
    have hp : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast hN1
    exact VarDecomp.avg_nonneg' (by positivity) hp LOAD_R97 (cover1R_nonneg _)
  have hmU : m ≤ muLoR := avg_cover1_bgsCovLo_le hN hN_le
  have hmeans : expectedValue d (fun x => ENNReal.ofReal aAccR * low x) =
      ENNReal.ofReal (aAccR * m) := by
    rw [VarDecomp.ev_const_mul, VarDecomp.mean_covDen_eq posD sampleBgsChoice bgsCovLo hpos
        (le_trans (by decide : 1 ≤ M_PR) hN), ENNReal.ofReal_mul aAccR_nonneg]
  have hsecond : expectedValue d (fun x => (ENNReal.ofReal aAccR * low x) ^ 2) ≤
      ENNReal.ofReal ((aAccR * m) ^ 2 + aAccR ^ 2 * m2LoCapR) := by
    simp only [mul_pow, VarDecomp.ev_const_mul]
    have bound : expectedValue d (fun x => (low x) ^ 2) ≤
        ENNReal.ofReal (m ^ 2 + m2LoCapR) := hPair posD hpos hN hN_le
    calc _ ≤ ENNReal.ofReal aAccR ^ 2 * ENNReal.ofReal (m ^ 2 + m2LoCapR) :=
          mul_le_mul' le_rfl bound
      _ = _ := by
        rw [← ENNReal.ofReal_pow aAccR_nonneg, ← ENNReal.ofReal_mul (sq_nonneg aAccR)]
        congr 1
        ring
  have hfinite (x : List (Pos × BgsChoice)) : ENNReal.ofReal aAccR * low x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (by norm_num) (VarDecomp.covDen_le_one posD sampleBgsChoice bgsCovLo x))
  have hcent := CenteredMax.expected_max_centered d
    (fun x => ENNReal.ofReal aAccR * low x) cMaxR_nonneg
    (show 0 < centerTR by unfold centerTR; positivity) (mul_nonneg aAccR_nonneg hm0)
    (mul_le_mul_of_nonneg_left hmU aAccR_nonneg)
    (show 0 ≤ aAccR ^ 2 * m2LoCapR by have := m2LoCapR_nonneg; positivity)
    hfinite hmeans hsecond
  have hsplit (x : List (Pos × BgsChoice)) :
      max (ENNReal.ofReal cMaxR)
          (ENNReal.ofReal aAccR * covDen posD sampleBgsChoice bgsCoveredList x) ≤
        max (ENNReal.ofReal cMaxR) (ENNReal.ofReal aAccR * low x) + ENNReal.ofReal aAccR * high x := by
    have hb := covDen_le_add posD sampleBgsChoice bgsCoveredList bgsCovLo bgsCovHi bgsCoveredList_split x
    apply max_le
    · exact (le_max_left _ _).trans le_self_add
    · exact (mul_le_mul' le_rfl hb).trans (by
        rw [mul_add]
        exact add_le_add (le_max_right _ _) le_rfl)
  refine (expectedValue_mono d hsplit).trans ?_
  rw [expectedValue_add, VarDecomp.ev_const_mul]
  refine (add_le_add hcent (mul_le_mul' le_rfl (occ_mean_hi_le posD hpos hN))).trans ?_
  unfold B_m167R
  rw [← ENNReal.ofReal_mul aAccR_nonneg, ← ENNReal.ofReal_add _ (mul_nonneg aAccR_nonneg muHiR_nonneg)]
  have := cMaxR_nonneg
  have := aAccR_nonneg
  have := m2LoCapR_nonneg
  unfold centerTR muLoR
  positivity

/-- **Pure-Additive `Cov2Hyp` (`M167_2832`):** directly from `OccComplete.occ_cov2_le`. -/
theorem cov2Hyp_m167 {G Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) :
    Cov2Hyp P covPair (2 ^ 40) R97_EARLY_CAP (ENNReal.ofReal m2R) := by
  unfold Cov2Hyp
  rw [load_r97_eq, hdist, sampleList_r97_eq_varDecomp]
  have hcongr : (fun t => cov P covPair t ^ 2) =
      fun t => covDen posD sampleBgsChoice bgsCoveredList t ^ 2 :=
    funext fun t => by rw [cov_eq_covDen P posD hdist t]
  rw [hcongr]
  exact occ_cov2_le posD hpos hN

/-- 2-piece constant AM-GM parameter `θ`: `2^-44` for `Q ≤ 2^80`, `2^-101` for `Q > 2^80`. -/
noncomputable def thetaM167 (Q : Nat) : ℝ≥0∞ :=
  if Q ≤ 2 ^ 80 then ((2 : ℝ≥0∞) ^ 45)⁻¹ else ((2 : ℝ≥0∞) ^ 101)⁻¹

theorem thetaM167_ne_zero (Q : Nat) : thetaM167 Q ≠ 0 := by
  unfold thetaM167; split_ifs <;> simp

theorem thetaM167_ne_top (Q : Nat) : thetaM167 Q ≠ ⊤ := by
  unfold thetaM167; split_ifs <;> simp

/-- Complete `R = 97` good-key upper bound `betaM167 Q`. -/
noncomputable def betaM167 (Q : Nat) : ℝ≥0∞ :=
  (Q : ℝ≥0∞) * ENNReal.ofReal B_m167R + ENNReal.ofReal (Real.exp (-255)) +
    (thetaM167 Q * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹) ^ 2) +
      (thetaM167 Q)⁻¹ * ENNReal.ofReal m2R)


abbrev Q_MIN_M167 : Nat := 65741

/-- **`O5_m167` Final Arithmetic Closure:**
    For every `65,741 ≤ Q ≤ 2^127`,
    `betaM167 Q + (2 · epsPR + 2^-145) ≤ Q / 2^127`. -/
theorem O5_m167 {Q : Nat} (hQlo : Q_MIN_M167 ≤ Q) (hQhi : Q ≤ 2 ^ 127) :
    betaM167 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) ≤
      (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by unfold Q_MIN_M167 at hQlo; omega)
  have hexp : ENNReal.ofReal (Real.exp (-255)) ≤ ENNReal.ofReal (((2 : ℝ) ^ 367)⁻¹) :=
    ENNReal.ofReal_le_ofReal (by simpa [one_div] using exp_neg255_le)
  have hfix : ENNReal.ofReal (Real.exp (-255)) +
      ((2 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145) := by
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal epsPR = ENNReal.ofReal (2 * epsPR) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity)]
    refine (add_le_add hexp le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by unfold epsPR; positivity), add_assoc]
  have htarget : (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS = ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ 127) := by
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 127),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [htarget]
  have hpowInv : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  by_cases hQ80 : Q ≤ 2 ^ 80
  · -- Piece 1: `65,741 ≤ Q ≤ 2^80`, `θ = 2^-44`
    have hth : thetaM167 Q = ENNReal.ofReal (((2 : ℝ) ^ 45)⁻¹) := by
      unfold thetaM167; rw [if_pos hQ80, hpowInv]
    have hthi : (thetaM167 Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 45) := by
      unfold thetaM167; rw [if_pos hQ80, inv_inv, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hrearr : betaM167 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) =
        (Q : ℝ≥0∞) * ENNReal.ofReal B_m167R +
        (thetaM167 Q * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹) ^ 2) +
          (thetaM167 Q)⁻¹ * ENNReal.ofReal m2R) +
        (ENNReal.ofReal (Real.exp (-255)) +
          ((2 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145))) := by
      unfold betaM167; ring
    rw [hrearr]
    refine (add_le_add le_rfl hfix).trans ?_
    have hnnB : 0 ≤ (Q : ℝ) * B_m167R := mul_nonneg (Nat.cast_nonneg Q) B_m167R_nonneg
    have hnnM2 : 0 ≤ (2 : ℝ) ^ 45 * m2R := mul_nonneg (by positivity) m2R_nonneg
    have hnnTh : 0 ≤ ((2 : ℝ) ^ 45)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) := by positivity
    rw [hthi, hth, hpowInv 94, ← ENNReal.ofReal_natCast Q,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hnnTh hnnM2,
      ← ENNReal.ofReal_add hnnB (add_nonneg hnnTh hnnM2),
      ← ENNReal.ofReal_add (add_nonneg hnnB (add_nonneg hnnTh hnnM2)) (by unfold epsPR; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hQloR : (65741 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQlo
    have hQ80R : (Q : ℝ) ≤ (2 : ℝ) ^ 80 := by exact_mod_cast hQ80
    have hsq : ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2 ≤
        (Q : ℝ) * ((2 : ℝ) ^ 80 * ((2 : ℝ) ^ 94)⁻¹ ^ 2) := by
      have h1 : (Q : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * (2 : ℝ) ^ 80 :=
        mul_le_mul_of_nonneg_left hQ80R hQposR.le
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ((2 : ℝ) ^ 94)⁻¹ ^ 2 by positivity)
      linarith
    have hnum : (Q : ℝ) * (B_m167R + ((2 : ℝ) ^ 45)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 80 * ((2 : ℝ) ^ 94)⁻¹ ^ 2)) +
        ((2 : ℝ) ^ 45 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) ≤
        (Q : ℝ) / (2 : ℝ) ^ 127 := by
      have hcoef : B_m167R + ((2 : ℝ) ^ 45)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 80 * ((2 : ℝ) ^ 94)⁻¹ ^ 2) +
          ((2 : ℝ) ^ 45 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) / 65741 ≤
          ((2 : ℝ) ^ 127)⁻¹ := by
        unfold B_m167R centerTR muLoR cMaxR cNumM167 cDenM167 aAccR muHiR m2LoCapR M2_LO_CAP_256 m2R epsPR
        unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
          HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG
          OccSummary160.MU_HI_160 OccSummary160.MU_LO_160 OccSummary160.M2_B6_256 UNIT
        push_cast; norm_num
      have hdiv : ((2 : ℝ) ^ 45 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) ≤
          (Q : ℝ) * (((2 : ℝ) ^ 45 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) / 65741) := by
        have hnn : 0 ≤ (2 : ℝ) ^ 45 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145) := by
          have := m2R_nonneg; unfold epsPR; positivity
        rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 65741)]
        nlinarith
      rw [div_eq_mul_inv]
      nlinarith
    have hstep1 : ((2 : ℝ) ^ 45)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 45)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 80 * ((2 : ℝ) ^ 94)⁻¹ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ 45)⁻¹ by positivity)
      linarith
    linarith
  · -- Piece 2: `2^80 < Q ≤ 2^127`, `θ = 2^-101`
    have hQ80gt : (2 : ℝ) ^ 80 ≤ (Q : ℝ) := by exact_mod_cast (show 2 ^ 80 ≤ Q by omega)
    have hQ127R : (Q : ℝ) ≤ (2 : ℝ) ^ 127 := by exact_mod_cast hQhi
    have hth : thetaM167 Q = ENNReal.ofReal (((2 : ℝ) ^ 101)⁻¹) := by
      unfold thetaM167; rw [if_neg hQ80, hpowInv]
    have hthi : (thetaM167 Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 101) := by
      unfold thetaM167; rw [if_neg hQ80, inv_inv, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hrearr : betaM167 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) =
        (Q : ℝ≥0∞) * ENNReal.ofReal B_m167R +
        (thetaM167 Q * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹) ^ 2) +
          (thetaM167 Q)⁻¹ * ENNReal.ofReal m2R) +
        (ENNReal.ofReal (Real.exp (-255)) +
          ((2 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145))) := by
      unfold betaM167; ring
    rw [hrearr]
    refine (add_le_add le_rfl hfix).trans ?_
    have hnnB : 0 ≤ (Q : ℝ) * B_m167R := mul_nonneg (Nat.cast_nonneg Q) B_m167R_nonneg
    have hnnM2 : 0 ≤ (2 : ℝ) ^ 101 * m2R := mul_nonneg (by positivity) m2R_nonneg
    have hnnTh : 0 ≤ ((2 : ℝ) ^ 101)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) := by positivity
    rw [hthi, hth, hpowInv 94, ← ENNReal.ofReal_natCast Q,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hnnTh hnnM2,
      ← ENNReal.ofReal_add hnnB (add_nonneg hnnTh hnnM2),
      ← ENNReal.ofReal_add (add_nonneg hnnB (add_nonneg hnnTh hnnM2)) (by unfold epsPR; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2 ≤ (Q : ℝ) * ((2 : ℝ) ^ 127 * ((2 : ℝ) ^ 94)⁻¹ ^ 2) := by
      have h1 : (Q : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * (2 : ℝ) ^ 127 := mul_le_mul_of_nonneg_left hQ127R hQposR.le
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ((2 : ℝ) ^ 94)⁻¹ ^ 2 by positivity)
      linarith
    have hcoef : B_m167R + ((2 : ℝ) ^ 101)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 127 * ((2 : ℝ) ^ 94)⁻¹ ^ 2) +
        ((2 : ℝ) ^ 101 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) / (2 : ℝ) ^ 80 ≤
        ((2 : ℝ) ^ 127)⁻¹ := by
      unfold B_m167R centerTR muLoR cMaxR cNumM167 cDenM167 aAccR muHiR m2LoCapR M2_LO_CAP_256 m2R epsPR
      unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
        HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG
        OccSummary160.MU_HI_160 OccSummary160.MU_LO_160 OccSummary160.M2_B6_256 UNIT
      push_cast; norm_num
    have hdiv : ((2 : ℝ) ^ 101 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 101 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145)) / (2 : ℝ) ^ 80) := by
      have hnn : 0 ≤ (2 : ℝ) ^ 101 * m2R + (((2 : ℝ) ^ 367)⁻¹ + 2 * epsPR + (1 / 2 : ℝ) ^ 145) := by
        have := m2R_nonneg; unfold epsPR; positivity
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 80)]
      nlinarith
    have hstep1 : ((2 : ℝ) ^ 101)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 101)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 127 * ((2 : ℝ) ^ 94)⁻¹ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ 101)⁻¹ by positivity)
      linarith
    rw [div_eq_mul_inv]
    nlinarith


/-! ### 4. Distribution-Transport Helpers for `MaxFormHyp` and `Cov2Hyp` -/

theorem evalSPMF_eq_of_probOutput_eq {α : Type} {p q : ProbComp α}
    (h : ∀ x : α, Pr[= x | p] = Pr[= x | q]) : 𝒮[p] = 𝒮[q] := by
  apply PMF.ext; intro o
  cases o with
  | none => show Pr[⊥ | p] = Pr[⊥ | q]; simp
  | some x => exact h x

theorem evalSPMF_sampleList_congr {D : Type} {d1 d2 : ProbComp D} (hd : 𝒮[d1] = 𝒮[d2]) :
    ∀ n : ℕ, 𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList d1 n] =
      𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList d2 n]
  | 0 => rfl
  | n + 1 => by
    show 𝒮[d1 >>= fun x => ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList d1 n >>= fun xs => pure (x :: xs)] =
         𝒮[d2 >>= fun x => ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList d2 n >>= fun xs => pure (x :: xs)]
    rw [ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_left hd]
    apply evalSPMF_bind_congr'; intro x
    exact ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_left (evalSPMF_sampleList_congr hd n) _

theorem cov_congr_dist {G D : Type} {P1 P2 : Prm G D} (hd : 𝒮[P1.dist] = 𝒮[P2.dist])
    (covered : List D → D → Prop) (t : List D) :
    cov P1 covered t = cov P2 covered t := by
  unfold cov; exact ev_congr_S hd _

theorem Ycov_congr_dist {G D : Type} {P1 P2 : Prm G D}
    (hacc : P1.acc = P2.acc) (hd : 𝒮[P1.dist] = 𝒮[P2.dist])
    (covered : List D → D → Prop) (t : List D) :
    Ycov P1 covered t = Ycov P2 covered t := by
  unfold Ycov; rw [hacc]; congr 1; funext b; cases b
  · rfl
  · simp only [ite_true]; exact ev_congr_S hd _

theorem maxFormHyp_congr_dist {G D : Type} {P1 P2 : Prm G D}
    (hacc : P1.acc = P2.acc) (hdist : 𝒮[P1.dist] = 𝒮[P2.dist])
    {covered : List D → D → Prop} {L M : ℕ} {cc B : ℝ≥0∞}
    (h : MaxFormHyp P2 covered L M cc B) : MaxFormHyp P1 covered L M cc B := by
  unfold MaxFormHyp at h ⊢
  rw [ev_congr_S (evalSPMF_sampleList_congr hdist (L + M))]
  have hpt : ∀ t, max cc (Ycov P1 covered t) = max cc (Ycov P2 covered t) := fun t => by
    rw [Ycov_congr_dist hacc hdist covered t]
  simpa only [hpt] using h

theorem cov2Hyp_congr_dist {G D : Type} {P1 P2 : Prm G D}
    (hdist : 𝒮[P1.dist] = 𝒮[P2.dist])
    {covered : List D → D → Prop} {L M : ℕ} {m₂ : ℝ≥0∞}
    (h : Cov2Hyp P2 covered L M m₂) : Cov2Hyp P1 covered L M m₂ := by
  unfold Cov2Hyp at h ⊢
  rw [ev_congr_S (evalSPMF_sampleList_congr hdist (L + M))]
  have hpt : ∀ t, cov P1 covered t ^ 2 = cov P2 covered t ^ 2 := fun t => by
    rw [cov_congr_dist hdist covered t]
  simpa only [hpt] using h

end ShrincsGolfCandidate.M167_2832.MaxFormClosure
