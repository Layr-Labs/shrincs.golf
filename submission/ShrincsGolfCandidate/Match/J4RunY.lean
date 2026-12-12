import ShrincsGolfCandidate.Match.J4Guess

/-!
# Task J4: Joint priced projection for `AdvY` into `SpikeJ.J` (`J4RunY.lean`)

Carries both the table-call win flag (`Bool`) and the accumulated guess price (`ℝ≥0∞`)
through the eager/lazy R97 equivalence (`runY_eager`, `runY_stream_law`), directly into
`SpikeJ.play ... SpikeJ.J` (`runY_le_play`, `blind_bill_Y`) and `SpikeJ.lemmaS` (`lazy_J_le`).
This lets `basePrice` (`baseGuess + repCost`) share room `cE` with `Output` with zero double
counting, while keeping the early-exception residual on the original R97 adversary `toAdv g A = e.A adv`.
-/

namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (FibTab DigTab PEnv FSpec runV dK decPrm callT lock record_hMsg prog det_law
  penv SF ST SR absorbs_SR cb mergeH mergeH_hMsg mergeH_other dec_fib r0Of)
open S2795.Security.Proj (Tape TS coinOf)
open S2795.Budgets (extend tableDraw)
open S2769.Security (cE covL covL_mono)
open SpikeJ (play ev_play_node ev_play_stop)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (AdvY toAdv callStep tree eagerTree lazyTree playerY hashY Agrees agrees_record
  player_eq_empty checkFlag tagFlag HasTag EarlyException Observed hidden_observed
  hq_detects_tag sign_logs skip_dec Player CCore CState)
open scoped ENNReal

section RunY

variable {G Msg D Qry : Type} [DecidableEq G] [DecidableEq Msg]

/-- Eager run of an `AdvY` at fixed table `t`: returns `(finalCore, anyCallHit, sumOfPrices)`. -/
def erunY (P : Prm G D) (r0 : Msg → G) (T : G × Msg → Option D) (t : Qry → BitVec 256) :
    AdvY G Msg D Qry → ℕ → ℕ → Core G Msg D → Core G Msg D × Bool × ℝ≥0∞
  | .done, _, _, c => (c, false, 0)
  | _, 0, _, c => (c, false, 0)
  | .hq r m k, rem + 1, srem, c =>
      let c1 := etouch P m r0 T c
      let p := ehqLookup T r m c1
      erunY P r0 T t (k p.1) rem srem p.2
  | .sign m k, rem + 1, srem, c =>
      match srem with
      | 0 => (c, false, 0)
      | srem + 1 =>
          let c1 := etouch P m r0 T c
          let p := esignLookup T m c1
          erunY P r0 T t (k p.1) rem srem p.2
  | .other k, rem + 1, srem, c =>
      erunY P r0 T t k rem srem c
  | .call q hit g k, rem + 1, srem, c =>
      let r := erunY P r0 T t (k (t q)) rem srem c
      (r.1, hit (t q) || r.2.1, g + r.2.2)

/-- Blind/lazy-R97 run of an `AdvY` at fixed table `t`, tracking `(finalSt, anyCallHit, sumOfPrices)`. -/
noncomputable def runY (P : Prm G D) (t : Qry → BitVec 256) :
    AdvY G Msg D Qry → ℕ → ℕ → St G Msg D → ProbComp (St G Msg D × Bool × ℝ≥0∞)
  | .done, _, _, s => pure (s, false, 0)
  | _, 0, _, s => pure (s, false, 0)
  | .hq r m k, rem + 1, srem, s =>
      hqStep P r m s >>= fun p => runY P t (k p.1) rem srem p.2
  | .sign m k, rem + 1, srem, s =>
      match srem with
      | 0 => pure (s, false, 0)
      | srem + 1 => signStep P m s >>= fun p => runY P t (k p.1) rem srem p.2
  | .other k, rem + 1, srem, s =>
      otherStep P s >>= fun s' => runY P t k rem srem s'
  | .call q hit g k, rem + 1, srem, s =>
      otherStep P s >>= fun s' => runY P t (k (t q)) rem srem s' >>= fun r =>
        pure (r.1, hit (t q) || r.2.1, g + r.2.2)

noncomputable def detGameY (P : Prm G D) (t : Qry → BitVec 256) (A : AdvY G Msg D Qry) (Q L : ℕ) :
    ProbComp (Core G Msg D × Bool × ℝ≥0∞) :=
  runY P t A Q L (initSt [] []) >>= fun p => pure (p.1.core, p.2)

theorem erunY_zero (P : Prm G D) (r0 : Msg → G) (T : G × Msg → Option D) (t : Qry → BitVec 256)
    (A : AdvY G Msg D Qry) (srem : ℕ) (c : Core G Msg D) :
    erunY P r0 T t A 0 srem c = (c, false, 0) := by
  cases A <;> rfl

theorem erunY_fst (P : Prm G D) (r0 : Msg → G) (T : G × Msg → Option D) (t : Qry → BitVec 256) :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (c : Core G Msg D),
      (erunY P r0 T t A rem srem c).1 = (erun P r0 T (toAdv t A) rem srem c).1 := by
  intro A
  induction A with
  | done => intro rem srem c; cases rem <;> rfl
  | hq r m k ih =>
    intro rem srem c; cases rem with
    | zero => rfl
    | succ rem => exact ih _ rem srem _
  | sign m k ih =>
    intro rem srem c; cases rem with
    | zero => rfl
    | succ rem => cases srem with
      | zero => rfl
      | succ srem => exact ih _ rem srem _
  | other k ih =>
    intro rem srem c; cases rem with
    | zero => rfl
    | succ rem => exact ih rem srem c
  | call q hit g k ih =>
    intro rem srem c; cases rem with
    | zero => rfl
    | succ rem => exact ih (t q) rem srem c

theorem erunY_congr (P : Prm G D) (t : Qry → BitVec 256) :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (c : Core G Msg D)
      {r0 r0' : Msg → G} {V V' : G × Msg → Option D},
      (∀ m', c.mst m' = .untouched → r0 m' = r0' m') → (∀ p, Rel c p → V p = V' p) →
      erunY P r0 V t A rem srem c = erunY P r0' V' t A rem srem c := by
  intro A
  induction A with
  | done => intro rem srem c _ _ _ _ _ _; cases rem <;> rfl
  | hq r m k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem =>
      simp only [erunY]
      have ht := etouch_congr P m (r0 := r0) (r0' := r0') (V := V) (V' := V') c h0 hV
      have hmt := etouch_mono P m r0 V c
      rw [← ht, ehqLookup_congr r m _ (fun p hp => hV p (hmt.2 p hp))]
      have hml := hmt.trans (ehqLookup_mono V' r m (etouch P m r0 V c))
      exact ih _ rem srem _ (fun m' hu => h0 m' (hml.1 m' hu)) (fun p hp => hV p (hml.2 p hp))
  | sign m k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem =>
      cases srem with
      | zero => rfl
      | succ srem =>
        simp only [erunY]
        have ht := etouch_congr P m (r0 := r0) (r0' := r0') (V := V) (V' := V') c h0 hV
        have hmt := etouch_mono P m r0 V c
        rw [← ht, esignLookup_congr m _ (fun p hp => hV p (hmt.2 p hp))]
        have hml := hmt.trans (esignLookup_mono V' m (etouch P m r0 V c))
        exact ih _ rem srem _ (fun m' hu => h0 m' (hml.1 m' hu)) (fun p hp => hV p (hml.2 p hp))
  | other k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem => exact ih rem srem c h0 hV
  | call q hit g k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem => simp only [erunY]; rw [ih (t q) rem srem c h0 hV]

theorem erunY_setOB (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) (t : Qry → BitVec 256) :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (c : Core G Msg D) (b : Bool),
      erunY P r0t V t A rem srem { c with otherBad := b } =
        ({ (erunY P r0t V t A rem srem c).1 with otherBad := b }, (erunY P r0t V t A rem srem c).2) := by
  intro A
  induction A with
  | done => intro rem srem c b; cases rem <;> rfl
  | hq r m k ih =>
    intro rem srem c b; cases rem with
    | zero => rfl
    | succ rem => simp only [erunY]; rw [etouch_setOB, ehqLookup_setOB, ih]
  | sign m k ih =>
    intro rem srem c b; cases rem with
    | zero => rfl
    | succ rem => cases srem with
      | zero => rfl
      | succ srem => simp only [erunY]; rw [etouch_setOB, esignLookup_setOB, ih]
  | other k ih =>
    intro rem srem c b; cases rem with
    | zero => rfl
    | succ rem => simp only [erunY]; rw [ih]
  | call q hit g k ih =>
    intro rem srem c b; cases rem with
    | zero => rfl
    | succ rem => simp only [erunY]; rw [ih]

/-- Forgetting `(hit, price)` from `runY` gives `R97.run` on `toAdv t A`! -/
theorem runY_fst (P : Prm G D) (t : Qry → BitVec 256) :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (s : St G Msg D),
      (runY P t A rem srem s >>= fun p => pure p.1) = run P (toAdv t A) rem srem s := by
  intro A
  induction A with
  | done => intro rem srem s; cases rem <;> simp [runY, run, toAdv]
  | hq r m k ih =>
    intro rem srem s; cases rem with
    | zero => simp [runY, run, toAdv]
    | succ rem =>
      simp only [runY, run, toAdv, bind_assoc]
      congr 1; funext p; exact ih p.1 rem srem p.2
  | sign m k ih =>
    intro rem srem s; cases rem with
    | zero => simp [runY, run, toAdv]
    | succ rem => cases srem with
      | zero => simp [runY, run, toAdv]
      | succ srem =>
        simp only [runY, run, toAdv, bind_assoc]
        congr 1; funext p; exact ih p.1 rem srem p.2
  | other k ih =>
    intro rem srem s; cases rem with
    | zero => simp [runY, run, toAdv]
    | succ rem =>
      simp only [runY, run, toAdv, bind_assoc]
      congr 1; funext s'; exact ih rem srem s'
  | call q hit g k ih =>
    intro rem srem s; cases rem with
    | zero => simp [runY, run, toAdv]
    | succ rem =>
      simp only [runY, run, toAdv, bind_assoc, pure_bind]
      congr 1; funext s'; exact ih (t q) rem srem s'

private theorem swap3Y {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a => B >>= fun b => X >>= fun x => f a b x] =
      𝒮[X >>= fun x => A >>= fun a => B >>= fun b => f a b x] := by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _

private theorem const2Y {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _ => B >>= fun _ => Y] = 𝒮[Y] := by
  rw [evalSPMF_bind_congr' A (fun _ =>
    Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero A (by simp) Y

/-- Stream law for `runY` (parallel to `S2795.Cost.runO_stream_law`). -/
theorem runY_stream_law (P : Prm G D) (t : Qry → BitVec 256) {β : Type} :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (c : Core G Msg D) (nb ne : ℕ)
      (F : Core G Msg D × Bool × ℝ≥0∞ → β),
      𝒮[sampleList P.dist nb >>= fun bR =>
          sampleList P.dist ne >>= fun eR =>
          runY P t A rem srem ⟨c, bR, eR⟩ >>= fun p => pure (F (p.1.core, p.2))] =
      𝒮[runY P t A rem srem ⟨c, [], []⟩ >>= fun p => pure (F (p.1.core, p.2))] := by
  intro A
  induction A with
  | done =>
    intro rem srem c nb ne F
    cases rem <;> simp only [runY, pure_bind] <;> exact const2Y _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runY, pure_bind]; exact const2Y _ _ _
    | succ rem =>
      simp only [runY, hqStep, bind_assoc]
      rw [swap3Y]
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1 => simp only [pure_bind]; exact ih a rem srem c1 nb ne F
      | early x c1 =>
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_congr' _ (fun bR => sampleList_pop_law P.dist ne
          (fun p => runY P t (k (some p.1)) rem srem ⟨earlyUpd m x p.1 c1, bR, p.2⟩ >>= fun q =>
            pure (F (q.1.core, q.2))))]
        rw [evalSPMF_bind_bind_swap]
        simp only [popOr, bind_assoc, pure_bind]
        apply evalSPMF_bind_congr'; intro g
        exact ih (some g) rem srem (earlyUpd m x g c1) nb (ne - 1) F
  | sign m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runY, pure_bind]; exact const2Y _ _ _
    | succ rem =>
      cases srem with
      | zero => simp only [runY, pure_bind]; exact const2Y _ _ _
      | succ srem =>
        simp only [runY, signStep, bind_assoc]
        rw [swap3Y]
        apply evalSPMF_bind_congr'; intro pre
        cases pre with
        | fin a c1 => simp only [pure_bind]; exact ih a rem srem c1 nb ne F
        | fresh x c1 =>
          simp only [bind_assoc, pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap
            (sampleList P.dist ne) (popOr P.dist a) (fun eR p =>
              runY P t (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2))))]
          rw [sampleList_pop_law P.dist nb
            (fun p => sampleList P.dist ne >>= fun eR =>
              runY P t (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun q =>
                pure (F (q.1.core, q.2)))]
          simp only [popOr, bind_assoc, pure_bind]
          apply evalSPMF_bind_congr'; intro g
          exact ih (some (x, g)) rem srem (freshUpd m x g c1) (nb - 1) ne F
  | other k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runY, pure_bind]; exact const2Y _ _ _
    | succ rem =>
      simp only [runY, otherStep, bind_assoc, pure_bind]
      rw [swap3Y]
      apply evalSPMF_bind_congr'; intro b
      exact ih rem srem _ nb ne F
  | call q hit g k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runY, pure_bind]; exact const2Y _ _ _
    | succ rem =>
      simp only [runY, otherStep, bind_assoc, pure_bind]
      rw [swap3Y]
      apply evalSPMF_bind_congr'; intro b
      exact ih (t q) rem srem _ nb ne (fun z => F (z.1, hit (t q) || z.2.1, g + z.2.2))

theorem detGameY_eq_blind (P : Prm G D) (t : Qry → BitVec 256) (A : AdvY G Msg D Qry) (Q L N : ℕ) :
    𝒮[detGameY P t A Q L] =
      𝒮[sampleList P.dist L >>= fun b =>
          sampleList P.dist N >>= fun e =>
          runY P t A Q L (initSt b e) >>= fun p => pure (p.1.core, p.2)] :=
  (runY_stream_law P t A Q L emptyCore L N (fun z => z)).symm

private theorem congr_erunY (P : Prm G D) (t : Qry → BitVec 256) {X β : Type}
    (core : X → Core G Msg D) (adv : X → AdvY G Msg D Qry) (rem srem : ℕ)
    (OUT : Core G Msg D × Bool × ℝ≥0∞ → β) :
    Congr core (fun x r0 V => (pure (OUT (erunY P r0 V t (adv x) rem srem (core x))) : ProbComp β)) := by
  intro x r0 r0' V V' h0 hV
  beta_reduce
  rw [erunY_congr P t (adv x) rem srem (core x) h0 hV]

/-- Eager-table equivalence for `runY` (parallel to `S2795.Eager.runO_eager`). -/
theorem runY_eager {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (t : Qry → BitVec 256) :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (c : Core G Msg D) {β : Type}
      (OUT : Core G Msg D × Bool × ℝ≥0∞ → β),
      (∀ c b z, OUT ({ c with otherBad := b }, z) = OUT (c, z)) →
      𝒮[runY P t A rem srem ⟨c, [], []⟩ >>= fun p => pure (OUT (p.1.core, p.2))] =
        𝒮[S >>= fun tabs => pure (OUT (erunY P tabs.r0 (ext c tabs) t A rem srem c))] := by
  intro A
  induction A with
  | done =>
    intro rem srem c β OUT _
    cases rem <;> simp only [runY, erunY, pure_bind] <;> exact (const_bind S _).symm
  | hq r m k ih =>
    intro rem srem c β OUT hOUT
    cases rem with
    | zero => simp only [runY, erunY, pure_bind]; exact (const_bind S _).symm
    | succ rem =>
      simp only [runY, erunY]
      rw [hqStep_nil]
      simp only [bind_assoc, pure_bind]
      trans 𝒮[(hqPre P r m c >>= lfin P m) >>= fun p => S >>= fun tabs =>
          (pure (OUT (erunY P tabs.r0 (ext p.2 tabs) t (k p.1) rem srem p.2)) : ProbComp β)]
      · simp only [bind_assoc]
        apply evalSPMF_bind_congr'; intro pre
        apply evalSPMF_bind_congr'; intro p
        exact ih p.1 rem srem p.2 OUT hOUT
      · unfold hqPre
        simp only [bind_assoc]
        let Ψ : Option D × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp β :=
          fun p r0 V => pure (OUT (erunY P r0 V t (k p.1) rem srem p.2))
        have hΨ : Congr Prod.snd Ψ := congr_erunY P t Prod.snd (fun p => k p.1) rem srem OUT
        trans 𝒮[touch P m c >>= fun c1 => S >>= fun tabs => Ψ (ehqLookup (ext c1 tabs) r m c1) tabs.r0 (ext c1 tabs)]
        · apply evalSPMF_bind_congr'; intro c1
          have := lookup_step hS r m c1 Ψ hΨ
          simp only [bind_assoc] at this
          exact this
        · refine touch_step hS m c (fun c1 r0 V => Ψ (ehqLookup V r m c1) r0 V) ?_
          intro c1 r0 r0' V V' h0 hV
          simp only [id] at h0 hV
          beta_reduce
          rw [ehqLookup_congr r m c1 hV]
          have hmo := ehqLookup_mono V' r m c1
          exact hΨ _ r0 r0' V V' (fun m' hu => h0 m' (hmo.1 m' hu)) (fun q hq => hV q (hmo.2 q hq))
  | sign m k ih =>
    intro rem srem c β OUT hOUT
    cases rem with
    | zero => simp only [runY, erunY, pure_bind]; exact (const_bind S _).symm
    | succ rem =>
      cases srem with
      | zero => simp only [runY, erunY, pure_bind]; exact (const_bind S _).symm
      | succ srem =>
        simp only [runY, erunY]
        rw [signStep_nil]
        simp only [bind_assoc, pure_bind]
        trans 𝒮[(sgPre P m c >>= sfin P m) >>= fun p => S >>= fun tabs =>
            (pure (OUT (erunY P tabs.r0 (ext p.2 tabs) t (k p.1) rem srem p.2)) : ProbComp β)]
        · simp only [bind_assoc]
          apply evalSPMF_bind_congr'; intro pre
          apply evalSPMF_bind_congr'; intro p
          exact ih p.1 rem srem p.2 OUT hOUT
        · unfold sgPre
          simp only [bind_assoc, pure_bind]
          let Ψ : Option (G × D) × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp β :=
            fun p r0 V => pure (OUT (erunY P r0 V t (k p.1) rem srem p.2))
          have hΨ : Congr Prod.snd Ψ := congr_erunY P t Prod.snd (fun p => k p.1) rem srem OUT
          trans 𝒮[touch P m c >>= fun c1 => S >>= fun tabs => Ψ (esignLookup (ext c1 tabs) m c1) tabs.r0 (ext c1 tabs)]
          · apply evalSPMF_bind_congr'; intro c1
            exact sign_step hS m c1 Ψ hΨ
          · refine touch_step hS m c (fun c1 r0 V => Ψ (esignLookup V m c1) r0 V) ?_
            intro c1 r0 r0' V V' h0 hV
            simp only [id] at h0 hV
            beta_reduce
            rw [esignLookup_congr m c1 hV]
            have hmo := esignLookup_mono V' m c1
            exact hΨ _ r0 r0' V V' (fun m' hu => h0 m' (hmo.1 m' hu)) (fun q hq => hV q (hmo.2 q hq))
  | other k ih =>
    intro rem srem c β OUT hOUT
    cases rem with
    | zero => simp only [runY, erunY, pure_bind]; exact (const_bind S _).symm
    | succ rem =>
      simp only [runY, erunY, otherStep, bind_assoc, pure_bind]
      trans 𝒮[P.oth >>= fun _ => S >>= fun tabs =>
          (pure (OUT (erunY P tabs.r0 (ext c tabs) t k rem srem c)) : ProbComp β)]
      · apply evalSPMF_bind_congr'; intro b
        rw [ih rem srem { c with otherBad := c.otherBad || b } OUT hOUT]
        apply evalSPMF_bind_congr'; intro tabs
        have hx : ext { c with otherBad := c.otherBad || b } tabs = ext c tabs := rfl
        rw [hx, erunY_setOB, hOUT]
      · exact const_bind P.oth _
  | call q hit g k ih =>
    intro rem srem c β OUT hOUT
    cases rem with
    | zero => simp only [runY, erunY, pure_bind]; exact (const_bind S _).symm
    | succ rem =>
      simp only [runY, erunY, otherStep, bind_assoc, pure_bind]
      trans 𝒮[P.oth >>= fun _ => S >>= fun tabs =>
          (pure (OUT ((erunY P tabs.r0 (ext c tabs) t (k (t q)) rem srem c).1,
            hit (t q) || (erunY P tabs.r0 (ext c tabs) t (k (t q)) rem srem c).2.1,
            g + (erunY P tabs.r0 (ext c tabs) t (k (t q)) rem srem c).2.2)) : ProbComp β)]
      · apply evalSPMF_bind_congr'; intro b
        have := ih (t q) rem srem { c with otherBad := c.otherBad || b }
          (fun z => OUT (z.1, hit (t q) || z.2.1, g + z.2.2))
          (fun c' b' z => hOUT c' b' _)
        rw [this]
        apply evalSPMF_bind_congr'; intro tabs
        have hx : ext { c with otherBad := c.otherBad || b } tabs = ext c tabs := rfl
        rw [hx, erunY_setOB, hOUT]
      · exact const_bind P.oth _

/-! ### Comparison of `runY` with `SpikeJ.play (eagerTree ...)` -/

theorem runY_price_eq_play (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool)
    (skip : ∀ s : St G Msg D, otherStep P s = pure s)
    (t : Qry → BitVec 256) (A : AdvY G Msg D Qry) :
    ∀ n l s,
      expectedValue (runY P t A n l s) (fun p => p.2.2) =
        expectedValue (play (eagerTree P flag t A l s) n) (fun r => r.2) := by
  induction A with
  | done => intro n l s; cases n <;> simp [runY, eagerTree, tree, play]
  | hq r m k ih =>
    intro n l s; cases n with
    | zero => simp [runY, eagerTree, tree, play]
    | succ n =>
      simp only [runY, eagerTree, tree, ev_play_node, expectedValue_bind, zero_add]
      congr 1; funext p; exact ih p.1 n l p.2
  | sign m k ih =>
    intro n l s; cases n with
    | zero => cases l <;> simp [runY, eagerTree, tree, play]
    | succ n => cases l with
      | zero => simp [runY, eagerTree, tree, play]
      | succ l =>
        simp only [runY, eagerTree, tree, ev_play_node, expectedValue_bind, zero_add]
        congr 1; funext p; exact ih p.1 n l p.2
  | other k ih =>
    intro n l s; cases n with
    | zero => simp [runY, eagerTree, tree, play]
    | succ n =>
      simp only [runY, eagerTree, tree, ev_play_node, skip, expectedValue_bind, expectedValue_pure, zero_add]
      exact ih n l s
  | call q hit g k ih =>
    intro n l s; cases n with
    | zero => simp [runY, eagerTree, tree, play]
    | succ n =>
      simp only [runY, eagerTree, tree, ev_play_node, callStep, skip, pure_bind, expectedValue_bind, expectedValue_pure]
      rw [expectedValue_add, expectedValue_add, ev_const, ev_const, ih (t q) n l s]

/-- Joint bound into `SpikeJ.J = 1[win] + Σ price`, for any `AdvY`. -/
theorem runY_le_play (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool) (seen : Core G Msg D → Prop)
    (skip : ∀ s : St G Msg D, otherStep P s = pure s)
    (hashDetect : ∀ r m s p, p ∈ support (hqStep P r m s) → ¬ seen s.core → seen p.2.core → flag s p.2 = true)
    (signSame : ∀ m s p, p ∈ support (signStep P m s) → seen p.2.core → seen s.core)
    (t : Qry → BitVec 256) (A : AdvY G Msg D Qry) :
    ∀ n l s, ¬ seen s.core →
      expectedValue (runY P t A n l s) (fun p => ind (p.2.1 = true ∨ seen p.1.core) + p.2.2) ≤
        expectedValue (play (eagerTree P flag t A l s) n) SpikeJ.J := by
  classical
  have topBound (A' : AdvY G Msg D Qry) (n l : ℕ) (s : St G Msg D) :
      expectedValue (runY P t A' n l s) (fun p => ind (p.2.1 = true ∨ seen p.1.core) + p.2.2) ≤
        1 + expectedValue (play (eagerTree P flag t A' l s) n) (fun r => r.2) := by
    rw [expectedValue_add, runY_price_eq_play P flag skip t A' n l s]
    exact add_le_add (SpikeJ.ev_le_const _ fun _ => ind_le_one _) le_rfl
  induction A with
  | done =>
    intro n l s hs; cases n <;> simp [runY, eagerTree, tree, play, SpikeJ.J, ind_of_not hs]
  | hq r m k ih =>
    intro n l s hs; cases n with
    | zero => simp [runY, eagerTree, tree, play, SpikeJ.J, ind_of_not hs]
    | succ n =>
      simp only [runY, eagerTree, tree, ev_play_node, expectedValue_bind]
      apply expectedValue_mono_of_support; intro p hp
      cases hh : flag s p.2 with
      | true =>
        have e : (fun r : Bool × ℝ≥0∞ => SpikeJ.J (true || r.1, 0 + r.2)) = fun r => 1 + r.2 := by
          funext r; simp [SpikeJ.J]
        rw [e, expectedValue_add (play _ _), ev_const]
        exact topBound (k p.1) n l p.2
      | false =>
        have e : (fun r : Bool × ℝ≥0∞ => SpikeJ.J (false || r.1, 0 + r.2)) = SpikeJ.J := by
          funext r; simp [SpikeJ.J]
        rw [e]
        exact ih p.1 n l p.2 fun h => by have := hashDetect r m s p hp hs h; simp_all
  | sign m k ih =>
    intro n l s hs; cases n with
    | zero => cases l <;> simp [runY, eagerTree, tree, play, SpikeJ.J, ind_of_not hs]
    | succ n => cases l with
      | zero => simp [runY, eagerTree, tree, play, SpikeJ.J, ind_of_not hs]
      | succ l =>
        simp only [runY, eagerTree, tree, ev_play_node, expectedValue_bind]
        have e : (fun r : Bool × ℝ≥0∞ => SpikeJ.J (false || r.1, 0 + r.2)) = SpikeJ.J := by
          funext r; simp [SpikeJ.J]
        simp_rw [e]
        exact expectedValue_mono_of_support fun p hp =>
          ih p.1 n l p.2 fun h => hs (signSame m s p hp h)
  | other k ih =>
    intro n l s hs; cases n with
    | zero => simp [runY, eagerTree, tree, play, SpikeJ.J, ind_of_not hs]
    | succ n =>
      simp only [runY, eagerTree, tree, ev_play_node, skip, expectedValue_bind, expectedValue_pure]
      have e : (fun r : Bool × ℝ≥0∞ => SpikeJ.J (false || r.1, 0 + r.2)) = SpikeJ.J := by
        funext r; simp [SpikeJ.J]
      rw [e]; exact ih n l s hs
  | call q hit g k ih =>
    intro n l s hs; cases n with
    | zero => simp [runY, eagerTree, tree, play, SpikeJ.J, ind_of_not hs]
    | succ n =>
      simp only [runY, eagerTree, tree, ev_play_node, callStep, skip, pure_bind, expectedValue_bind, expectedValue_pure]
      cases hh : hit (t q) with
      | true =>
        have e1 : (fun r : St G Msg D × Bool × ℝ≥0∞ => ind ((true || r.2.1) = true ∨ seen r.1.core) + (g + r.2.2)) =
            fun r => (1 + g) + r.2.2 := by
          funext r; rw [Bool.true_or, ind_of (.inl rfl)]; ring
        have e2 : (fun r : Bool × ℝ≥0∞ => SpikeJ.J (true || r.1, g + r.2)) = fun r => (1 + g) + r.2 := by
          funext r; simp only [SpikeJ.J, Bool.true_or, ↓reduceIte]; ring
        rw [e1, e2, expectedValue_add (runY _ _ _ _ _ _), expectedValue_add (play _ _), ev_const, ev_const,
          runY_price_eq_play P flag skip t (k (t q)) n l s]
      | false =>
        have e1 : (fun r : St G Msg D × Bool × ℝ≥0∞ => ind ((false || r.2.1) = true ∨ seen r.1.core) + (g + r.2.2)) =
            fun r => g + (ind (r.2.1 = true ∨ seen r.1.core) + r.2.2) := by
          funext r; simp only [Bool.false_or]; ring
        have e2 : (fun r : Bool × ℝ≥0∞ => SpikeJ.J (false || r.1, g + r.2)) = fun r => g + SpikeJ.J r := by
          funext r; simp only [SpikeJ.J, Bool.false_or]; ring
        rw [e1, e2, expectedValue_add (runY _ _ _ _ _ _), expectedValue_add (play _ _), ev_const, ev_const]
        exact add_le_add le_rfl (ih (t q) n l s hs)

/-! ### Priced `SpikeJ.Good` for `lazyTree` and `SpikeJ.lemmaS` -/

/-- Every table call pays `g ≤ gs` and has output probability `o` with `g + o ≤ gs + h`. -/
def CallPriced (gs h : ℝ≥0∞) : AdvY G Msg D Qry → Prop
  | .done => True
  | .hq _ _ k => ∀ a, CallPriced gs h (k a)
  | .sign _ k => ∀ a, CallPriced gs h (k a)
  | .other k => CallPriced gs h k
  | .call _ hit g k => g ≤ gs ∧ (∃ o, Pr[fun y => hit y = true | ($ᵗ BitVec 256)] ≤ o ∧ g + o ≤ gs + h) ∧
      ∀ y, CallPriced gs h (k y)

theorem lazy_good_priced (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool) (gs h : ℝ≥0∞)
    (hq : ∀ r m s, Pr[fun p => flag s p.2 = true | hqStep P r m s] ≤ gs + h)
    (A : AdvY G Msg D Qry) : CallPriced gs h A → ∀ l s, SpikeJ.Good gs h (lazyTree P flag A l s) := by
  induction A with
  | done => intros; trivial
  | hq r m k ih =>
    intro rate l s
    exact ⟨bot_le, ⟨gs + h, hq r m s, by rw [zero_add]⟩, fun p => ih _ (rate _) l p.2⟩
  | sign m k ih =>
    intro rate l s
    cases l with
    | zero => trivial
    | succ l => exact ⟨bot_le, ⟨0, by simp, by simp⟩, fun p => ih _ (rate _) l p.2⟩
  | other k ih =>
    intro rate l s; exact ⟨bot_le, ⟨0, by simp, by simp⟩, fun s' => ih rate l s'⟩
  | call q event price k ih =>
    rintro ⟨hg, ⟨o, ho, hgo⟩, hk⟩ l s
    refine ⟨hg, ⟨o, ?_, hgo⟩, fun p => ih _ (hk _) l p.2⟩
    rw [SpikeJ.pr_eq_ev] at ho ⊢
    simp only [callStep, expectedValue_bind, expectedValue_pure]
    have const (y : BitVec 256) := ev_const (otherStep P s) (if event y then 1 else 0)
    simpa only [const] using ho

theorem lazy_J_le (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool) (gs h : ℝ≥0∞)
    (hgs : gs ≠ ⊤) (hh : h ≠ ⊤)
    (hq : ∀ r m s, Pr[fun p => flag s p.2 = true | hqStep P r m s] ≤ gs + h)
    (A : AdvY G Msg D Qry) (hr : CallPriced gs h A) (l n : ℕ) (s : St G Msg D) :
    expectedValue (play (lazyTree P flag A l s) n) SpikeJ.J ≤ gs * n + (1 - (1 - h) ^ n) := by
  have bound := J3.lazy_survival P flag A l n s gs h hgs hh (lazy_good_priced P flag gs h hq A hr l s)
  have h1 : (1 - h) ^ n ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  have hfin : (1 - h) ^ n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc expectedValue (play (lazyTree P flag A l s) n) SpikeJ.J + (1 - h) ^ n
      ≤ gs * n + 1 := bound
    _ = gs * n + ((1 - (1 - h) ^ n) + (1 - h) ^ n) := by rw [tsub_add_cancel_of_le h1]
    _ = gs * n + (1 - (1 - h) ^ n) + (1 - h) ^ n := by rw [add_assoc]

end RunY

/-! ### Instantiation for the real scheme (`decPrm`) and `detExp` -/

theorem game_law_Y (dec : BitVec 256 → Option GoodDigest) (t : Query → BitVec 256)
    (A : Player) (Q L : ℕ) (F : CCore × Bool × ℝ≥0∞ → ℝ≥0∞)
    (hF : ∀ c b z, F ({ c with otherBad := b }, z) = F (c, z)) :
    expectedValue (detGameY (decPrm dec) t A Q L) F =
      expectedValue ($ᵗ MsgTab) fun pm => expectedValue (ST dec) fun T =>
        F (erunY (decPrm dec) (r0Of pm) T t A Q L emptyCore) := by
  have h := ev_congr_S (runY_eager (absorbs_SR dec) t A Q L emptyCore F hF) id
  simp only [expectedValue_bind, expectedValue_pure, ext_empty, id] at h
  unfold detGameY
  simp only [expectedValue_bind, expectedValue_pure]
  refine h.trans ?_
  unfold SR
  simp only [expectedValue_bind, expectedValue_pure, ev_const]

/-- Per-tape blind bill for `runY`: splits `detBadH` into `HasTag` (absorbed into `SpikeJ.J`)
and `EarlyException` (measured on `run (decPrm dec) (toAdv g A) n l (initSt b e)`!). -/
theorem blind_bill_Y (dec : BitVec 256 → Option GoodDigest) (A : Player) (g : Hash) (n l : ℕ)
    (b e : List GoodDigest) (length : l ≤ b.length) :
    expectedValue (runY (decPrm dec) g A n l (initSt b e))
        (fun p => ind (p.2.1 = true ∨ detBadH covL p.1.core) + p.2.2) ≤
      expectedValue (play (eagerTree (decPrm dec) (tagFlag covL (b ++ e)) g A l (initSt b e)) n) SpikeJ.J +
      Pr[fun s => EarlyException covL b e s.core | run (decPrm dec) (toAdv g A) n l (initSt b e)] := by
  classical
  let P := decPrm dec
  let s0 : CState := initSt b e
  have hEarly : expectedValue (runY P g A n l s0) (fun p => ind (EarlyException covL b e p.1.core)) =
      Pr[fun s => EarlyException covL b e s.core | run P (toAdv g A) n l s0] := by
    rw [probEvent_eq_ev_ind, ← runY_fst P g A n l s0, expectedValue_bind]
    simp only [expectedValue_pure]
  rw [← hEarly]
  have cmp := runY_le_play P (tagFlag covL (b ++ e)) (HasTag covL (b ++ e)) (skip_dec dec)
    (hq_detects_tag P covL (b ++ e))
    (fun m s p hp => by obtain ⟨ht, _⟩ := sign_logs P m s p hp; simp only [HasTag, ht, imp_self])
    g A n l s0 (by simp [s0, initSt, HasTag, emptyCore])
  refine le_trans ?_ (add_le_add cmp le_rfl)
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support; intro p hp
  have mem : p.1 ∈ support (run P (toAdv g A) n l s0) := by
    rw [← runY_fst P g A n l s0, mem_support_bind_iff]; exact ⟨p, hp, by simp⟩
  obtain ⟨_, hi⟩ := run_inv P b e (toAdv g A) n l s0 (inv_init b e l length) _ mem
  have hInd : ind (p.2.1 = true ∨ detBadH covL p.1.core) ≤
      ind (p.2.1 = true ∨ HasTag covL (b ++ e) p.1.core) + ind (EarlyException covL b e p.1.core) := by
    by_cases h : p.2.1 = true ∨ detBadH covL p.1.core
    · rw [ind_of h]
      rcases h with hit | bad
      · rw [ind_of (.inl hit : p.2.1 = true ∨ HasTag covL (b ++ e) p.1.core)]; exact le_self_add
      · rcases hidden_observed covL covL_mono hi bad with ht | he
        · rw [ind_of (.inr ht : p.2.1 = true ∨ HasTag covL (b ++ e) p.1.core)]; exact le_self_add
        · rw [ind_of he]; exact le_add_self
    · rw [ind_of_not h]; exact bot_le
  calc ind (p.2.1 = true ∨ detBadH covL p.1.core) + p.2.2
      ≤ (ind (p.2.1 = true ∨ HasTag covL (b ++ e) p.1.core) + ind (EarlyException covL b e p.1.core)) + p.2.2 :=
        add_le_add hInd le_rfl
    _ = (ind (p.2.1 = true ∨ HasTag covL (b ++ e) p.1.core) + p.2.2) + ind (EarlyException covL b e p.1.core) := by ring

/-- Lock step for `runV` vs `erunY`: tracks BOTH the check-event flag `B` AND the exact sum of
prices `pr` over all newly recorded checks! -/
theorem checks_priced (w : Plant) (pm : MsgTab) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    {H g : Hash} {V : DigTab}
    (digest : ∀ r m, dK w raw (H (S2795.Wire.wireHMsg (widen r) m)) = V (ofR r, m))
    (fiber : ∀ r m, H (S2795.Wire.wireHMsg (widen r) m) = fib ((r, m), V (ofR r, m)))
    (other : ∀ q, hMsgFrameM q = none → H q = g q)
    (B : List Check → Prop) (pr : Query → ℝ≥0∞) {α : Type} (p : OracleComp FSpec α) :
    ∀ i n l st c, Agrees g st → PkJ.J w pm raw V st c →
      (B (runV w pm raw H tp p i n l st).checks → B st.checks ∨
        (erunY (decPrm (dK w raw)) (r0Of pm) V g
          (playerY w raw fib tp (checkFlag w raw B) (fun _ q => pr q) p i st) n l c).2.1 = true) ∧
      ((runV w pm raw H tp p i n l st).checks.map fun ch => pr ch.2.2.1).sum =
        (st.checks.map fun ch => pr ch.2.2.1).sum +
          (erunY (decPrm (dK w raw)) (r0Of pm) V g
            (playerY w raw fib tp (checkFlag w raw B) (fun _ q => pr q) p i st) n l c).2.2 := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i n l st c _ _
    cases n <;> exact ⟨Or.inl, (add_zero _).symm⟩
  | query_bind q k ih =>
    intro i n l st c agree j
    rcases q with (a | q) | m
    · exact ih (coinOf tp i a) (i + 1) n l st c agree j
    · cases n with
      | zero =>
        rw [erunY_zero]
        exact ⟨Or.inl, (add_zero _).symm⟩
      | succ n =>
        let tail := fun y => playerY w raw fib tp (checkFlag w raw B) (fun _ q => pr q) (k y) i
        change (B (runV _ _ _ _ _ (k (callT w raw H st q).1) i n l (callT w raw H st q).2).checks →
            B st.checks ∨ (erunY _ _ _ g (hashY w raw fib (checkFlag w raw B) (fun _ q => pr q) st q tail) (n + 1) l c).2.1 = true) ∧
          ((runV _ _ _ _ _ (k (callT w raw H st q).1) i n l (callT w raw H st q).2).checks.map fun ch => pr ch.2.2.1).sum =
            (st.checks.map fun ch => pr ch.2.2.1).sum +
              (erunY _ _ _ g (hashY w raw fib (checkFlag w raw B) (fun _ q => pr q) st q tail) (n + 1) l c).2.2
        unfold hashY
        cases hd : hMsgFrameM q with
        | some a =>
          obtain ⟨r, m⟩ := a
          have yEq : H q = fib ((r, m), V (ofR r, m)) := by rw [wireHMsg_of_hMsgFrameM hd]; exact fiber r m
          have hcall : callT w raw H st q = (H q, { st with msgs := (r, m, H q) :: st.msgs }) := by
            unfold callT; rw [PkJ.openAns_hMsg hd, record_hMsg _ st hd]
          obtain ⟨ha, hj⟩ := j.hash r m (H q) (by rw [wireHMsg_of_hMsgFrameM hd]; exact digest r m)
          rw [hcall]
          simp only [erunY, ha, tail, ← yEq, record_hMsg _ st hd]
          exact ih _ i n l { st with msgs := (r, m, H q) :: st.msgs } _ agree hj
        | none =>
          have eq := other q hd
          unfold callT
          cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
          | some a =>
            simp only [erunY, tail]
            exact ih a i n l st c agree j
          | none =>
            rw [eq]
            cases hm : memo st q with
            | some y =>
              obtain ⟨ch, hc, hq, hy⟩ := memo_some hm
              have gy : g q = y := hq ▸ hy ▸ agree ch hc
              have old : st.record (wordsOf w.sr raw) q (g q) = st := by
                unfold DetSt.record; rw [hd]; exact if_pos ⟨ch, hc, hq⟩
              dsimp only
              rw [old, gy]
              simp only [erunY, tail]
              exact ih y i n l st c agree j
            | none =>
              have newList : st.record (wordsOf w.sr raw) q (g q) =
                  { st with checks := (st.sd, st.sw (wordsOf w.sr raw), q, g q) :: st.checks } := by
                unfold DetSt.record; rw [hd]; exact if_neg (memo_none hm)
              let st' := st.record (wordsOf w.sr raw) q (g q)
              have hj : PkJ.J w pm raw V st' c := by
                rw [show st' = _ from newList]; exact ⟨j.tinv, j.msgs, j.signed, j.sigs⟩
              obtain ⟨ih1, ih2⟩ := ih (g q) i n l st' c (agrees_record g st agree _ q) hj
              simp only [erunY, tail]
              constructor
              · intro bad
                cases hf : checkFlag w raw B st q (g q) with
                | true => exact .inr (by simp)
                | false =>
                  by_cases prev : B st.checks
                  · exact .inl prev
                  · have nb : ¬ B st'.checks := by simpa [st', newList, checkFlag, prev] using hf
                    exact .inr (by simpa using (ih1 bad).resolve_left nb)
              · rw [ih2, show st'.checks = (st.sd, st.sw (wordsOf w.sr raw), q, g q) :: st.checks by rw [show st' = _ from newList],
                  List.map_cons, List.sum_cons]
                ring
    · cases n with
      | zero =>
        rw [erunY_zero]
        exact ⟨Or.inl, (add_zero _).symm⟩
      | succ n => cases l with
        | zero => exact ⟨Or.inl, (add_zero _).symm⟩
        | succ l =>
          obtain ⟨he, hj⟩ := j.sign digest m
          let o := esignLookup V m (etouch (decPrm (dK w raw)) m (r0Of pm) V c)
          let a := signDone w raw st m (o.1.map fun y => (toR y.1, y.2))
          have he' : a = PkJ.signV w pm raw H st m := he
          have eq := PkJ.signV_checks w pm raw H st m
          obtain ⟨ih1, ih2⟩ := ih (PkJ.signV w pm raw H st m).1 i n l _ o.2
            (show Agrees g (PkJ.signV w pm raw H st m).2 by intro ch hc; exact agree _ (eq ▸ hc)) hj
          rw [eq] at ih1 ih2
          change (B (runV _ _ _ _ _ (k (PkJ.signV w pm raw H st m).1) i n l (PkJ.signV w pm raw H st m).2).checks →
              B st.checks ∨ (erunY _ _ _ g (playerY _ _ _ _ _ _ (k a.1) i a.2) n l o.2).2.1 = true) ∧
            ((runV _ _ _ _ _ (k (PkJ.signV w pm raw H st m).1) i n l (PkJ.signV w pm raw H st m).2).checks.map fun ch => pr ch.2.2.1).sum =
              (st.checks.map fun ch => pr ch.2.2.1).sum +
                (erunY _ _ _ g (playerY _ _ _ _ _ _ (k a.1) i a.2) n l o.2).2.2
          rw [he']
          exact ⟨ih1, ih2⟩

/-- Priced player for `detExp` → `detGameY`. -/
noncomputable abbrev pricedPlayer (B : Plant → CtrTab → List Check → Prop) (pr : Plant → Query → ℝ≥0∞)
    (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) : Player :=
  playerY w raw fib tp (checkFlag w raw (B w raw)) (fun _ q => pr w q) (prog adv w) 0 ⟨[], [], []⟩

/-- Joint projection of `ind (B ∨ HWin) + Σ pr` from `detExp` into `detGameY`. -/
theorem projection_Y (B : Plant → CtrTab → List Check → Prop) (empty : ∀ w raw, ¬ B w raw [])
    (pr : Plant → Query → ℝ≥0∞) (adv : Adversary Sizes69) (Q : ℕ) (D : Finset Query)
    (domain : ∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) :
    expectedValue (detExp Q adv) (fun x =>
        ind (B x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) + (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) ≤
      expectedValue (penv D adv) fun e =>
        expectedValue (detGameY e.P e.g (pricedPlayer B pr adv e.w e.raw e.fib e.tp) Q ShrincsGolf.LIFETIME)
          (fun z => ind (z.2.1 = true ∨ detBadH covL z.1) + z.2.2) := by
  classical
  unfold detExp penv
  simp only [expectedValue_bind, expectedValue_pure]
  apply expectedValue_mono; intro w
  rw [ev_swap]
  apply expectedValue_mono; intro raw
  simp only [fun pm => det_law w pm raw Q adv D (domain w pm raw)]
  rw [ev_swap]
  apply expectedValue_mono; intro g
  rw [ev_swap]
  apply expectedValue_mono_of_support; intro fib hf
  let A (tp) := pricedPlayer B pr adv w raw fib tp
  let F : CCore × Bool × ℝ≥0∞ → ℝ≥0∞ := fun z => ind (z.2.1 = true ∨ detBadH covL z.1) + z.2.2
  have invariant : ∀ c b z, F ({ c with otherBad := b }, z) = F (c, z) := fun _ _ _ => rfl
  have gl : ∀ tp, expectedValue (detGameY (decPrm (dK w raw)) (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME) F =
      expectedValue ($ᵗ MsgTab) fun pm => expectedValue (ST (dK w raw)) fun T =>
        F (erunY (decPrm (dK w raw)) (r0Of pm) T (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME emptyCore) :=
    fun tp => game_law_Y (dK w raw) (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME F invariant
  simp only [PEnv.P]
  simp_rw [show ∀ tp, expectedValue (detGameY (decPrm (dK w raw)) (extend D ∅ g) (pricedPlayer B pr adv w raw fib tp) Q ShrincsGolf.LIFETIME)
      (fun z => ind (z.2.1 = true ∨ detBadH covL z.1) + z.2.2) =
      expectedValue ($ᵗ MsgTab) (fun pm => expectedValue (ST (dK w raw)) fun T =>
        F (erunY (decPrm (dK w raw)) (r0Of pm) T (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME emptyCore)) from gl]
  simp only [ev_swap (ST (dK w raw)) (TS _)]
  rw [ev_swap]
  apply expectedValue_mono; intro tp
  apply expectedValue_mono; intro pm
  apply expectedValue_mono_of_support; intro T ht
  let g' := extend D ∅ g
  let H := mergeH g' fib T
  have fiber := mergeH_hMsg g' fib T
  have digest : ∀ r m, dK w raw (H (S2795.Wire.wireHMsg (widen r) m)) = T (ofR r, m) := by
    intro r m; rw [show H _ = _ from fiber r m]; exact dec_fib _ hf ht r m
  have other : ∀ q, hMsgFrameM q = none → H q = g' q := fun _ h => mergeH_other _ _ _ h
  have j := (lock (pm := pm) tp digest fiber other (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ emptyCore PkJ.J.empty).1
  obtain ⟨hflag, hsum⟩ := checks_priced w pm raw fib tp digest fiber other (B w raw) (pr w)
    (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ emptyCore (fun _ hc => nomatch hc) PkJ.J.empty
  dsimp only at hsum
  rw [List.map_nil, List.sum_nil, zero_add] at hsum
  refine add_le_add (S2795.Security.Proj.ind_mono ?_) hsum.le
  rintro (hb | hw)
  · exact .inl ((hflag hb).resolve_left (empty w raw))
  · right
    change detBadH covL (erunY _ _ T g' (A tp) Q ShrincsGolf.LIFETIME emptyCore).1
    rw [erunY_fst]
    have eq := player_eq_empty w raw fib tp (checkFlag w raw (B w raw)) (fun _ q => pr w q) g' (prog adv w)
    exact (show PkJ.J w pm raw T _ _ from j).win hw |> (fun h => eq ▸ h)

/-- Step-level priced rate certificate for `playerY`. -/
def TablePriced (w : Plant) (raw : CtrTab) (B : List Check → Prop) (pr : Query → ℝ≥0∞) (gs h : ℝ≥0∞) : Prop :=
  ∀ st q, hMsgFrameM q = none → openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q = none → memo st q = none →
    pr q ≤ gs ∧ ∃ o, Pr[fun y => checkFlag w raw B st q y = true | ($ᵗ BitVec 256)] ≤ o ∧ pr q + o ≤ gs + h

theorem playerY_priced (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) (B : List Check → Prop)
    (pr : Query → ℝ≥0∞) (gs h : ℝ≥0∞) (rate : TablePriced w raw B pr gs h)
    {α : Type} (p : OracleComp FSpec α) :
    ∀ i st, CallPriced gs h (playerY w raw fib tp (checkFlag w raw B) (fun _ q => pr q) p i st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind q k ih =>
    intro i st; rcases q with (a | q) | m
    · exact ih _ (i + 1) st
    · change CallPriced gs h (hashY w raw fib (checkFlag w raw B) (fun _ q => pr q) st q
        (fun y => playerY w raw fib tp _ _ (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a => obtain ⟨r, m⟩ := a; exact fun _ => ih _ i _
      | none =>
        cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a => exact ih a i st
        | none =>
          cases hm : memo st q with
          | some y => exact ih y i st
          | none =>
            obtain ⟨h1, h2⟩ := rate st q hd ho hm
            exact ⟨h1, h2, fun y => ih y i _⟩
    · exact fun o => ih _ i _

/-- Real `outputChecks` + `basePrice` satisfies `TablePriced` with linear floor
`repFloor = fr 1 (2^256) + mRep` and any `h` with `cE ≤ repFloor + h`. -/
theorem real_tablePriced (w : Plant) (raw : CtrTab) {h : ℝ≥0∞} (hc : cE ≤ repFloor + h) :
    TablePriced w raw (J3.outputChecks w raw) (basePrice w) repFloor h := by
  classical
  intro st q _ _ _
  refine ⟨basePrice_le_repFloor w q, outBound w q, ?_, (basePrice_add_outBound_le_cE w q).trans hc⟩
  refine (probEvent_mono fun y _ hy => ?_).trans (output_le_outBound w raw q)
  obtain ⟨hn, ch, hc', hit⟩ := of_decide_eq_true hy
  rcases List.mem_cons.1 hc' with rfl | hc'
  · exact hit
  · exact (hn ⟨ch, hc', hit⟩).elim

end ShrincsGolfCandidate.J4
