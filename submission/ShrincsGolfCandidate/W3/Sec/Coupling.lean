import ShrincsGolfCandidate.W3.Sec.VerifyForced

/-!
# Wave 3 Full Adaptive Coupling Theorem (`w3_coupling_bound`)

Connects `specSecurityExperiment adversary` directly to `w3Config.tapeBlindLaw w3RestLaw w3MkEnv
(exposedGame adversary) Q`:
1. `LiftsR` (return-value-dependent relational lifting) + `liftsR_of_lifts_support2` +
   compositional `cutWithRem`.
2. Polymorphic support lemmas for `blindMonitorStepC` and `ghostTapeStep`.
3. `Phase2Inv`: inductive invariant carried through `exposedKeygen`, `exposedInteract` (handling
   `.coin`, `.pub`, and both fresh & replay calls to `exposedSign m`), and `markPub (verifyTrace ...)`.
4. `terminal_forgery_false` rules out `(some true, _)` under `¬ IsBad sk bs`.
5. `w3_counted_expand_le_cut` + `evalSPMF_planted_tapeWorld_eq_world` + `ghostTapeStep_map_fst` +
   `simulateQ_blindMonitorStep_eq` establish `w3_coupling_bound`, the exact hypothesis required by
   `w3Config.blind_security_of_coupling`!
-/

namespace ShrincsGolfCandidate.W3.Sec.Coupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Sec.Events
open ShrincsGolfCandidate.W3.Sec.Circuit
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.BlindScheme
open ShrincsGolfCandidate.W3.Sec.BlindReduction
open ShrincsGolfCandidate.W3.Sec.SpecModel
open ShrincsGolfCandidate.W3.Sec.Preplant
open ShrincsGolfCandidate.W3.Sec.CouplingStep
open ShrincsGolfCandidate.W3.Sec.VerifyForced

local instance : DecidableEq w3Config.Source := inferInstanceAs (DecidableEq W3Source)

/-- Low 132 bits of the randomizer hash output `y`, matching `exposedSign`. -/
abbrev truncR132 (y : BitVec 256) : BitVec 132 := y.extractLsb' 0 132
noncomputable local instance : SampleableType (Table w3Config.Source) := inferInstanceAs (SampleableType (Table W3Source))

/-! ### 1. Return-Value-Dependent Lifting (`LiftsR`) and Compositional `cutWithRem` -/

def LiftsR {α S T : Type} (rel : α → S → T → Prop) (bad : T → Prop)
    (mx : ProbComp (α × S)) (my : ProbComp (α × T)) : Prop :=
  ∀ (f : α × S → ENNReal) (g : α × T → ENNReal),
    (∀ x, f x ≤ 1) →
    (∀ x, bad x.2 → g x = 1) →
    (∀ a s t, rel a s t → f (a, s) ≤ g (a, t)) →
    expectedValue mx f ≤ expectedValue my g

theorem liftsR_pure {α S T : Type} {rel : α → S → T → Prop} {bad : T → Prop}
    {a : α} {s : S} {t : T} (h : rel a s t) :
    LiftsR rel bad (pure (a, s)) (pure (a, t)) := by
  intro f g _ _ hcomp
  simp only [expectedValue_pure]
  exact hcomp a s t h

theorem liftsR_weaken {α S T : Type} {rel₁ rel₂ : α → S → T → Prop} {bad : T → Prop}
    {mx : ProbComp (α × S)} {my : ProbComp (α × T)}
    (himp : ∀ a s t, rel₁ a s t → rel₂ a s t) (h : LiftsR rel₁ bad mx my) :
    LiftsR rel₂ bad mx my := by
  intro f g hf hg hcomp
  exact h f g hf hg (fun a s t hr => hcomp a s t (himp a s t hr))

theorem liftsR_bind {α β S T : Type} {rel₁ : α → S → T → Prop} {rel₂ : β → S → T → Prop}
    {bad : T → Prop} {mx : ProbComp (α × S)} {my : ProbComp (α × T)}
    {fx : α → S → ProbComp (β × S)} {fy : α → T → ProbComp (β × T)}
    (h1 : LiftsR rel₁ bad mx my)
    (hbad : ∀ a t, bad t → ∀ z ∈ support (fy a t), bad z.2)
    (h2 : ∀ a s t, rel₁ a s t → LiftsR rel₂ bad (fx a s) (fy a t)) :
    LiftsR rel₂ bad (mx >>= fun p => fx p.1 p.2) (my >>= fun p => fy p.1 p.2) := by
  intro f g hf hg hcomp
  rw [expectedValue_bind, expectedValue_bind]
  apply h1
  · intro p
    have h := expectedValue_mono (fx p.1 p.2) hf
    simpa only [expectedValue_const probFailure_eq_zero] using h
  · intro p hp
    rw [← expectedValue_const (mx := fy p.1 p.2) probFailure_eq_zero 1]
    apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro z hz <;>
      rw [hg z (hbad p.1 p.2 hp z hz)]
  · intro a s t hr
    exact h2 a s t hr f g hf hg hcomp

theorem liftsR_map {α β S T : Type} {rel₁ : α → S → T → Prop} {rel₂ : β → S → T → Prop}
    {bad : T → Prop} {mx : ProbComp (α × S)} {my : ProbComp (α × T)}
    (fn : α → β) (himp : ∀ a s t, rel₁ a s t → rel₂ (fn a) s t)
    (h : LiftsR rel₁ bad mx my) :
    LiftsR rel₂ bad ((fun p => (fn p.1, p.2)) <$> mx) ((fun p => (fn p.1, p.2)) <$> my) := by
  intro f g hf hg hcomp
  rw [expectedValue_map, expectedValue_map]
  exact h (fun p => f (fn p.1, p.2)) (fun p => g (fn p.1, p.2))
    (fun p => hf _) (fun p hp => hg _ hp) (fun a s t hr => hcomp _ s t (himp a s t hr))

theorem liftsR_of_lifts_support2 {α S T : Type} {rel₀ : S → T → Prop} {bad : T → Prop}
    {mx : ProbComp (α × S)} {my : ProbComp (α × T)}
    (hlift : Lifts rel₀ bad mx my) {P : α → S → T → Prop}
    (hP : ∀ a s t, (a, s) ∈ support mx → (a, t) ∈ support my → rel₀ s t → P a s t) :
    LiftsR P bad mx my := by
  classical
  intro f g hf hg hcomp
  have heqL : expectedValue mx f =
      expectedValue mx (fun x => if x ∈ support mx then f x else 0) :=
    le_antisymm
      (expectedValue_mono_of_support (fun x hx => by simp [hx]))
      (expectedValue_mono_of_support (fun x hx => by simp [hx]))
  have heqR : expectedValue my g =
      expectedValue my (fun y => if y ∈ support my then g y else 1) :=
    le_antisymm
      (expectedValue_mono_of_support (fun y hy => by simp [hy]))
      (expectedValue_mono_of_support (fun y hy => by simp [hy]))
  rw [heqL, heqR]
  apply hlift
  · intro x; split_ifs; exact hf x; exact zero_le
  · intro y hy; split_ifs; exact hg y hy; rfl
  · intro a s t hr
    split_ifs with hx hy
    · exact hcomp a s t (hP a s t hx hy hr)
    · exact hf (a, s)
    · exact zero_le
    · exact zero_le

theorem liftsR_event {α S T : Type} {rel : α → S → T → Prop} {bad : T → Prop}
    {mx : ProbComp (α × S)} {my : ProbComp (α × T)}
    (hlift : LiftsR rel bad mx my) (e : α × S → Prop) (event : α × T → Prop)
    (flags : ∀ x, bad x.2 → event x)
    (closed : ∀ a s t, rel a s t → e (a, s) → event (a, t)) :
    Pr[e | mx] ≤ Pr[event | my] := by
  classical
  have ind {X : Type} (mu : ProbComp X) (E : X → Prop) :
      Pr[E | mu] = expectedValue mu (fun x => if E x then 1 else 0) := by
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun x => ?_
    by_cases h : E x <;> simp [h]
  rw [ind, ind]
  apply hlift
  · intro x; by_cases h : e x <;> simp [h]
  · intro x hx; simp [flags x hx]
  · intro a s t hr
    by_cases he : e (a, s)
    · simp [he, closed a s t hr he]
    · simp [he]

/-- Compositional version of `cut` returning the remaining query budget alongside `Option α`. -/
def cutWithRem {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (program : OracleComp spec α) : Nat → OracleComp spec (Option α × Nat) :=
  OracleComp.construct
    (fun a b => pure (some a, b))
    (fun q _ rec b =>
      if cost q ≤ b then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun y => rec y (b - cost q)
      else
        pure (none, b)) program

@[simp] theorem cutWithRem_pure {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (a : α) (b : Nat) : cutWithRem cost (pure a : OracleComp spec α) b = pure (some a, b) := rfl

theorem cutWithRem_query_bind {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (q : I) (k : spec.Range q → OracleComp spec α) (b : Nat) :
    cutWithRem cost ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= k) b =
      if cost q ≤ b then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun y =>
          cutWithRem cost (k y) (b - cost q)
      else pure (none, b) := rfl

theorem cutWithRem_query {I : Type} {spec : OracleSpec I} (cost : I → Nat)
    (q : I) (b : Nat) :
    cutWithRem cost (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) b =
      if cost q ≤ b then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun y =>
          pure (some y, b - cost q)
      else pure (none, b) := by
  simpa using cutWithRem_query_bind cost q pure b

theorem cutWithRem_bind {I α β : Type} {spec : OracleSpec I} (cost : I → Nat)
    (p : OracleComp spec α) (k : α → OracleComp spec β) :
    ∀ b : Nat, cutWithRem cost (p >>= k) b =
      cutWithRem cost p b >>= fun r =>
        match r.1 with
        | none => pure (none, r.2)
        | some a => cutWithRem cost (k a) r.2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro b; simp
  | query_bind q next ih =>
      intro b
      rw [bind_assoc, cutWithRem_query_bind, cutWithRem_query_bind]
      split_ifs
      · rw [bind_assoc]; exact bind_congr fun y => ih y _
      · simp

theorem cutWithRem_map {I α β : Type} {spec : OracleSpec I} (cost : I → Nat)
    (f : α → β) (p : OracleComp spec α) (b : Nat) :
    cutWithRem cost (f <$> p) b =
      (fun r : Option α × Nat => (r.1.map f, r.2)) <$> cutWithRem cost p b := by
  rw [map_eq_bind_pure_comp, cutWithRem_bind, map_eq_bind_pure_comp]
  refine bind_congr fun ⟨oa, rem⟩ => ?_
  cases oa <;> simp

theorem cut_eq_map_fst_cutWithRem {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (p : OracleComp spec α) :
    ∀ b : Nat, cut cost p b = Prod.fst <$> cutWithRem cost p b := by
  induction p using OracleComp.inductionOn with
  | pure a => intro b; simp
  | query_bind q next ih =>
      intro b
      rw [cut_query_bind, cutWithRem_query_bind]
      split_ifs
      · rw [map_bind]; exact bind_congr fun y => ih y _
      · simp

private theorem bad_persists_generic {I α T : Type} {spec : OracleSpec I}
    {ideal : QueryImpl spec (StateT T ProbComp)} {bad : T → Prop}
    (hsticky : ∀ (q : I) (t : T), bad t → ∀ z ∈ support ((ideal q).run t), bad z.2)
    (p : OracleComp spec α) :
    ∀ t : T, bad t → ∀ z ∈ support ((simulateQ ideal p).run t), bad z.2 := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro t hb z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
  | query_bind q k ih =>
      intro t hb z hz
      rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact ih y.1 y.2 (hsticky q t hb y hy) z hz

private theorem liftsR_query_bind {I β S T : Type} {spec : OracleSpec I}
    {real : QueryImpl spec (StateT S ProbComp)}
    {ideal : QueryImpl spec (StateT T ProbComp)}
    {q : I} {k : spec.Range q → OracleComp spec β}
    {rel₁ : spec.Range q → S → T → Prop} {rel₂ : β → S → T → Prop}
    {bad : T → Prop} {s : S} {t : T}
    (hsticky : ∀ (q' : I) (t' : T), bad t' → ∀ z ∈ support ((ideal q').run t'), bad z.2)
    (h1 : LiftsR rel₁ bad ((real q).run s) ((ideal q).run t))
    (h2 : ∀ y s₁ t₁, rel₁ y s₁ t₁ →
      LiftsR rel₂ bad ((simulateQ real (k y)).run s₁) ((simulateQ ideal (k y)).run t₁)) :
    LiftsR rel₂ bad
      ((simulateQ real ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= k)).run s)
      ((simulateQ ideal ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= k)).run t) := by
  rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
  exact liftsR_bind
    (fx := fun y s₁ => (simulateQ real (k y)).run s₁)
    (fy := fun y t₁ => (simulateQ ideal (k y)).run t₁)
    h1 (fun y t₁ hb => bad_persists_generic hsticky (k y) t₁ hb) h2

private theorem liftsR_sim_bind {I α β S T : Type} {spec : OracleSpec I}
    {real : QueryImpl spec (StateT S ProbComp)}
    {ideal : QueryImpl spec (StateT T ProbComp)}
    {p : OracleComp spec α} {k : α → OracleComp spec β}
    {rel₁ : α → S → T → Prop} {rel₂ : β → S → T → Prop}
    {bad : T → Prop} {s : S} {t : T}
    (hsticky : ∀ (q' : I) (t' : T), bad t' → ∀ z ∈ support ((ideal q').run t'), bad z.2)
    (h1 : LiftsR rel₁ bad ((simulateQ real p).run s) ((simulateQ ideal p).run t))
    (h2 : ∀ a s₁ t₁, rel₁ a s₁ t₁ →
      LiftsR rel₂ bad ((simulateQ real (k a)).run s₁) ((simulateQ ideal (k a)).run t₁)) :
    LiftsR rel₂ bad
      ((simulateQ real (p >>= k)).run s)
      ((simulateQ ideal (p >>= k)).run t) := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  exact liftsR_bind
    (fx := fun a s₁ => (simulateQ real (k a)).run s₁)
    (fy := fun a t₁ => (simulateQ ideal (k a)).run t₁)
    h1 (fun a t₁ hb => bad_persists_generic hsticky (k a) t₁ hb) h2

private theorem liftsR_sim_map {I α β S T : Type} {spec : OracleSpec I}
    {real : QueryImpl spec (StateT S ProbComp)}
    {ideal : QueryImpl spec (StateT T ProbComp)}
    {p : OracleComp spec α} (fn : α → β)
    {rel₁ : α → S → T → Prop} {rel₂ : β → S → T → Prop}
    {bad : T → Prop} {s : S} {t : T}
    (himp : ∀ a s' t', rel₁ a s' t' → rel₂ (fn a) s' t')
    (h : LiftsR rel₁ bad ((simulateQ real p).run s) ((simulateQ ideal p).run t)) :
    LiftsR rel₂ bad ((simulateQ real (fn <$> p)).run s) ((simulateQ ideal (fn <$> p)).run t) := by
  rw [simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map]
  exact liftsR_map fn himp h

/-! ### 2. Polymorphic Support Facts for `blindMonitorStepC` and `ghostTapeStep` -/

private theorem blindAnswer_serveResidual_signedR {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (q : Query)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128)))
    (st : BlindConfig.State C) (w : BitVec 256 × BlindConfig.State C)
    (hw : w ∈ support (simulateQ (blindAnswer g) (C.serveResidual q testOpt st))) :
    w.2.signedR = st.signedR := by
  rw [BlindConfig.blindAnswer_serveResidual] at hw
  cases hc : st.cache q with
  | some y =>
      rw [hc] at hw; simp only [support_pure, Set.mem_singleton_iff] at hw; subst hw; rfl
  | none =>
      rw [hc] at hw; simp only [support_map, Set.mem_image] at hw
      obtain ⟨_, _, rfl⟩ := hw; rfl

private theorem blindMonitorStep_signedR_pres {C : BlindConfig} [DecidableEq C.Source]
    (env : BlindConfig.AuxEnv C) (g : Table C.Source) (q : (MarkedSpec C.Sig).Domain)
    (hq : ∀ m, q ≠ .honestSignR m)
    (st : BlindConfig.State C) (gs : Record C.Source × Bool)
    (z : (MarkedSpec C.Sig).Range q × BlindStateC C)
    (hz : z ∈ support ((blindMonitorStepC env g q).run (st, gs))) :
    z.2.1.signedR = st.signedR := by
  dsimp only [blindMonitorStepC, StateT.run] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨res1, res2⟩, hres, hzeq⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq
  have hvis : res1 ∈ support (simulateQ (blindAnswer g) (C.blindStep env q st)) := by
    have hm : res1 ∈ support (Prod.fst <$> (simulateQ (blindMonitor g) (C.blindStep env q st)).run gs) := by
      rw [support_map]; exact ⟨(res1, res2), hres, rfl⟩
    rwa [blindMonitor_fst] at hm
  cases q with
  | honestSignR m => exact False.elim (hq m rfl)
  | coin n =>
      dsimp only [BlindConfig.blindStep] at hvis
      rw [simulateQ_query_bind] at hvis
      simp only [blindAnswer, observeWorld, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hvis
      obtain ⟨_, _, rfl⟩ := hvis; rfl
  | honestKeygen =>
      dsimp only [BlindConfig.blindStep] at hvis
      rw [BlindConfig.blindAnswer_discloseSource] at hvis
      simp only [support_pure, Set.mem_singleton_iff] at hvis; subst hvis; rfl
  | honestSignPow m r ctr =>
      dsimp only [BlindConfig.blindStep] at hvis
      cases hc : st.cache (C.qHmsg ctr m r) with
      | some y =>
          rw [hc] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; rfl
      | none =>
          rw [hc] at hvis
          simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, mem_support_bind_iff] at hvis
          obtain ⟨pb, _, idxR, _, rb, _, hvis⟩ := hvis
          split_ifs at hvis
          · cases ht : st.tapeRem with
            | cons row rem =>
                rw [ht] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                subst hvis; rfl
            | nil =>
                rw [ht] at hvis
                simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, simulateQ_pure,
                  mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
                obtain ⟨_, _, _, _, rfl⟩ := hvis; rfl
          · simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, simulateQ_pure,
              mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
            obtain ⟨_, _, _, _, rfl⟩ := hvis; rfl
  | honestSignBody pos idxs hs r powCtr =>
      dsimp only [BlindConfig.blindStep] at hvis
      cases hp : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with
      | none =>
          rw [hp] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; rfl
      | some p =>
          rw [hp] at hvis; dsimp only at hvis
          simp only [simulateQ_bind, BlindConfig.blindAnswer_discloseList, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; rfl
  | pub raw =>
      dsimp only [BlindConfig.blindStep] at hvis
      cases h1 : C.parseSkKeyed raw with
      | some skCand =>
          rw [h1] at hvis; dsimp only at hvis
          have h := blindAnswer_serveResidual_signedR g raw none _ res1 hvis; exact h
      | none =>
          rw [h1] at hvis; dsimp only at hvis
          cases h2 : C.parseHmsg raw with
          | some hm =>
              rw [h2] at hvis; dsimp only at hvis
              cases hc : st.cache raw with
              | some y =>
                  rw [hc] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                  subst hvis; rfl
              | none =>
                  rw [hc] at hvis
                  simp only [simulateQ_bind, BlindConfig.blindAnswer_freshRaw, simulateQ_pure,
                    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
                  obtain ⟨_, _, rfl⟩ := hvis; rfl
          | none =>
              rw [h2] at hvis; dsimp only at hvis
              cases h3 : C.parseDigestC raw with
              | some dc =>
                  rw [h3] at hvis; dsimp only at hvis
                  cases hs : st.seen (C.childRoot dc.1) with
                  | none =>
                      rw [hs] at hvis; dsimp only at hvis
                      simp only [simulateQ_bind, BlindConfig.blindAnswer_emitGuess, pure_bind] at hvis
                      have h := blindAnswer_serveResidual_signedR g raw _ _ res1 hvis; exact h
                  | some rHon =>
                      rw [hs] at hvis; dsimp only at hvis
                      split_ifs at hvis
                      · cases hg : (env.wotsPrefix dc.1)[dc.2.2.toNat]? with
                        | some y =>
                            rw [hg] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                            subst hvis; rfl
                        | none =>
                            rw [hg] at hvis; dsimp only at hvis
                            have h := blindAnswer_serveResidual_signedR g raw _ _ res1 hvis; exact h
                      · have h := blindAnswer_serveResidual_signedR g raw _ _ res1 hvis; exact h
              | none =>
                  rw [h3] at hvis; dsimp only at hvis
                  cases h4 : C.parseSite raw with
                  | some sx =>
                      rw [h4] at hvis; dsimp only at hvis
                      cases hi : inspectParents st.seen (C.parents sx.1) sx.2 with
                      | known =>
                          rw [hi] at hvis; dsimp only at hvis
                          simp only [simulateQ_bind, BlindConfig.blindAnswer_discloseSource, pure_bind,
                            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                          subst hvis; rfl
                      | different =>
                          rw [hi] at hvis; dsimp only at hvis
                          have h := blindAnswer_serveResidual_signedR g raw _ _ res1 hvis; exact h
                      | guess u x =>
                          rw [hi] at hvis; dsimp only at hvis
                          simp only [simulateQ_bind, BlindConfig.blindAnswer_emitGuess, pure_bind] at hvis
                          have h := blindAnswer_serveResidual_signedR g raw _ _ res1 hvis; exact h
                  | none =>
                      rw [h4] at hvis; dsimp only at hvis
                      have h := blindAnswer_serveResidual_signedR g raw none _ res1 hvis; exact h

private theorem blindMonitorStep_signR_support {C : BlindConfig} [DecidableEq C.Source]
    (env : BlindConfig.AuxEnv C) (g : Table C.Source) (m : Message)
    (st : BlindConfig.State C) (gs : Record C.Source × Bool)
    (z : BitVec 256 × BlindStateC C)
    (hz : z ∈ support ((blindMonitorStepC env g (.honestSignR m)).run (st, gs))) :
    (∀ y, st.signedR m = some y → z.1 = y ∧ z.2.1.signedR = st.signedR) ∧
    (st.signedR m = none →
      z.2.1.signedR = Function.update st.signedR m (some z.1) ∧
      (z.2.1.advanceHit = false → truncR132 z.1 ∉ targetsFor st.rLedger m)) := by
  dsimp only [blindMonitorStepC, StateT.run] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨res1, res2⟩, hres, hzeq⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq
  have hvis : res1 ∈ support (simulateQ (blindAnswer g) (C.blindStep env (.honestSignR m) st)) := by
    have hm : res1 ∈ support (Prod.fst <$> (simulateQ (blindMonitor g) (C.blindStep env (.honestSignR m) st)).run gs) := by
      rw [support_map]; exact ⟨(res1, res2), hres, rfl⟩
    rwa [blindMonitor_fst] at hm
  dsimp only [BlindConfig.blindStep] at hvis
  constructor
  · intro y hy
    rw [hy] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
    subst hvis; exact ⟨rfl, rfl⟩
  · intro hnone
    rw [hnone] at hvis
    simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, simulateQ_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
    obtain ⟨r, _, hi124, _, rfl⟩ := hvis
    refine ⟨rfl, fun hfalse hmem => ?_⟩
    have htr : truncR132 (BitVec.cast (by norm_num) (hi124 ++ r) : BitVec 256) = r := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [truncR132, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi]
    rw [htr] at hmem
    simp [hmem] at hfalse

private theorem w3_blind_signedR_pres (env : BlindConfig.AuxEnv w3Config) (g : Table w3Config.Source)
    (q : W3Marked.Domain) (hq : ∀ m, q ≠ .honestSignR m)
    (bs : BlindState) (z : W3Marked.Range q × BlindState)
    (hz : z ∈ support ((blindMonitorStep env g q).run bs)) :
    z.2.1.signedR = bs.1.signedR := by
  rcases bs with ⟨st, gs⟩
  rw [blindMonitorStep_eq_C] at hz
  exact blindMonitorStep_signedR_pres (C := w3Config) env g q hq st gs z hz

private theorem one_step_signedR_pres_lifts (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (q : W3Marked.Domain) (hq : ∀ m, q ≠ .honestSignR m) (rs : RealState) (bs : BlindState)
    (hrel : CoupleRel sk g hi wp tape rs bs) :
    LiftsR (fun y rs₁ bs₁ =>
        (y, rs₁) ∈ support ((ghostTapeStep sk q).run rs) ∧
        CoupleRel sk g hi wp tape rs₁ bs₁ ∧
        bs₁.1.signedR = bs.1.signedR)
      (IsBad sk)
      ((ghostTapeStep sk q).run rs)
      ((blindMonitorStep (w3MkEnv tape (hi, wp)) g q).run bs) :=
  liftsR_of_lifts_support2 (one_step_lifts sk g hi wp hwp tape q rs bs hrel)
    (fun y _rs₁ bs₁ hmx hmy hrel₁ =>
      ⟨hmx, hrel₁, w3_blind_signedR_pres (w3MkEnv tape (hi, wp)) g q hq bs (y, bs₁) hmy⟩)

private theorem w3_blind_signR_support (env : BlindConfig.AuxEnv w3Config) (g : Table w3Config.Source)
    (m : Message) (bs : BlindState) (z : BitVec 256 × BlindState)
    (hz : z ∈ support ((blindMonitorStep env g (.honestSignR m)).run bs)) :
    (∀ y, bs.1.signedR m = some y → z.1 = y ∧ z.2.1.signedR = bs.1.signedR) ∧
    (bs.1.signedR m = none →
      z.2.1.signedR = Function.update bs.1.signedR m (some z.1) ∧
      (z.2.1.advanceHit = false → truncR132 z.1 ∉ targetsFor bs.1.rLedger m)) :=
  blindMonitorStep_signR_support (C := w3Config) env g m bs.1 bs.2 z hz

/-- Cache extension relation: every previously cached entry keeps its value. -/
def CacheExtends (c₁ c₂ : QueryCache HashSpec) : Prop :=
  ∀ q y, c₁ q = some y → c₂ q = some y

theorem cacheExtends_refl (c : QueryCache HashSpec) : CacheExtends c c :=
  fun _ _ h => h

theorem cacheExtends_trans {c₁ c₂ c₃ : QueryCache HashSpec}
    (h12 : CacheExtends c₁ c₂) (h23 : CacheExtends c₂ c₃) : CacheExtends c₁ c₃ :=
  fun q y h => h23 q y (h12 q y h)

private theorem ghostTapeStep_coin_support (sk : SecretKey) (n : Nat) (rs : RealState)
    (z : Fin (n + 1) × RealState) (hz : z ∈ support ((ghostTapeStep sk (.coin n)).run rs)) :
    z.2 = rs := by
  rcases rs with ⟨c, rem, gh⟩
  have hrun : (ghostTapeStep sk (.coin n)).run (c, rem, gh) =
      ((fun a => (a, c)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _)) >>=
        fun r => pure (r.1, (r.2, rem, gh)) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    congr 1
  rw [hrun, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨_, _, hzeq⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq; rfl

private theorem ghostTapeStep_pub_support (sk : SecretKey) (raw : Query)
    (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (z : BitVec 256 × RealState)
    (hz : z ∈ support ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))) :
    CacheExtends c z.2.1 ∧
    z.2.1 raw = some z.1 ∧
    z.2.2.1 = rem ∧
    z.2.2.2 = { gh with pubQueried := Function.update gh.pubQueried raw true } := by
  have hrun : (ghostTapeStep sk (.pub raw)).run (c, rem, gh) =
      (HashSpec.randomOracle raw).run c >>=
        fun r => pure (r.1, (r.2, rem, { gh with pubQueried := Function.update gh.pubQueried raw true })) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    congr 1
    change (simulateQ worldOracle (liftM (OracleSpec.query (spec := World) (.inr raw)))).run c = _
    rw [simulateQ_query]; change (id <$> worldOracle (.inr raw)).run c = _; rw [id_map]; rfl
  rw [hrun, randomOracle.run_eq] at hz
  cases hc : c raw with
  | some y =>
      rw [hc] at hz; simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨cacheExtends_refl c, hc, rfl, rfl⟩
  | none =>
      rw [hc] at hz
      simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, _, rfl⟩ := hz
      refine ⟨?_, QueryCache.cacheQuery_self c raw y, rfl, rfl⟩
      intro q' v hv
      by_cases heq : q' = raw
      · subst heq; rw [hc] at hv; cases hv
      · dsimp only; rwa [QueryCache.cacheQuery_of_ne c y heq]

private theorem ghostTapeStep_signR_support (sk : SecretKey) (m : Message)
    (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (z : BitVec 256 × RealState)
    (hz : z ∈ support ((ghostTapeStep sk (.honestSignR m)).run (c, rem, gh))) :
    CacheExtends c z.2.1 ∧
    (∀ q, q ≠ qR sk m → z.2.1 q = c q) ∧
    z.2.2 = (rem, gh) := by
  have hrun : (ghostTapeStep sk (.honestSignR m)).run (c, rem, gh) =
      (HashSpec.randomOracle (qR sk m)).run c >>= fun r => pure (r.1, (r.2, rem, gh)) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    congr 1
    change (simulateQ worldOracle (liftM (OracleSpec.query (spec := World) (.inr (qR sk m))))).run c = _
    rw [simulateQ_query]; change (id <$> worldOracle (.inr (qR sk m))).run c = _; rw [id_map]; rfl
  rw [hrun, randomOracle.run_eq] at hz
  cases hc : c (qR sk m) with
  | some y =>
      rw [hc] at hz; simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨cacheExtends_refl c, fun _ _ => rfl, rfl⟩
  | none =>
      rw [hc] at hz
      simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, _, rfl⟩ := hz
      refine ⟨?_, fun q hne => QueryCache.cacheQuery_of_ne c y hne, rfl⟩
      intro q' v hv
      by_cases heq : q' = qR sk m
      · subst heq; rw [hc] at hv; cases hv
      · dsimp only; rwa [QueryCache.cacheQuery_of_ne c y heq]

private theorem ghostTapeStep_signPow_cached (sk : SecretKey) (m : Message) (r : BitVec 132)
    (ctr : BitVec 28) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (y : BitVec 256) (hc : c (w3QHmsg ctr m r) = some y) :
    (ghostTapeStep sk (.honestSignPow m r ctr)).run (c, rem, gh) = pure (y, (c, rem, gh)) := by
  dsimp only [ghostTapeStep, StateT.run]; rw [hc]

private theorem ghostTapeStep_signPow_fresh (sk : SecretKey) (m : Message) (r : BitVec 132)
    (ctr : BitVec 28) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (hrem_acc : ∀ row ∈ rem, w3IdxAccept row.2.1 = true)
    (hc : c (w3QHmsg ctr m r) = none) (z : BitVec 256 × RealState)
    (hz : z ∈ support ((ghostTapeStep sk (.honestSignPow m r ctr)).run (c, rem, gh))) :
    z.2.1 = c.cacheQuery (w3QHmsg ctr m r) z.1 ∧
    z.2.2.2.signedBodies = gh.signedBodies ∧
    z.2.2.2.pubQueried = gh.pubQueried ∧
    z.2.2.2.honestHmsg = Function.update gh.honestHmsg (w3QHmsg ctr m r) true ∧
    (cpAccept z.1 = false → z.2.2.2.tapePops = gh.tapePops ∧ z.2.2.1 = rem) ∧
    (cpAccept z.1 = true → z.2.2.2.tapePops = gh.tapePops + 1 ∧
      ∀ row rem', rem = row :: rem' → (hmsgPos z.1, hmsgCporsIdx z.1, hmsgCporsH z.1) = row) := by
  dsimp only [ghostTapeStep, StateT.run] at hz
  rw [hc] at hz
  rw [mem_support_bind_iff] at hz; obtain ⟨pb, _, hz⟩ := hz
  rw [mem_support_bind_iff] at hz; obtain ⟨idxRaw, _, hz⟩ := hz
  rw [mem_support_bind_iff] at hz; obtain ⟨rb, _, hz⟩ := hz
  by_cases hok : (powOk pb && w3IdxAccept idxRaw) = true
  · rw [if_pos hok] at hz
    have hpb : powOk pb = true := (Bool.and_eq_true _ _ |>.mp hok).1
    cases hrem : rem with
    | cons row rem' =>
        rw [hrem] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
        have hrow_acc : w3IdxAccept row.2.1 = true := hrem_acc row (by rw [hrem]; exact List.mem_cons_self ..)
        have hpg : cpAccept (w3SplitHmsg.symm (row.1, pb, row.2.1, row.2.2, rb)) = true := by
          rw [cpAccept_eq_pow_and_idx, Equiv.apply_symm_apply]
          simp [hpb, hrow_acc]
        refine ⟨rfl, rfl, rfl, rfl, (fun hf => by rw [hpg] at hf; cases hf), fun _ => ⟨rfl, ?_⟩⟩
        intro row₀ rem₀ heq
        simp only [List.cons.injEq] at heq; rcases heq with ⟨rfl, _⟩
        have hsp := w3SplitHmsg.apply_symm_apply (row.1, pb, row.2.1, row.2.2, rb)
        have h1 : hmsgPos (w3SplitHmsg.symm (row.1, pb, row.2.1, row.2.2, rb)) = row.1 :=
          congrArg Prod.fst hsp
        have h2 : hmsgCporsIdx (w3SplitHmsg.symm (row.1, pb, row.2.1, row.2.2, rb)) = row.2.1 :=
          congrArg (fun x => x.2.2.1) hsp
        have h3 : hmsgCporsH (w3SplitHmsg.symm (row.1, pb, row.2.1, row.2.2, rb)) = row.2.2 :=
          congrArg (fun x => x.2.2.2.1) hsp
        rw [h1, h2, h3]
    | nil =>
        rw [hrem] at hz
        rw [mem_support_bind_iff] at hz; obtain ⟨pos, _, hz⟩ := hz
        rw [mem_support_bind_iff] at hz; obtain ⟨h, _, hzeq⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq
        have hpg : cpAccept (w3SplitHmsg.symm (pos, pb, idxRaw, h, rb)) = true := by
          rw [cpAccept_eq_pow_and_idx, Equiv.apply_symm_apply]
          exact hok
        exact ⟨rfl, rfl, rfl, rfl, (fun hf => by rw [hpg] at hf; cases hf),
          fun _ => ⟨rfl, fun _ _ h => by cases h⟩⟩
  · rw [if_neg hok] at hz
    rw [mem_support_bind_iff] at hz; obtain ⟨pos, _, hz⟩ := hz
    rw [mem_support_bind_iff] at hz; obtain ⟨h, _, hzeq⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq
    have hpg : cpAccept (w3SplitHmsg.symm (pos, pb, idxRaw, h, rb)) = false := by
      rw [cpAccept_eq_pow_and_idx, Equiv.apply_symm_apply]
      exact Bool.eq_false_iff.mpr hok
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun ht => by rw [hpg] at ht; cases ht⟩

private theorem ghostTapeStep_signBody_planted {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    (hwp : ∀ w, ValidWotsPrefix (wp w)) {c : QueryCache HashSpec}
    (hpl : ExtendsPlanted sk g hi wp c) (rem : DigestTape) (gh : GhostTrace)
    (pos : Pos) (idxs : CporsIdx) (hs : CporsH) (r : BitVec 132) (powCtr : BitVec 28) :
    (ghostTapeStep sk (.honestSignBody pos idxs hs r powCtr)).run (c, rem, gh) =
      let sigOpt := (w3SignBodyPlan wp pos idxs hs r powCtr).map (fun p => p.2 g)
      pure (sigOpt, (c, rem, if sigOpt.isSome then { gh with signedBodies := (pos, idxs, hs) :: gh.signedBodies } else gh)) := by
  dsimp only [ghostTapeStep, w3Expand, StateT.run]
  change ((simulateQ worldOracle (liftM (signBodyCore sk pos idxs hs r powCtr) : OracleComp World _)).run c) >>= _ = _
  rw [eval_signBodyCore_planted hpl hwp pos idxs hs r powCtr, pure_bind]

private theorem ghostTapeStep_keygen_planted {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {c : QueryCache HashSpec} (hpl : ExtendsPlanted sk g hi wp c)
    (rem : DigestTape) (gh : GhostTrace) :
    (ghostTapeStep sk .honestKeygen).run (c, rem, gh) = pure (g w3PkSource, (c, rem, gh)) := by
  dsimp only [ghostTapeStep, w3Expand, StateT.run]
  change ((simulateQ worldOracle (liftM (keygenCore sk) : OracleComp World PublicKey)).run c) >>= _ = _
  rw [eval_keygenCore_planted hpl, pure_bind]

/-! ### 3. Phase-2 Inductive Invariant & Adaptive `exposedGame` Coupling -/

/-- Full Phase-2 invariant carried across `adversary pk` under `cutWithRem`. -/
structure Phase2Inv (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (tape : DigestTape) (log : SigningLog W3_SIZES) (rs : RealState) (bs : BlindState) : Prop where
  rel : CoupleRel sk g hi wp tape rs bs
  pops_le : rs.2.2.tapePops ≤ log.length
  sb_in_tape : ∀ row ∈ rs.2.2.signedBodies, row ∈ tape ∨ tape.length < rs.2.2.tapePops
  hm_cached : ∀ q, rs.2.2.honestHmsg q = true → (rs.1 q).isSome
  hm_signed : ∀ ctr m r, rs.2.2.honestHmsg (w3QHmsg ctr m r) = true →
    ∃ rRaw, bs.1.signedR m = some rRaw ∧ r = truncR132 rRaw
  replay : ∀ m rRaw, bs.1.signedR m = some rRaw →
    let r := truncR132 rRaw
    (∀ k < T_CPORS, ∃ d, rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some d ∧ cpAccept d = false) ∨
    (∃ ctr₀ < T_CPORS, ∃ d₀,
      (∀ k < ctr₀, ∃ dk, rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some dk ∧ cpAccept dk = false) ∧
      rs.1 (w3QHmsg (BitVec.ofNat 28 ctr₀) m r) = some d₀ ∧
      cpAccept d₀ = true ∧
      ((hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs.2.2.tapePops))
  hm_log : ∀ ctr m r d us buildSig,
    rs.2.2.honestHmsg (w3QHmsg ctr m r) = true →
    rs.1 (w3QHmsg ctr m r) = some d →
    cpAccept d = true →
    w3SignBodyPlan wp (hmsgPos d) (hmsgCporsIdx d) (hmsgCporsH d) r ctr = some (us, buildSig) →
    log.Contains m (buildSig g)

private theorem phase2Inv_of_passive_step {sk : SecretKey} {g : Table w3Config.Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {log : SigningLog W3_SIZES} {rs rs' : RealState} {bs bs' : BlindState}
    (hinv : Phase2Inv sk g hi wp tape log rs bs)
    (hrel' : CoupleRel sk g hi wp tape rs' bs')
    (hcext : CacheExtends rs.1 rs'.1)
    (hsr : bs'.1.signedR = bs.1.signedR)
    (hgh_sb : rs'.2.2.signedBodies = rs.2.2.signedBodies)
    (hgh_hm : rs'.2.2.honestHmsg = rs.2.2.honestHmsg)
    (hgh_pops : rs'.2.2.tapePops = rs.2.2.tapePops) :
    Phase2Inv sk g hi wp tape log rs' bs' where
  rel := hrel'
  pops_le := by rw [hgh_pops]; exact hinv.pops_le
  sb_in_tape := by rw [hgh_sb, hgh_pops]; exact hinv.sb_in_tape
  hm_cached q hhm := by
    rw [hgh_hm] at hhm
    have h0 := hinv.hm_cached q hhm
    cases hc : rs.1 q with
    | none => rw [hc] at h0; simp at h0
    | some y => rw [hcext q y hc]; simp
  hm_signed ctr m r hhm := by rw [hgh_hm] at hhm; rw [hsr]; exact hinv.hm_signed ctr m r hhm
  replay m rRaw hsr' := by
    rw [hsr] at hsr'
    rcases hinv.replay m rRaw hsr' with hfail | ⟨ctr₀, hlt, d₀, hpre, hc₀, hpg, hrow⟩
    · left; intro k hk; obtain ⟨d, hd, hpg⟩ := hfail k hk; exact ⟨d, hcext _ _ hd, hpg⟩
    · right; refine ⟨ctr₀, hlt, d₀, fun k hk => ?_, hcext _ _ hc₀, hpg, by rw [hgh_pops]; exact hrow⟩
      obtain ⟨dk, hdk, hpgk⟩ := hpre k hk; exact ⟨dk, hcext _ _ hdk, hpgk⟩
  hm_log ctr m r d us buildSig hhm hc hpg hpl := by
    rw [hgh_hm] at hhm
    have h0 := hinv.hm_cached _ hhm
    cases hc0 : rs.1 (w3QHmsg ctr m r) with
    | none => rw [hc0] at h0; simp at h0
    | some d0 =>
        have h1 := hcext _ _ hc0
        rw [hc, Option.some.injEq] at h1
        subst h1
        exact hinv.hm_log ctr m r d us buildSig hhm hc0 hpg hpl

private theorem bitvec28_ofNat_inj_lt {a b : Nat} (ha : a < T_CPORS) (hb : b < T_CPORS)
    (h : BitVec.ofNat 28 a = BitVec.ofNat 28 b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h1
  have ha' : a < 2 ^ 28 := lt_trans ha (by decide)
  have hb' : b < 2 ^ 28 := lt_trans hb (by decide)
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1

/-- Replay `exposedPowGrindLoop` when all prefix queries are already cached in `rs.1`. -/
private theorem liftsR_powGrind_cached (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (m : Message) (r : BitVec 132) :
    ∀ (rem_it ctr B : Nat) (rs : RealState) (bs : BlindState),
      CoupleRel sk g hi wp tape rs bs →
      ((∀ k, ctr ≤ k → k < ctr + rem_it → ∃ d, rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some d ∧ cpAccept d = false) ∨
       (∃ ctr₀, ctr ≤ ctr₀ ∧ ctr₀ < ctr + rem_it ∧ ∃ d₀,
         (∀ k, ctr ≤ k → k < ctr₀ → ∃ dk, rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some dk ∧ cpAccept dk = false) ∧
         rs.1 (w3QHmsg (BitVec.ofNat 28 ctr₀) m r) = some d₀ ∧ cpAccept d₀ = true ∧
         ((hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs.2.2.tapePops))) →
      LiftsR
        (fun (res : Option (Option (BitVec 28 × BitVec 256) × Nat) × Nat) rs' bs' =>
          ∀ p, res.1 = some p →
            CoupleRel sk g hi wp tape rs' bs' ∧ rs' = rs ∧ bs'.1.signedR = bs.1.signedR ∧
            (∀ powCtr d₀, p.1 = some (powCtr, d₀) →
              (hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs.2.2.tapePops))
        (IsBad sk)
        ((simulateQ (ghostTapeStep sk) (cutWithRem markedCost (exposedPowGrindLoop m r rem_it ctr) B)).run rs)
        ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
          (cutWithRem markedCost (exposedPowGrindLoop m r rem_it ctr) B)).run bs)
  | 0, ctr, B, rs, bs, hrel, _ => by
      simp only [exposedPowGrindLoop, cutWithRem_pure, simulateQ_pure, StateT.run_pure]
      refine liftsR_pure ?_
      intro p hp; simp only [Option.some.injEq] at hp; subst hp
      exact ⟨hrel, rfl, rfl, fun _ _ h => by cases h⟩
  | rem_it + 1, ctr, B, rs, bs, hrel, hcases => by
      unfold exposedPowGrindLoop
      rw [cutWithRem_query_bind]
      by_cases hB : markedCost (Sig := Bytes SIG_BYTES) (.honestSignPow m r (BitVec.ofNat 28 ctr)) ≤ B
      · rw [if_pos hB]
        -- Extract cached value at ctr
        have hstep_val :
            (∃ d, rs.1 (w3QHmsg (BitVec.ofNat 28 ctr) m r) = some d ∧ cpAccept d = false ∧
              ((∀ k, ctr + 1 ≤ k → k < (ctr + 1) + rem_it → ∃ d', rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some d' ∧ cpAccept d' = false) ∨
               (∃ ctr₀, ctr + 1 ≤ ctr₀ ∧ ctr₀ < (ctr + 1) + rem_it ∧ ∃ d₀,
                 (∀ k, ctr + 1 ≤ k → k < ctr₀ → ∃ dk, rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some dk ∧ cpAccept dk = false) ∧
                 rs.1 (w3QHmsg (BitVec.ofNat 28 ctr₀) m r) = some d₀ ∧ cpAccept d₀ = true ∧
                 ((hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs.2.2.tapePops)))) ∨
            (∃ d₀, rs.1 (w3QHmsg (BitVec.ofNat 28 ctr) m r) = some d₀ ∧ cpAccept d₀ = true ∧
              ((hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs.2.2.tapePops)) := by
          rcases hcases with hfail | ⟨ctr₀, hge, hlt, d₀, hpre, hc₀, hpg₀, hrow₀⟩
          · obtain ⟨d, hd, hpg⟩ := hfail ctr (le_refl _) (by omega)
            exact Or.inl ⟨d, hd, hpg, Or.inl (fun k hk1 hk2 => hfail k (by omega) (by omega))⟩
          · by_cases heq : ctr = ctr₀
            · subst heq; exact Or.inr ⟨d₀, hc₀, hpg₀, hrow₀⟩
            · obtain ⟨d, hd, hpg⟩ := hpre ctr (le_refl _) (by omega)
              exact Or.inl ⟨d, hd, hpg, Or.inr ⟨ctr₀, by omega, by omega, d₀,
                fun k hk1 hk2 => hpre k (by omega) hk2, hc₀, hpg₀, hrow₀⟩⟩
        have hq_lift : LiftsR
            (fun y rs₁ bs₁ => CoupleRel sk g hi wp tape rs₁ bs₁ ∧ rs₁ = rs ∧
              bs₁.1.signedR = bs.1.signedR ∧ rs.1 (w3QHmsg (BitVec.ofNat 28 ctr) m r) = some y)
            (IsBad sk)
            ((ghostTapeStep sk (.honestSignPow m r (BitVec.ofNat 28 ctr))).run rs)
            ((blindMonitorStep (w3MkEnv tape (hi, wp)) g (.honestSignPow m r (BitVec.ofNat 28 ctr))).run bs) := by
          refine liftsR_weaken ?_ (one_step_signedR_pres_lifts sk g hi wp hwp tape (.honestSignPow m r (BitVec.ofNat 28 ctr)) (fun _ h => by cases h) rs bs hrel)
          intro y rs₁ bs₁ ⟨hmx, hrel₁, hsr₁⟩
          rcases hstep_val with ⟨d, hd, _, _⟩ | ⟨d₀, hd, _, _⟩
          · rw [ghostTapeStep_signPow_cached sk m r _ rs.1 rs.2.1 rs.2.2 d hd, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hmx
            rcases hmx with ⟨rfl, rfl⟩
            exact ⟨hrel₁, rfl, hsr₁, hd⟩
          · rw [ghostTapeStep_signPow_cached sk m r _ rs.1 rs.2.1 rs.2.2 d₀ hd, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hmx
            rcases hmx with ⟨rfl, rfl⟩
            exact ⟨hrel₁, rfl, hsr₁, hd⟩
        refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hq_lift ?_
        intro y rs₁ bs₁ ⟨hrel₁, hrs₁, hsr₁, hyc⟩
        subst rs₁
        rcases hstep_val with ⟨d, hd, hpg, hnext⟩ | ⟨d₀, hd, hpg, hrow₀⟩
        · rw [hd, Option.some.injEq] at hyc; subst hyc
          simp only [hpg, Bool.false_eq_true, ↓reduceIte]
          rw [cutWithRem_bind]
          refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g)
            (liftsR_powGrind_cached sk g hi wp hwp tape m r rem_it (ctr + 1) _ rs bs₁ hrel₁ hnext) ?_
          intro res rs₂ bs₂ hrec
          cases ho : res.1 with
          | none =>
              dsimp only
              simp only [simulateQ_pure, StateT.run_pure]
              exact liftsR_pure fun p hp => by cases hp
          | some p =>
              dsimp only
              obtain ⟨hrel₂, rfl, hsr₂, hrow₂⟩ := hrec p ho
              simp only [cutWithRem_pure, simulateQ_pure, StateT.run_pure]
              refine liftsR_pure fun p' hp' => ?_
              simp only [Option.some.injEq] at hp'; subst hp'
              exact ⟨hrel₂, rfl, hsr₂.trans hsr₁, hrow₂⟩
        · rw [hd, Option.some.injEq] at hyc; subst hyc
          simp only [hpg, ↓reduceIte, cutWithRem_pure, simulateQ_pure, StateT.run_pure]
          refine liftsR_pure fun p hp => ?_
          simp only [Option.some.injEq] at hp; subst hp
          refine ⟨hrel₁, rfl, hsr₁, fun powCtr d' hsome => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨_, rfl⟩
          exact hrow₀
      · rw [if_neg hB, simulateQ_pure, StateT.run_pure]
        exact liftsR_pure fun p hp => by cases hp

/-- Fresh `exposedPowGrindLoop` when EVERY `w3QHmsg (BitVec.ofNat 28 k) m r` for `ctr ≤ k < ctr + rem_it`
is uncached in `rs.1`! Increments `tapePops` by at most 1 (0 on failure, 1 on acceptance), sets
`honestHmsg` only on the queried slots `ctr .. ctr₀`, and guarantees the accepted row lies on `tape`
whenever `tapePops ≤ tape.length`. -/
private theorem rem_acc_of_coupleRel {sk g hi wp tape rs bs}
    (htape_acc : ∀ row ∈ tape, w3IdxAccept row.2.1 = true)
    (hrel : CoupleRel sk g hi wp tape rs bs) :
    ∀ row ∈ rs.2.1, w3IdxAccept row.2.1 = true := by
  intro row hrow
  rw [hrel.rem_eq] at hrow
  by_cases hle : rs.2.2.tapePops ≤ tape.length
  · obtain ⟨pref, _, hpapp⟩ := hrel.tape_suffix.1 hle
    exact htape_acc row (by rw [← hpapp]; exact List.mem_append_right pref hrow)
  · have hnil := hrel.tape_suffix.2 (by omega)
    rw [hnil] at hrow; cases hrow

private theorem liftsR_powGrind_fresh (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape) (htape_acc : ∀ row ∈ tape, w3IdxAccept row.2.1 = true)
    (m : Message) (r : BitVec 132) :
    ∀ (rem_it ctr B : Nat) (_hbound : ctr + rem_it ≤ T_CPORS) (rs : RealState) (bs : BlindState),
      CoupleRel sk g hi wp tape rs bs →
      (∀ k, ctr ≤ k → k < ctr + rem_it → rs.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = none) →
      LiftsR
        (fun (res : Option (Option (BitVec 28 × BitVec 256) × Nat) × Nat) rs' bs' =>
          ∀ p, res.1 = some p →
            CoupleRel sk g hi wp tape rs' bs' ∧
            CacheExtends rs.1 rs'.1 ∧
            bs'.1.signedR = bs.1.signedR ∧
            rs'.2.2.signedBodies = rs.2.2.signedBodies ∧
            (∀ q, rs'.2.2.honestHmsg q = true → rs.2.2.honestHmsg q = true ∨
              ∃ k, ctr ≤ k ∧ k < ctr + rem_it ∧ q = w3QHmsg (BitVec.ofNat 28 k) m r ∧
                (∃ d, rs'.1 q = some d ∧ (cpAccept d = false ∨ p.1 = some (BitVec.ofNat 28 k, d)))) ∧
            (p.1 = none →
              rs'.2.2.tapePops = rs.2.2.tapePops ∧
              ∀ k, ctr ≤ k → k < ctr + rem_it → ∃ d, rs'.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some d ∧ cpAccept d = false) ∧
            (∀ powCtr d₀, p.1 = some (powCtr, d₀) →
              rs'.2.2.tapePops = rs.2.2.tapePops + 1 ∧
              ∃ ctr₀, ctr ≤ ctr₀ ∧ ctr₀ < ctr + rem_it ∧ powCtr = BitVec.ofNat 28 ctr₀ ∧
                (∀ k, ctr ≤ k → k < ctr₀ → ∃ dk, rs'.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = some dk ∧ cpAccept dk = false) ∧
                rs'.1 (w3QHmsg (BitVec.ofNat 28 ctr₀) m r) = some d₀ ∧
                cpAccept d₀ = true ∧
                ((hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs'.2.2.tapePops)))
        (IsBad sk)
        ((simulateQ (ghostTapeStep sk) (cutWithRem markedCost (exposedPowGrindLoop m r rem_it ctr) B)).run rs)
        ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
          (cutWithRem markedCost (exposedPowGrindLoop m r rem_it ctr) B)).run bs)
  | 0, ctr, B, _hbound, rs, bs, hrel, _ => by
      simp only [exposedPowGrindLoop, cutWithRem_pure, simulateQ_pure, StateT.run_pure]
      refine liftsR_pure fun p hp => ?_
      simp only [Option.some.injEq] at hp; subst hp
      exact ⟨hrel, cacheExtends_refl _, rfl, rfl, fun q h => Or.inl h,
        fun _ => ⟨rfl, fun _ h1 h2 => by omega⟩, fun _ _ h => by cases h⟩
  | rem_it + 1, ctr, B, _hbound, rs, bs, hrel, hfresh => by
      unfold exposedPowGrindLoop
      rw [cutWithRem_query_bind]
      by_cases hB : markedCost (Sig := Bytes SIG_BYTES) (.honestSignPow m r (BitVec.ofNat 28 ctr)) ≤ B
      · rw [if_pos hB]
        have hnone_ctr : rs.1 (w3QHmsg (BitVec.ofNat 28 ctr) m r) = none :=
          hfresh ctr (le_refl _) (by omega)
        have hq_lift : LiftsR
            (fun y rs₁ bs₁ =>
              CoupleRel sk g hi wp tape rs₁ bs₁ ∧
              rs₁.1 = rs.1.cacheQuery (w3QHmsg (BitVec.ofNat 28 ctr) m r) y ∧
              bs₁.1.signedR = bs.1.signedR ∧
              rs₁.2.2.signedBodies = rs.2.2.signedBodies ∧
              rs₁.2.2.honestHmsg = Function.update rs.2.2.honestHmsg (w3QHmsg (BitVec.ofNat 28 ctr) m r) true ∧
              (cpAccept y = false → rs₁.2.2.tapePops = rs.2.2.tapePops) ∧
              (cpAccept y = true → rs₁.2.2.tapePops = rs.2.2.tapePops + 1 ∧
                ((hmsgPos y, hmsgCporsIdx y, hmsgCporsH y) ∈ tape ∨ tape.length < rs₁.2.2.tapePops)))
            (IsBad sk)
            ((ghostTapeStep sk (.honestSignPow m r (BitVec.ofNat 28 ctr))).run rs)
            ((blindMonitorStep (w3MkEnv tape (hi, wp)) g (.honestSignPow m r (BitVec.ofNat 28 ctr))).run bs) := by
          refine liftsR_weaken ?_ (one_step_signedR_pres_lifts sk g hi wp hwp tape (.honestSignPow m r (BitVec.ofNat 28 ctr)) (fun _ h => by cases h) rs bs hrel)
          intro y rs₁ bs₁ ⟨hmx, hrel₁, hsr₁⟩
          obtain ⟨hc1, hsb1, _, hhm1, hf1, ht1⟩ :=
            ghostTapeStep_signPow_fresh sk m r _ rs.1 rs.2.1 rs.2.2 (rem_acc_of_coupleRel htape_acc hrel) hnone_ctr (y, rs₁) hmx
          refine ⟨hrel₁, hc1, hsr₁, hsb1, hhm1, fun hf => (hf1 hf).1, fun ht => ?_⟩
          obtain ⟨hpops1, hrow1⟩ := ht1 ht
          dsimp only at hpops1
          refine ⟨hpops1, ?_⟩
          by_cases hlt : tape.length < rs₁.2.2.tapePops
          · exact Or.inr hlt
          · left
            have hle : rs.2.2.tapePops < tape.length := by omega
            obtain ⟨pref, hplen, hpapp⟩ := hrel.tape_suffix.1 (by omega)
            rw [← hrel.rem_eq] at hpapp
            cases hrem : rs.2.1 with
            | nil =>
                rw [hrem, List.append_nil] at hpapp
                have : pref.length = tape.length := congrArg List.length hpapp
                omega
            | cons row rem' =>
                rw [hrow1 row rem' hrem, ← hpapp, hrem]
                exact List.mem_append_right pref (List.mem_cons_self ..)
        refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hq_lift ?_
        intro y rs₁ bs₁ ⟨hrel₁, hc1, hsr₁, hsb1, hhm1, hf1, ht1⟩
        have hcext1 : CacheExtends rs.1 rs₁.1 := by
          intro q' v hv
          rw [hc1]
          by_cases heq : q' = w3QHmsg (BitVec.ofNat 28 ctr) m r
          · subst heq; rw [hnone_ctr] at hv; cases hv
          · rwa [QueryCache.cacheQuery_of_ne rs.1 y heq]
        by_cases hpg : cpAccept y = true
        · simp only [hpg, ↓reduceIte, cutWithRem_pure, simulateQ_pure, StateT.run_pure]
          refine liftsR_pure fun p hp => ?_
          simp only [Option.some.injEq] at hp; subst hp
          obtain ⟨hpops1, hrow1⟩ := ht1 hpg
          refine ⟨hrel₁, hcext1, hsr₁, hsb1, ?_, (fun h => by cases h), ?_⟩
          · intro q hq
            rw [hhm1] at hq
            by_cases heq : q = w3QHmsg (BitVec.ofNat 28 ctr) m r
            · right; refine ⟨ctr, le_refl _, by omega, heq, y, ?_, Or.inr rfl⟩
              rw [heq, hc1, QueryCache.cacheQuery_self]
            · rw [Function.update_of_ne heq] at hq; exact Or.inl hq
          · intro powCtr d₀ hs
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            exact ⟨hpops1, ctr, le_refl _, by omega, rfl, fun _ h1 h2 => by omega,
              by rw [hc1, QueryCache.cacheQuery_self], hpg, hrow1⟩
        · have hpgf : cpAccept y = false := Bool.eq_false_iff.mpr hpg
          simp only [hpgf, Bool.false_eq_true, ↓reduceIte]
          have hfresh1 : ∀ k, ctr + 1 ≤ k → k < (ctr + 1) + rem_it →
              rs₁.1 (w3QHmsg (BitVec.ofNat 28 k) m r) = none := by
            intro k hk1 hk2
            rw [hc1]
            have hne : w3QHmsg (BitVec.ofNat 28 k) m r ≠ w3QHmsg (BitVec.ofNat 28 ctr) m r := fun heq => by
              have hbv := (w3QHmsg_inj.mp heq).1
              have : k = ctr := bitvec28_ofNat_inj_lt (by omega) (by omega) hbv
              omega
            rw [QueryCache.cacheQuery_of_ne rs.1 y hne]
            exact hfresh k (by omega) (by omega)
          rw [cutWithRem_bind]
          refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g)
            (liftsR_powGrind_fresh sk g hi wp hwp tape htape_acc m r rem_it (ctr + 1) _ (by omega) rs₁ bs₁ hrel₁ hfresh1) ?_
          intro res rs₂ bs₂ hrec
          cases ho : res.1 with
          | none =>
              dsimp only
              simp only [simulateQ_pure, StateT.run_pure]
              exact liftsR_pure fun p hp => by cases hp
          | some p =>
              dsimp only
              obtain ⟨hrel₂, hcext₂, hsr₂, hsb₂, hhm₂, hnone₂, hsome₂⟩ := hrec p ho
              simp only [cutWithRem_pure, simulateQ_pure, StateT.run_pure]
              refine liftsR_pure fun p' hp' => ?_
              simp only [Option.some.injEq] at hp'; subst hp'
              have hy_in2 : rs₂.1 (w3QHmsg (BitVec.ofNat 28 ctr) m r) = some y :=
                hcext₂ _ _ (by rw [hc1, QueryCache.cacheQuery_self])
              refine ⟨hrel₂, cacheExtends_trans hcext1 hcext₂, hsr₂.trans hsr₁, hsb₂.trans hsb1, ?_, ?_, ?_⟩
              · intro q hq
                rcases hhm₂ q hq with hq1 | ⟨k, hk1, hk2, hqk, d, hd, hopt⟩
                · rw [hhm1] at hq1
                  by_cases heq : q = w3QHmsg (BitVec.ofNat 28 ctr) m r
                  · right; exact ⟨ctr, le_refl _, by omega, heq, y, by rw [heq]; exact hy_in2, Or.inl hpgf⟩
                  · rw [Function.update_of_ne heq] at hq1; exact Or.inl hq1
                · right; exact ⟨k, by omega, by omega, hqk, d, hd, hopt⟩
              · intro hpnone
                obtain ⟨hpops2, hall2⟩ := hnone₂ hpnone
                refine ⟨hpops2.trans (hf1 hpgf), fun k hk1 hk2 => ?_⟩
                by_cases hkc : k = ctr
                · subst hkc; exact ⟨y, hy_in2, hpgf⟩
                · exact hall2 k (by omega) (by omega)
              · intro powCtr d₀ hpsome
                obtain ⟨hpops2, ctr₀, hge, hlt, hbv, hpre, hc₀, hpg₀, hrow₀⟩ := hsome₂ powCtr d₀ hpsome
                refine ⟨hpops2.trans (by rw [hf1 hpgf]), ctr₀, by omega, by omega, hbv, ?_, hc₀, hpg₀, hrow₀⟩
                intro k hk1 hk2
                by_cases hkc : k = ctr
                · subst hkc; exact ⟨y, hy_in2, hpgf⟩
                · exact hpre k (by omega) hk2
      · rw [if_neg hB, simulateQ_pure, StateT.run_pure]
        exact liftsR_pure fun p hp => by cases hp

set_option linter.constructorNameAsVariable false in
/-- Full `exposedSign m` step under `cutWithRem`: handles BOTH fresh `m` and repeated `m`! -/
private theorem liftsR_exposedSign (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape) (htape_acc : ∀ row ∈ tape, w3IdxAccept row.2.1 = true)
    (m : Message) (B : Nat) (log : SigningLog W3_SIZES) (rs : RealState) (bs : BlindState)
    (hinv : Phase2Inv sk g hi wp tape log rs bs) :
    LiftsR
      (fun (res : Option (Option (Bytes SIG_BYTES)) × Nat) rs' bs' =>
        ∀ sigOpt, res.1 = some sigOpt →
          Phase2Inv sk g hi wp tape (log ++ [⟨m, sigOpt⟩]) rs' bs')
      (IsBad sk)
      ((simulateQ (ghostTapeStep sk) (cutWithRem markedCost (exposedSign m) B)).run rs)
      ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
        (cutWithRem markedCost (exposedSign m) B)).run bs) := by
  unfold exposedSign
  rw [cutWithRem_query_bind]
  by_cases hBR : markedCost (Sig := Bytes SIG_BYTES) (.honestSignR m) ≤ B
  · rw [if_pos hBR]
    have hr_lift : LiftsR
        (fun rRaw rs₁ bs₁ =>
          CoupleRel sk g hi wp tape rs₁ bs₁ ∧
          CacheExtends rs.1 rs₁.1 ∧
          (∀ q, q ≠ qR sk m → rs₁.1 q = rs.1 q) ∧
          rs₁.2 = rs.2 ∧
          (∀ y, bs.1.signedR m = some y → rRaw = y ∧ bs₁.1.signedR = bs.1.signedR) ∧
          (bs.1.signedR m = none →
            bs₁.1.signedR = Function.update bs.1.signedR m (some rRaw) ∧
            ∀ ctr, rs₁.1 (w3QHmsg ctr m (truncR132 rRaw)) = none))
        (IsBad sk)
        ((ghostTapeStep sk (.honestSignR m)).run rs)
        ((blindMonitorStep (w3MkEnv tape (hi, wp)) g (.honestSignR m)).run bs) := by
      refine liftsR_of_lifts_support2 (one_step_lifts sk g hi wp hwp tape (.honestSignR m) rs bs hinv.rel) ?_
      intro rRaw rs₁ bs₁ hmx hmy hrel₁
      obtain ⟨hcext, hqeq, htail⟩ := ghostTapeStep_signR_support sk m rs.1 rs.2.1 rs.2.2 (rRaw, rs₁) hmx
      obtain ⟨hsome_sr, hnone_sr⟩ := w3_blind_signR_support (w3MkEnv tape (hi, wp)) g m bs (rRaw, bs₁) hmy
      refine ⟨hrel₁, hcext, hqeq, htail, hsome_sr, fun hnone => ?_⟩
      obtain ⟨hsr_upd, hnot_tgt⟩ := hnone_sr hnone
      refine ⟨hsr_upd, fun ctr => ?_⟩
      have hadv_f : bs₁.1.advanceHit = false :=
        Bool.eq_false_iff.mpr fun ht => hrel₁.notBad (Or.inr (Or.inl ht))
      have hnt : truncR132 rRaw ∉ targetsFor bs.1.rLedger m := hnot_tgt hadv_f
      have hhm_f : rs.2.2.honestHmsg (w3QHmsg ctr m (truncR132 rRaw)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        obtain ⟨y, hy, _⟩ := hinv.hm_signed ctr m (truncR132 rRaw) ht
        rw [hnone] at hy; cases hy
      have hnotR : ∀ m', w3QHmsg ctr m (truncR132 rRaw) ≠ qR sk m' := fun m' heq => by
        have hd := congrArg w3DomainOf heq; rw [w3DomainOf_w3QHmsg, w3DomainOf_qR] at hd; cases hd
      rw [hqeq _ (hnotR m)]
      have hnotPl : plantedCache sk g hi wp (w3QHmsg ctr m (truncR132 rRaw)) = none := by
        cases hpl : plantedCache sk g hi wp (w3QHmsg ctr m (truncR132 rRaw)) with
        | none => rfl
        | some z =>
            rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid, k, _, hq⟩
            · have hd := congrArg w3DomainOf hq; rw [w3DomainOf_w3QHmsg, w3DomainOf_w3QSecret] at hd; cases hd
            · have hd := congrArg w3DomainOf hq; rw [w3DomainOf_w3QHmsg, w3DomainOf_w3QSite] at hd; cases hd
            · have hd := congrArg w3DomainOf hq; rw [w3DomainOf_w3QHmsg, w3DomainOf_w3QDigestC] at hd; cases hd
      rw [hinv.rel.cache_overlay _ hnotR hnotPl]
      by_contra hne
      exact hnt (hinv.rel.rLedger_sound m ctr (truncR132 rRaw) hnone hhm_f hne)
    refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hr_lift ?_
    intro rRaw rs₁ bs₁ ⟨hrel₁, hcext₁, hqeq₁, htail₁, hsome_sr, hnone_sr⟩
    -- Branch on whether `m` was previously signed (replay) or fresh!
    cases hsr_prev : bs.1.signedR m with
    | some yPrev =>
        obtain ⟨rfl, hsr₁⟩ := hsome_sr yPrev hsr_prev
        have hrep_m := hinv.replay m rRaw hsr_prev
        have hrep_m1 :
            (∀ k, 0 ≤ k → k < 0 + T_CPORS → ∃ d, rs₁.1 (w3QHmsg (BitVec.ofNat 28 k) m (truncR132 rRaw)) = some d ∧ cpAccept d = false) ∨
            (∃ ctr₀, 0 ≤ ctr₀ ∧ ctr₀ < 0 + T_CPORS ∧ ∃ d₀,
              (∀ k, 0 ≤ k → k < ctr₀ → ∃ dk, rs₁.1 (w3QHmsg (BitVec.ofNat 28 k) m (truncR132 rRaw)) = some dk ∧ cpAccept dk = false) ∧
              rs₁.1 (w3QHmsg (BitVec.ofNat 28 ctr₀) m (truncR132 rRaw)) = some d₀ ∧ cpAccept d₀ = true ∧
              ((hmsgPos d₀, hmsgCporsIdx d₀, hmsgCporsH d₀) ∈ tape ∨ tape.length < rs₁.2.2.tapePops)) := by
          rcases hrep_m with hfail | ⟨ctr₀, hlt, d₀, hpre, hc₀, hpg₀, hrow₀⟩
          · left; intro k _ hk; obtain ⟨d, hd, hpg⟩ := hfail k (by omega); exact ⟨d, hcext₁ _ _ hd, hpg⟩
          · right; refine ⟨ctr₀, Nat.zero_le _, by omega, d₀, fun k _ hk => ?_, hcext₁ _ _ hc₀, hpg₀, by rw [htail₁]; exact hrow₀⟩
            obtain ⟨dk, hdk, hpgk⟩ := hpre k hk; exact ⟨dk, hcext₁ _ _ hdk, hpgk⟩
        rw [cutWithRem_bind]
        refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g)
          (liftsR_powGrind_cached sk g hi wp hwp tape m (truncR132 rRaw) T_CPORS 0 _ rs₁ bs₁ hrel₁ hrep_m1) ?_
        intro res2 rs₂ bs₂ hrec2
        cases ho2 : res2.1 with
        | none =>
            dsimp only
            simp only [simulateQ_pure, StateT.run_pure]
            exact liftsR_pure fun _ h => by cases h
        | some p2 =>
            dsimp only
            obtain ⟨hrel₂, hrs₂, hsr₂, hrow₂⟩ := hrec2 p2 ho2
            subst rs₂
            have hinv₂ : Phase2Inv sk g hi wp tape log rs₁ bs₂ :=
              phase2Inv_of_passive_step hinv hrel₂ hcext₁ (hsr₂.trans hsr₁)
                (by rw [htail₁]) (by rw [htail₁]) (by rw [htail₁])
            cases hp2 : p2.1 with
            | none =>
                dsimp only
                simp only [cutWithRem_pure, simulateQ_pure, StateT.run_pure]
                refine liftsR_pure fun sigOpt hs => ?_
                simp only [Option.some.injEq] at hs; subst hs
                exact ⟨hinv₂.rel, hinv₂.pops_le.trans (by simp), hinv₂.sb_in_tape, hinv₂.hm_cached,
                  hinv₂.hm_signed, hinv₂.replay,
                  fun ctr m' r' d us bs' hhm hc hpg hpl =>
                    let ⟨e, he, h1, h2⟩ := hinv₂.hm_log ctr m' r' d us bs' hhm hc hpg hpl
                    ⟨e, List.mem_append_left _ he, h1, h2⟩⟩
            | some pc =>
                dsimp only
                rcases pc with ⟨powCtr, hmsgDig⟩
                have hrow_ok := hrow₂ powCtr hmsgDig hp2
                rw [cutWithRem_query, if_pos (by simp [markedCost])]
                have hsb_lift : LiftsR
                    (fun sigOpt rs₃ bs₃ =>
                      CoupleRel sk g hi wp tape rs₃ bs₃ ∧
                      rs₃.1 = rs₁.1 ∧
                      rs₃.2.2.tapePops = rs₁.2.2.tapePops ∧
                      rs₃.2.2.honestHmsg = rs₁.2.2.honestHmsg ∧
                      bs₃.1.signedR = bs₂.1.signedR ∧
                      (∀ row ∈ rs₃.2.2.signedBodies, row ∈ rs₁.2.2.signedBodies ∨ row = (hmsgPos hmsgDig, hmsgCporsIdx hmsgDig, hmsgCporsH hmsgDig)))
                    (IsBad sk)
                    ((ghostTapeStep sk (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr)).run rs₁)
                    ((blindMonitorStep (w3MkEnv tape (hi, wp)) g
                      (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr)).run bs₂) := by
                  refine liftsR_weaken ?_ (one_step_signedR_pres_lifts sk g hi wp hwp tape (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr) (fun _ h => by cases h) rs₁ bs₂ hrel₂)
                  intro sigOpt rs₃ bs₃ ⟨hmx, hrel₃, hsr₃⟩
                  rw [ghostTapeStep_signBody_planted hwp hrel₂.extendsPlanted rs₁.2.1 rs₁.2.2,
                    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmx
                  rcases hmx with ⟨_, rfl⟩
                  refine ⟨hrel₃, rfl, by split_ifs <;> rfl, by split_ifs <;> rfl, hsr₃, ?_⟩
                  intro row hrow
                  split_ifs at hrow
                  · simp only [List.mem_cons] at hrow; rcases hrow with rfl | hm; exact Or.inr rfl; exact Or.inl hm
                  · exact Or.inl hrow
                refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hsb_lift ?_
                intro sigOpt rs₃ bs₃ ⟨hrel₃, hc₃, hpops₃, hhm₃, hsr₃, hsb₃⟩
                simp only [simulateQ_pure, StateT.run_pure]
                refine liftsR_pure fun sigOpt' hs => ?_
                simp only [Option.some.injEq] at hs; subst hs
                refine ⟨hrel₃, by rw [hpops₃]; exact hinv₂.pops_le.trans (by simp), ?_,
                  by intro q hq; rw [hhm₃] at hq; rw [hc₃]; exact hinv₂.hm_cached q hq,
                  by intro ctr m' r' hq; rw [hhm₃] at hq; rw [hsr₃]; exact hinv₂.hm_signed ctr m' r' hq,
                  by intro m' r' hq; rw [hsr₃] at hq; rw [hc₃, hpops₃]; exact hinv₂.replay m' r' hq,
                  fun ctr m' r' d us bs' hhm hc hpg hpl => ?_⟩
                · intro row hrow
                  rcases hsb₃ row hrow with h1 | rfl
                  · rw [hpops₃]; exact hinv₂.sb_in_tape row h1
                  · rw [hpops₃]; exact hrow_ok
                · rw [hhm₃] at hhm; rw [hc₃] at hc
                  obtain ⟨e, he, h1, h2⟩ := hinv₂.hm_log ctr m' r' d us bs' hhm hc hpg hpl
                  exact ⟨e, List.mem_append_left _ he, h1, h2⟩
    | none =>
        obtain ⟨hsr₁, hfresh₁⟩ := hnone_sr hsr_prev
        rw [cutWithRem_bind]
        refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g)
          (liftsR_powGrind_fresh sk g hi wp hwp tape htape_acc m (truncR132 rRaw) T_CPORS 0 _ (by omega) rs₁ bs₁ hrel₁
            (fun k _ _ => hfresh₁ (BitVec.ofNat 28 k))) ?_
        intro res2 rs₂ bs₂ hrec2
        cases ho2 : res2.1 with
        | none =>
            dsimp only
            simp only [simulateQ_pure, StateT.run_pure]
            exact liftsR_pure fun _ h => by cases h
        | some p2 =>
            dsimp only
            obtain ⟨hrel₂, hcext₂, hsr₂, hsb₂, hhm₂, hnone₂, hsome₂⟩ := hrec2 p2 ho2
            have hcext_all : CacheExtends rs.1 rs₂.1 := cacheExtends_trans hcext₁ hcext₂
            have hsr_all : bs₂.1.signedR = Function.update bs.1.signedR m (some rRaw) := hsr₂.trans hsr₁
            have hhm_cached₂ : ∀ q, rs₂.2.2.honestHmsg q = true → (rs₂.1 q).isSome := by
              intro q hq
              rcases hhm₂ q hq with hq1 | ⟨k, _, _, rfl, d, hd, _⟩
              · rw [htail₁] at hq1
                have h0 := hinv.hm_cached q hq1
                cases hc0 : rs.1 q with
                | none => rw [hc0] at h0; simp at h0
                | some y => rw [hcext_all q y hc0]; simp
              · rw [hd]; simp
            have hhm_signed₂ : ∀ ctr m' r', rs₂.2.2.honestHmsg (w3QHmsg ctr m' r') = true →
                ∃ rR, bs₂.1.signedR m' = some rR ∧ r' = truncR132 rR := by
              intro ctr m' r' hq
              rw [hsr_all]
              rcases hhm₂ _ hq with hq1 | ⟨k, _, _, heq, _, _, _⟩
              · rw [htail₁] at hq1
                obtain ⟨rR, hrR, rfl⟩ := hinv.hm_signed ctr m' r' hq1
                have hne : m' ≠ m := fun hm => by subst hm; rw [hsr_prev] at hrR; cases hrR
                exact ⟨rR, by rw [Function.update_of_ne hne]; exact hrR, rfl⟩
              · obtain ⟨_, rfl, rfl⟩ := w3QHmsg_inj.mp heq
                exact ⟨rRaw, by simp, rfl⟩
            cases hp2 : p2.1 with
            | none =>
                dsimp only
                obtain ⟨hpops₂, hall_fail⟩ := hnone₂ hp2
                simp only [cutWithRem_pure, simulateQ_pure, StateT.run_pure]
                refine liftsR_pure fun sigOpt hs => ?_
                simp only [Option.some.injEq] at hs; subst hs
                refine ⟨hrel₂, by rw [hpops₂, htail₁]; exact hinv.pops_le.trans (by simp),
                  by rw [hsb₂, hpops₂, htail₁]; exact hinv.sb_in_tape,
                  hhm_cached₂, hhm_signed₂, ?_, ?_⟩
                · intro m' r' hsr'
                  rw [hsr_all] at hsr'
                  by_cases hm' : m' = m
                  · subst hm'; simp only [Function.update_self, Option.some.injEq] at hsr'; subst hsr'
                    left; intro k hk; exact hall_fail k (Nat.zero_le _) (by omega)
                  · rw [Function.update_of_ne hm'] at hsr'
                    rcases hinv.replay m' r' hsr' with hf | ⟨c0, hlt, d0, hpre, hc0, hpg0, hrow0⟩
                    · left; intro k hk; obtain ⟨d, hd, hp⟩ := hf k hk; exact ⟨d, hcext_all _ _ hd, hp⟩
                    · right; refine ⟨c0, hlt, d0, fun k hk => ?_, hcext_all _ _ hc0, hpg0, by rw [hpops₂, htail₁]; exact hrow0⟩
                      obtain ⟨dk, hdk, hpk⟩ := hpre k hk; exact ⟨dk, hcext_all _ _ hdk, hpk⟩
                · intro ctr m' r' d us bs' hhm hc hpg hpl
                  rcases hhm₂ _ hhm with hq1 | ⟨k, _, _, heq, d', hd', hopt⟩
                  · rw [htail₁] at hq1
                    have h0 := hinv.hm_cached _ hq1
                    cases hc0 : rs.1 (w3QHmsg ctr m' r') with
                    | none => rw [hc0] at h0; simp at h0
                    | some d0 =>
                        have h1 := hcext_all _ _ hc0; rw [hc, Option.some.injEq] at h1; subst h1
                        obtain ⟨e, he, h1, h2⟩ := hinv.hm_log ctr m' r' d us bs' hq1 hc0 hpg hpl
                        exact ⟨e, List.mem_append_left _ he, h1, h2⟩
                  · rw [hc, Option.some.injEq] at hd'; subst hd'
                    rcases hopt with hpgf | hsome
                    · rw [hpg] at hpgf; cases hpgf
                    · rw [hp2] at hsome; cases hsome
            | some pc =>
                dsimp only
                rcases pc with ⟨powCtr, hmsgDig⟩
                obtain ⟨hpops₂, ctr₀, _, hlt₀, hbv₀, hpre₀, hc₀, hpg₀, hrow₀⟩ := hsome₂ powCtr hmsgDig hp2
                rw [cutWithRem_query, if_pos (by simp [markedCost])]
                have hsb_lift : LiftsR
                    (fun sigOpt rs₃ bs₃ =>
                      CoupleRel sk g hi wp tape rs₃ bs₃ ∧
                      sigOpt = (w3SignBodyPlan wp (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr).map (·.2 g) ∧
                      rs₃.1 = rs₂.1 ∧
                      rs₃.2.2.tapePops = rs₂.2.2.tapePops ∧
                      rs₃.2.2.honestHmsg = rs₂.2.2.honestHmsg ∧
                      bs₃.1.signedR = bs₂.1.signedR ∧
                      (∀ row ∈ rs₃.2.2.signedBodies, row ∈ rs₂.2.2.signedBodies ∨ row = (hmsgPos hmsgDig, hmsgCporsIdx hmsgDig, hmsgCporsH hmsgDig)))
                    (IsBad sk)
                    ((ghostTapeStep sk (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr)).run rs₂)
                    ((blindMonitorStep (w3MkEnv tape (hi, wp)) g
                      (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr)).run bs₂) := by
                  refine liftsR_weaken ?_ (one_step_signedR_pres_lifts sk g hi wp hwp tape (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) (truncR132 rRaw) powCtr) (fun _ h => by cases h) rs₂ bs₂ hrel₂)
                  intro sigOpt rs₃ bs₃ ⟨hmx, hrel₃, hsr₃⟩
                  rw [ghostTapeStep_signBody_planted hwp hrel₂.extendsPlanted rs₂.2.1 rs₂.2.2,
                    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmx
                  rcases hmx with ⟨rfl, rfl⟩
                  refine ⟨hrel₃, rfl, rfl, by split_ifs <;> rfl, by split_ifs <;> rfl, hsr₃, ?_⟩
                  intro row hrow
                  split_ifs at hrow
                  · simp only [List.mem_cons] at hrow; rcases hrow with rfl | hm; exact Or.inr rfl; exact Or.inl hm
                  · exact Or.inl hrow
                refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hsb_lift ?_
                intro sigOpt rs₃ bs₃ ⟨hrel₃, hsig_eq, hc₃, hpops₃, hhm₃, hsr₃, hsb₃⟩
                simp only [simulateQ_pure, StateT.run_pure]
                refine liftsR_pure fun sigOpt' hs => ?_
                simp only [Option.some.injEq] at hs; subst hs
                refine ⟨hrel₃, ?_, ?_,
                  by intro q hq; rw [hhm₃] at hq; rw [hc₃]; exact hhm_cached₂ q hq,
                  by intro ctr m' r' hq; rw [hhm₃] at hq; rw [hsr₃]; exact hhm_signed₂ ctr m' r' hq,
                  ?_, ?_⟩
                · rw [hpops₃, hpops₂, htail₁]; simp only [List.length_append, List.length_singleton]; have := hinv.pops_le; omega
                · intro row hrow
                  rcases hsb₃ row hrow with h2 | rfl
                  · rw [hsb₂, htail₁] at h2
                    rcases hinv.sb_in_tape row h2 with hmem | hlt
                    · exact Or.inl hmem
                    · right; rw [hpops₃, hpops₂, htail₁]; omega
                  · rw [hpops₃]; exact hrow₀
                · intro m' r' hsr'
                  rw [hsr₃, hsr_all] at hsr'
                  by_cases hm' : m' = m
                  · subst hm'; simp only [Function.update_self, Option.some.injEq] at hsr'; subst hsr'
                    right
                    refine ⟨ctr₀, by omega, hmsgDig, fun k hk => ?_, by rw [hc₃]; exact hc₀, hpg₀, by rw [hpops₃]; exact hrow₀⟩
                    rw [hc₃]; exact hpre₀ k (Nat.zero_le _) hk
                  · rw [Function.update_of_ne hm'] at hsr'
                    rcases hinv.replay m' r' hsr' with hf | ⟨c0, hlt, d0, hpre, hc0, hpg0, hrow0⟩
                    · left; intro k hk; obtain ⟨d, hd, hp⟩ := hf k hk; exact ⟨d, by rw [hc₃]; exact hcext_all _ _ hd, hp⟩
                    · right; refine ⟨c0, hlt, d0, fun k hk => ?_, by rw [hc₃]; exact hcext_all _ _ hc0, hpg0, ?_⟩
                      · obtain ⟨dk, hdk, hpk⟩ := hpre k hk; exact ⟨dk, by rw [hc₃]; exact hcext_all _ _ hdk, hpk⟩
                      · rcases hrow0 with hm | hlt'; exact Or.inl hm; right; rw [hpops₃, hpops₂, htail₁]; omega
                · intro ctr m' r' d us bs' hhm hc hpg hpl
                  rw [hhm₃] at hhm; rw [hc₃] at hc
                  rcases hhm₂ _ hhm with hq1 | ⟨k, _, _, heq, d', hd', hopt⟩
                  · rw [htail₁] at hq1
                    have h0 := hinv.hm_cached _ hq1
                    cases hc0 : rs.1 (w3QHmsg ctr m' r') with
                    | none => rw [hc0] at h0; simp at h0
                    | some d0 =>
                        have h1 := hcext_all _ _ hc0; rw [hc, Option.some.injEq] at h1; subst h1
                        obtain ⟨e, he, h1, h2⟩ := hinv.hm_log ctr m' r' d us bs' hq1 hc0 hpg hpl
                        exact ⟨e, List.mem_append_left _ he, h1, h2⟩
                  · rw [hc, Option.some.injEq] at hd'; subst hd'
                    rcases hopt with hpgf | hsome
                    · rw [hpg] at hpgf; cases hpgf
                    · rw [hp2, Option.some.injEq, Prod.mk.injEq] at hsome
                      obtain ⟨rfl, rfl, rfl⟩ := w3QHmsg_inj.mp heq
                      rcases hsome with ⟨hctr_eq, rfl⟩
                      have hsig_eq' : sigOpt = some (bs' g) := by
                        rw [hsig_eq, hctr_eq, hpl]; rfl
                      refine ⟨⟨m', sigOpt⟩, List.mem_append_right _ (List.mem_cons_self ..), rfl, hsig_eq'⟩
  · rw [if_neg hBR, simulateQ_pure, StateT.run_pure]
    exact liftsR_pure fun _ h => by cases h

/-- Full Phase-2 induction across any adversary computation `comp : OracleComp (World + SigningSpec W3_SIZES) α`. -/
private theorem liftsR_interact {α : Type} (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape) (htape_acc : ∀ row ∈ tape, w3IdxAccept row.2.1 = true)
    (comp : OracleComp (World + SigningSpec W3_SIZES) α) :
    ∀ (B : Nat) (log : SigningLog W3_SIZES) (rs : RealState) (bs : BlindState),
      Phase2Inv sk g hi wp tape log rs bs →
      LiftsR
        (fun (res : Option (α × SigningLog W3_SIZES) × Nat) rs' bs' =>
          ∀ a log', res.1 = some (a, log') →
            Phase2Inv sk g hi wp tape (log ++ log') rs' bs')
        (IsBad sk)
        ((simulateQ (ghostTapeStep sk)
          (cutWithRem markedCost ((simulateQ (exposedWorldLift + exposedSigningOracle) comp).run) B)).run rs)
        ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
          (cutWithRem markedCost ((simulateQ (exposedWorldLift + exposedSigningOracle) comp).run) B)).run bs) := by
  induction comp using OracleComp.inductionOn with
  | pure a =>
      intro B log rs bs hinv
      simp only [simulateQ_pure, WriterT.run_pure, cutWithRem_pure, simulateQ_pure, StateT.run_pure]
      refine liftsR_pure fun a' log' h => ?_
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simpa using hinv
  | query_bind q k ih =>
      intro B log rs bs hinv
      have hrun :
          (simulateQ (exposedWorldLift + exposedSigningOracle)
            ((liftM (OracleSpec.query q) : OracleComp (World + SigningSpec W3_SIZES) _) >>= k)).run =
          ((exposedWorldLift + exposedSigningOracle) q).run >>= fun p =>
            Prod.map id (p.2 ++ ·) <$> (simulateQ (exposedWorldLift + exposedSigningOracle) (k p.1)).run := by
        rw [simulateQ_query_bind, WriterT.run_bind]; rfl
      rw [hrun, cutWithRem_bind]
      -- Step 1: single query `q`
      have hstep :
          LiftsR
            (fun (res : Option ((World + SigningSpec W3_SIZES).Range q × SigningLog W3_SIZES) × Nat) rs₁ bs₁ =>
              ∀ ans dlog, res.1 = some (ans, dlog) →
                Phase2Inv sk g hi wp tape (log ++ dlog) rs₁ bs₁)
            (IsBad sk)
            ((simulateQ (ghostTapeStep sk) (cutWithRem markedCost (((exposedWorldLift + exposedSigningOracle) q).run) B)).run rs)
            ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
              (cutWithRem markedCost (((exposedWorldLift + exposedSigningOracle) q).run) B)).run bs) := by
        cases q with
        | inl w =>
            cases w with
            | inl n =>
                have hq_eq : ((exposedWorldLift + exposedSigningOracle) (.inl (.inl n))).run =
                    (fun a => (a, [])) <$> (liftM (OracleSpec.query (spec := W3Marked) (.coin n)) : OracleComp W3Marked _) := by
                  simp [exposedWorldLift, WriterT.run_liftM]
                rw [hq_eq, cutWithRem_map, cutWithRem_query, if_pos (by simp [markedCost])]
                simp only [map_bind, map_pure, Option.map_some]
                have hc_lift : LiftsR
                    (fun _ rs₁ bs₁ => Phase2Inv sk g hi wp tape (log ++ []) rs₁ bs₁)
                    (IsBad sk)
                    ((ghostTapeStep sk (.coin n)).run rs)
                    ((blindMonitorStep (w3MkEnv tape (hi, wp)) g (.coin n)).run bs) := by
                  refine liftsR_weaken ?_ (one_step_signedR_pres_lifts sk g hi wp hwp tape (.coin n) (fun _ h => by cases h) rs bs hinv.rel)
                  intro a rs₁ bs₁ ⟨hmx, hrel₁, hsr₁⟩
                  have hrs₁ := ghostTapeStep_coin_support sk n rs (a, rs₁) hmx
                  subst hrs₁
                  simpa using phase2Inv_of_passive_step hinv hrel₁ (cacheExtends_refl _) hsr₁ rfl rfl rfl
                refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hc_lift ?_
                intro a rs₁ bs₁ hinv₁
                simp only [simulateQ_pure, StateT.run_pure]
                refine liftsR_pure fun ans dlog h => ?_
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hinv₁
            | inr raw =>
                have hq_eq : ((exposedWorldLift + exposedSigningOracle) (.inl (.inr raw))).run =
                    (fun a => (a, [])) <$> (liftM (OracleSpec.query (spec := W3Marked) (.pub raw)) : OracleComp W3Marked _) := by
                  simp [exposedWorldLift, WriterT.run_liftM]
                rw [hq_eq, cutWithRem_map, cutWithRem_query]
                by_cases hBp : markedCost (Sig := Bytes SIG_BYTES) (.pub raw) ≤ B
                · rw [if_pos hBp]
                  simp only [map_bind, map_pure, Option.map_some]
                  have hp_lift : LiftsR
                      (fun _ rs₁ bs₁ => Phase2Inv sk g hi wp tape (log ++ []) rs₁ bs₁)
                      (IsBad sk)
                      ((ghostTapeStep sk (.pub raw)).run rs)
                      ((blindMonitorStep (w3MkEnv tape (hi, wp)) g (.pub raw)).run bs) := by
                    refine liftsR_weaken ?_ (one_step_signedR_pres_lifts sk g hi wp hwp tape (.pub raw) (fun _ h => by cases h) rs bs hinv.rel)
                    intro a rs₁ bs₁ ⟨hmx, hrel₁, hsr₁⟩
                    obtain ⟨hcext, _, _, hgh⟩ := ghostTapeStep_pub_support sk raw rs.1 rs.2.1 rs.2.2 (a, rs₁) hmx
                    simpa using phase2Inv_of_passive_step hinv hrel₁ hcext hsr₁
                      (by rw [hgh]) (by rw [hgh]) (by rw [hgh])
                  refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hp_lift ?_
                  intro a rs₁ bs₁ hinv₁
                  simp only [simulateQ_pure, StateT.run_pure]
                  refine liftsR_pure fun ans dlog h => ?_
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hinv₁
                · rw [if_neg hBp, map_pure, Option.map_none, simulateQ_pure, StateT.run_pure]
                  exact liftsR_pure fun _ _ h => by cases h
        | inr m =>
            let fn : Option (Bytes SIG_BYTES) →
                (World + SigningSpec W3_SIZES).Range (.inr m) × SigningLog W3_SIZES :=
              fun sigOpt => (sigOpt, [⟨m, sigOpt⟩])
            have hq_eq : ((exposedWorldLift + exposedSigningOracle) (.inr m)).run =
                fn <$> exposedSign m := by
              change (QueryImpl.withLogging exposedSignImpl m).run = _
              rw [QueryImpl.withLogging_apply]
              have hl : (liftM (exposedSignImpl m) :
                  WriterT (SigningLog W3_SIZES) (OracleComp W3Marked) _).run =
                  (fun a : (SigningSpec W3_SIZES).Range m =>
                    (a, ([] : (SigningSpec W3_SIZES).QueryLog))) <$> exposedSignImpl m := rfl
              rw [WriterT.run_bind, hl, map_eq_bind_pure_comp, bind_assoc]
              simp only [Function.comp_def, pure_bind, WriterT.run_bind, WriterT.run_tell,
                WriterT.run_pure, map_eq_bind_pure_comp, List.nil_append]
              rfl
            rw [hq_eq, cutWithRem_map]
            refine liftsR_sim_map (fun r : Option (Option (Bytes SIG_BYTES)) × Nat => (r.1.map fn, r.2)) ?_
              (liftsR_exposedSign sk g hi wp hwp tape htape_acc m B log rs bs hinv)
            intro r rs₁ bs₁ hr ans dlog hsome
            cases hr1 : r.1 with
            | none => rw [hr1] at hsome; cases hsome
            | some sigOpt =>
                rw [hr1] at hsome
                simp only [Option.map_some, Option.some.injEq] at hsome
                have hdlog : dlog = [⟨m, sigOpt⟩] := (congrArg Prod.snd hsome).symm
                rw [hdlog]
                exact hr sigOpt hr1
      -- Step 2: continuation `k`
      refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hstep ?_
      intro res₁ rs₁ bs₁ hres₁
      cases ho1 : res₁.1 with
      | none =>
          dsimp only
          simp only [simulateQ_pure, StateT.run_pure]
          exact liftsR_pure fun _ _ h => by cases h
      | some p1 =>
          dsimp only
          rcases p1 with ⟨ans, dlog⟩
          have hinv₁ := hres₁ ans dlog ho1
          rw [cutWithRem_map]
          refine liftsR_sim_map (fun r : Option (α × SigningLog W3_SIZES) × Nat => (r.1.map (Prod.map id (dlog ++ ·)), r.2)) ?_
            (ih ans res₁.2 (log ++ dlog) rs₁ bs₁ hinv₁)
          intro r rs₂ bs₂ hr a log' hsome
          cases hr1 : r.1 with
          | none => rw [hr1] at hsome; cases hsome
          | some p2 =>
              rcases p2 with ⟨a2, log2⟩
              rw [hr1] at hsome
              simp only [Option.map_some, Option.some.injEq, Prod.map, Prod.mk.injEq, id_eq] at hsome
              rcases hsome with ⟨rfl, rfl⟩
              rw [← List.append_assoc]
              exact hr a2 log2 hr1

/-- Phase 3: `markPub p` under `cutWithRem` preserves `CoupleRel`, extends `c`, preserves
`signedBodies`/`honestHmsg`/`tapePops`, and records `AllQueriesSat (cacheHash c') (PubCached c' gh') p`
and `a = evalWithAnswerFn (cacheHash c') p`! -/
private theorem liftsR_markPub {α : Type} (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (p : OracleComp HashSpec α) :
    ∀ (B : Nat) (rs : RealState) (bs : BlindState),
      CoupleRel sk g hi wp tape rs bs →
      LiftsR
        (fun (res : Option α × Nat) rs' bs' =>
          ∀ a, res.1 = some a →
            CoupleRel sk g hi wp tape rs' bs' ∧
            CacheExtends rs.1 rs'.1 ∧
            rs'.2.2.signedBodies = rs.2.2.signedBodies ∧
            rs'.2.2.honestHmsg = rs.2.2.honestHmsg ∧
            rs'.2.2.tapePops = rs.2.2.tapePops ∧
            (∀ q, rs.2.2.pubQueried q = true → rs'.2.2.pubQueried q = true) ∧
            a = evalWithAnswerFn (cacheHash rs'.1) p ∧
            AllQueriesSat (cacheHash rs'.1) (PubCached rs'.1 rs'.2.2) p)
        (IsBad sk)
        ((simulateQ (ghostTapeStep sk) (cutWithRem markedCost (markPub p) B)).run rs)
        ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g) (cutWithRem markedCost (markPub p) B)).run bs) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro B rs bs hrel
      simp only [markPub, OracleComp.construct_pure, cutWithRem_pure, simulateQ_pure, StateT.run_pure]
      refine liftsR_pure fun a' h => ?_
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hrel, cacheExtends_refl _, rfl, rfl, rfl, fun _ h => h, rfl, trivial⟩
  | query_bind q k ih =>
      intro B rs bs hrel
      simp only [markPub, OracleComp.construct_query_bind]
      rw [cutWithRem_query_bind]
      by_cases hB : markedCost (Sig := Bytes SIG_BYTES) (.pub q) ≤ B
      · rw [if_pos hB]
        have hq_lift : LiftsR
            (fun y rs₁ bs₁ =>
              CoupleRel sk g hi wp tape rs₁ bs₁ ∧
              CacheExtends rs.1 rs₁.1 ∧
              rs₁.1 q = some y ∧
              rs₁.2.2 = { rs.2.2 with pubQueried := Function.update rs.2.2.pubQueried q true })
            (IsBad sk)
            ((ghostTapeStep sk (.pub q)).run rs)
            ((blindMonitorStep (w3MkEnv tape (hi, wp)) g (.pub q)).run bs) := by
          refine liftsR_of_lifts_support2 (one_step_lifts sk g hi wp hwp tape (.pub q) rs bs hrel) ?_
          intro y rs₁ bs₁ hmx _ hrel₁
          obtain ⟨hcext, hcq, _, hgh⟩ := ghostTapeStep_pub_support sk q rs.1 rs.2.1 rs.2.2 (y, rs₁) hmx
          exact ⟨hrel₁, hcext, hcq, hgh⟩
        refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hq_lift ?_
        intro y rs₁ bs₁ ⟨hrel₁, hcext₁, hcq₁, hgh₁⟩
        refine liftsR_weaken ?_ (ih y (B - markedCost (.pub q)) rs₁ bs₁ hrel₁)
        intro res rs₂ bs₂ hrec a hsome
        obtain ⟨hrel₂, hcext₂, hsb₂, hhm₂, hpops₂, hpq₂, heval₂, hsat₂⟩ := hrec a hsome
        have hcq₂ : rs₂.1 q = some y := hcext₂ q y hcq₁
        have hHq : cacheHash rs₂.1 q = y := by unfold cacheHash; rw [hcq₂]; rfl
        have hpq_q : rs₂.2.2.pubQueried q = true :=
          hpq₂ q (by rw [hgh₁]; simp)
        refine ⟨hrel₂, cacheExtends_trans hcext₁ hcext₂,
          by rw [hsb₂, hgh₁], by rw [hhm₂, hgh₁], by rw [hpops₂, hgh₁],
          fun q' hq' => hpq₂ q' (by rw [hgh₁]; dsimp only; by_cases he : q' = q <;> simp [he, hq']),
          ?_, ?_⟩
        · change a = evalWithAnswerFn (cacheHash rs₂.1) (k (cacheHash rs₂.1 q))
          rw [hHq]; exact heval₂
        · change PubCached rs₂.1 rs₂.2.2 q ∧ AllQueriesSat (cacheHash rs₂.1) (PubCached rs₂.1 rs₂.2.2) (k (cacheHash rs₂.1 q))
          rw [hHq]
          exact ⟨⟨by rw [hcq₂]; simp, hpq_q⟩, hsat₂⟩
      · rw [if_neg hB, simulateQ_pure, StateT.run_pure]
        exact liftsR_pure fun _ h => by cases h

/-- **Core Pointwise Coupling:** for any fixed `(sk, tape, rest, g)` with `tape.length = N_LIFE` and
`∀ w, ValidWotsPrefix (rest.2 w)`, the probability that `cut markedCost (exposedGame adversary) Q`
returns `some true` under `ghostTapeStep sk` is bounded by `Pr[IsBad sk | blindMonitorStep]`! -/
theorem exposedGame_lifts_bad (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape) (htape : tape.length = N_LIFE)
    (htape_acc : ∀ row ∈ tape, w3IdxAccept row.2.1 = true)
    (adversary : Adversary W3_SIZES) (Q : Nat) :
    Pr[fun z => z.1 = some true |
      (simulateQ (ghostTapeStep sk) (cut markedCost (exposedGame adversary) Q)).run
        (plantedCache sk g hi wp, tape, GhostTrace.init)] ≤
    Pr[fun z => IsBad sk z.2 |
      (simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g) (cut markedCost (exposedGame adversary) Q)).run
        (w3Config.initState tape, (fun _ => none, false))] := by
  let sr₀ : RealState := (plantedCache sk g hi wp, tape, GhostTrace.init)
  let bs₀ : BlindState := (w3Config.initState tape, (fun _ => none, false))
  have hcut :
      LiftsR (fun (res : Option Bool × Nat) _ _ => res.1 ≠ some true) (IsBad sk)
        ((simulateQ (ghostTapeStep sk) (cutWithRem markedCost (exposedGame adversary) Q)).run sr₀)
        ((simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
          (cutWithRem markedCost (exposedGame adversary) Q)).run bs₀) := by
    unfold exposedGame
    rw [cutWithRem_query_bind]
    by_cases hQ0 : markedCost (Sig := Bytes SIG_BYTES) .honestKeygen ≤ Q
    · rw [if_pos hQ0]
      -- Phase 1: honestKeygen
      have hkg_lift : LiftsR
          (fun pk rs₁ bs₁ => pk = g w3PkSource ∧ Phase2Inv sk g hi wp tape [] rs₁ bs₁)
          (IsBad sk)
          ((ghostTapeStep sk .honestKeygen).run sr₀)
          ((blindMonitorStep (w3MkEnv tape (hi, wp)) g .honestKeygen).run bs₀) := by
        refine liftsR_weaken ?_
          (one_step_signedR_pres_lifts sk g hi wp hwp tape .honestKeygen (fun _ h => by cases h) sr₀ bs₀ (coupleRel_init sk g hi wp hwp tape))
        intro pk rs₁ bs₁ ⟨hmx, hrel₁, hsr₁⟩
        have hpl₀ : ExtendsPlanted sk g hi wp sr₀.1 := (coupleRel_init sk g hi wp hwp tape).extendsPlanted
        rw [ghostTapeStep_keygen_planted hpl₀ tape GhostTrace.init, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hmx
        rcases hmx with ⟨rfl, rfl⟩
        refine ⟨rfl, hrel₁, Nat.zero_le _, (fun _ h => by cases h),
          (fun _ h => by cases h), (fun _ _ _ h => by cases h),
          (fun m rRaw h => by rw [hsr₁] at h; simp [bs₀, BlindConfig.initState] at h),
          (fun _ _ _ _ _ _ h => by cases h)⟩
      refine liftsR_query_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g) hkg_lift ?_
      intro pk rs₁ bs₁ ⟨hpk, hinv₁⟩
      -- Phase 2: interact
      rw [cutWithRem_bind]
      refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g)
        (liftsR_interact sk g hi wp hwp tape htape_acc (adversary pk) _ [] rs₁ bs₁ hinv₁) ?_
      intro res2 rs₂ bs₂ hrec2
      cases ho2 : res2.1 with
      | none =>
          dsimp only
          simp only [simulateQ_pure, StateT.run_pure]
          exact liftsR_pure (by simp)
      | some p2 =>
          dsimp only
          rcases p2 with ⟨final, log⟩
          have hinv₂ : Phase2Inv sk g hi wp tape log rs₂ bs₂ := by
            simpa using hrec2 final log ho2
          cases final with
          | none =>
              simp only [cutWithRem_pure, simulateQ_pure, StateT.run_pure]
              exact liftsR_pure (by simp)
          | some forgery =>
              -- Phase 3: markPub (verifyTrace ...)
              rw [cutWithRem_bind]
              refine liftsR_sim_bind (isBad_sticky sk (w3MkEnv tape (hi, wp)) g)
                (liftsR_markPub sk g hi wp hwp tape
                  (verifyTrace forgery.message pk forgery.signature) res2.2 rs₂ bs₂ hinv₂.rel) ?_
              intro res3 rs₃ bs₃ hrec3
              cases ho3 : res3.1 with
              | none =>
                  dsimp only
                  simp only [simulateQ_pure, StateT.run_pure]
                  exact liftsR_pure (by simp)
              | some ver =>
                  dsimp only
                  obtain ⟨hrel₃, hcext₃, hsb₃, hhm₃, hpops₃, _, heval₃, hsat₃⟩ := hrec3 ver ho3
                  simp only [cutWithRem_pure, simulateQ_pure, StateT.run_pure]
                  refine liftsR_pure fun hwin => ?_
                  simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hwin
                  obtain ⟨hlife, hver_ok, hnot_in⟩ := hwin
                  have hsb_sub : ∀ row ∈ rs₃.2.2.signedBodies, row ∈ tape := by
                    intro row hrow
                    rw [hsb₃] at hrow
                    rcases hinv₂.sb_in_tape row hrow with hm | hlt
                    · exact hm
                    · have h1 := hinv₂.pops_le
                      have h2 : log.length ≤ N_LIFE := hlife
                      omega
                  have hhm_log₃ : ∀ ctr m r d us buildSig,
                      rs₃.2.2.honestHmsg (w3QHmsg ctr m r) = true →
                      rs₃.1 (w3QHmsg ctr m r) = some d →
                      cpAccept d = true →
                      w3SignBodyPlan wp (hmsgPos d) (hmsgCporsIdx d) (hmsgCporsH d) r ctr = some (us, buildSig) →
                      log.Contains m (buildSig g) := by
                    intro ctr m r d us buildSig hhm hc hpg hpl
                    rw [hhm₃] at hhm
                    have h0 := hinv₂.hm_cached _ hhm
                    cases hc0 : rs₂.1 (w3QHmsg ctr m r) with
                    | none => rw [hc0] at h0; simp at h0
                    | some d0 =>
                        have h1 := hcext₃ _ _ hc0; rw [hc, Option.some.injEq] at h1; subst h1
                        exact hinv₂.hm_log ctr m r d us buildSig hhm hc0 hpg hpl
                  rw [hpk] at hsat₃ heval₃
                  exact terminal_forgery_false hwp hrel₃ log forgery.message forgery.signature
                    hsb_sub hhm_log₃ hnot_in hsat₃ (by rw [← heval₃]; exact hver_ok)
    · rw [if_neg hQ0, simulateQ_pure, StateT.run_pure]
      exact liftsR_pure (by simp)
  -- Project `cutWithRem` -> `cut` via `cut_eq_map_fst_cutWithRem` and apply `liftsR_event`!
  rw [cut_eq_map_fst_cutWithRem, simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map]
  have hcut' :
      LiftsR (fun (oa : Option Bool) _ _ => oa ≠ some true) (IsBad sk)
        ((fun p => (p.1.1, p.2)) <$> (simulateQ (ghostTapeStep sk) (cutWithRem markedCost (exposedGame adversary) Q)).run sr₀)
        ((fun p => (p.1.1, p.2)) <$> (simulateQ (blindMonitorStep (w3MkEnv tape (hi, wp)) g)
          (cutWithRem markedCost (exposedGame adversary) Q)).run bs₀) :=
    liftsR_map Prod.fst (fun _ _ _ h => h) hcut
  exact liftsR_event hcut' (fun z => z.1 = some true) (fun z => IsBad sk z.2)
    (fun _ hb => hb) (fun a _ _ hne heq => False.elim (hne heq))

/-! ### 4. Macro-Expansion Cutoff (`w3_counted_expand_le_cut`) & Master Coupling Bound -/

private def runCountedW {α : Type} (p : OracleComp World α) (σ : QueryCache HashSpec) :
    ProbComp (α × Nat) :=
  (fun x => (x.1.1, Multiplicative.toAdd x.1.2)) <$> ((simulateQ countedOracle p).run).run σ

private theorem counted_forget_cost {α : Type} (p : OracleComp World α) :
    ∀ σ : QueryCache HashSpec,
      (fun z => (z.1.1, z.2)) <$> ((simulateQ countedOracle p).run).run σ =
        (simulateQ worldOracle p).run σ := by
  induction p using OracleComp.inductionOn with
  | pure a => intro σ; simp
  | query_bind q k ih =>
      intro σ
      rw [run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind, StateT.run_bind]
      have hq : ((simulateQ countedOracle (liftM (OracleSpec.query q) : OracleComp World _)).run).run σ =
          (fun p => ((p.1, Multiplicative.ofAdd (hashCost q)), p.2)) <$> (worldOracle q).run σ := by
        rw [simulateQ_query]
        simp [countedOracle, QueryImpl.withAddCost_apply, worldOracle, WriterT.run_bind,
          AddWriterT.run_addTell, WriterT.run_liftM, StateT.run_map]
      rw [hq, map_bind, bind_map_left]
      simp only [StateT.run_map, Functor.map_map]
      refine bind_congr fun step => ?_
      simpa only [Function.comp_def] using ih step.1 step.2

/-- Generalization of `BlindCore.counted_le_cut` across macro expansion `w3Expand sk` using
`w3Expand_min_cost`: any winning run of `simulateQ (w3Expand sk) p` within `Q` raw hash calls
is bounded by `cut markedCost p Q` under `worldOracle`. -/
theorem w3_counted_expand_le_cut {α : Type} (sk : SecretKey)
    (p : OracleComp W3Marked α) (P : α → Prop) :
    ∀ (Q : Nat) (σ : QueryCache HashSpec),
      Pr[fun x : α × Nat => P x.1 ∧ x.2 ≤ Q | runCountedW (simulateQ (w3Expand sk) p) σ] ≤
      Pr[fun z => ∃ a, z.1 = some a ∧ P a |
        (simulateQ worldOracle (simulateQ (w3Expand sk) (cut markedCost p Q))).run σ] := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro Q σ
      simp only [cut_pure, simulateQ_pure, runCountedW, WriterT.run_pure, StateT.run_pure,
        map_pure, probEvent_pure]
      by_cases hP : P a <;> simp [hP]
  | query_bind q k ih =>
      intro Q σ
      rw [cut_query_bind, simulateQ_bind, simulateQ_query]
      dsimp only [OracleSpec.query]; rw [id_map]
      have hL_split :
          runCountedW (w3Expand sk q >>= fun y => simulateQ (w3Expand sk) (k y)) σ =
          ((simulateQ countedOracle (w3Expand sk q)).run).run σ >>= fun step =>
            (fun x : α × Nat => (x.1, Multiplicative.toAdd step.1.2 + x.2)) <$>
              runCountedW (simulateQ (w3Expand sk) (k step.1.1)) step.2 := by
        simp only [runCountedW, simulateQ_bind, WriterT.run_bind, StateT.run_bind,
          StateT.run_map, map_bind, Functor.map_map]
        refine bind_congr fun step => ?_
        simp only [toAdd_mul]
      rw [hL_split, probEvent_bind_eq_expectedValue]
      by_cases hle : markedCost q ≤ Q
      · rw [if_pos hle, simulateQ_bind, simulateQ_query, id_map, simulateQ_bind, StateT.run_bind,
          ← counted_forget_cost (w3Expand sk q) σ, bind_map_left, probEvent_bind_eq_expectedValue]
        refine expectedValue_mono_of_support fun step hstep => ?_
        have hcost := w3Expand_min_cost sk q σ step hstep
        rw [probEvent_map]
        have himp : ∀ x ∈ support (runCountedW (simulateQ (w3Expand sk) (k step.1.1)) step.2),
            ((fun x : α × Nat => P x.1 ∧ x.2 ≤ Q) ∘
              fun x : α × Nat => (x.1, Multiplicative.toAdd step.1.2 + x.2)) x →
            (P x.1 ∧ x.2 ≤ Q - markedCost q) := fun x _ ⟨h1, h2⟩ => ⟨h1, by dsimp only at h2; omega⟩
        exact (probEvent_mono himp).trans (ih step.1.1 (Q - markedCost q) step.2)
      · rw [if_neg hle, simulateQ_pure, simulateQ_pure, StateT.run_pure]
        have hzero : ∀ step ∈ support (((simulateQ countedOracle (w3Expand sk q)).run).run σ),
            Pr[fun x : α × Nat => P x.1 ∧ x.2 ≤ Q |
              (fun x : α × Nat => (x.1, Multiplicative.toAdd step.1.2 + x.2)) <$>
                runCountedW (simulateQ (w3Expand sk) (k step.1.1)) step.2] = 0 := by
          intro step hstep
          have hcost := w3Expand_min_cost sk q σ step hstep
          rw [probEvent_map, probEvent_eq_zero]
          rintro ⟨a, c⟩ _ ⟨_, hle'⟩
          dsimp only at hle'; omega
        calc expectedValue (((simulateQ countedOracle (w3Expand sk q)).run).run σ) _
            ≤ expectedValue (((simulateQ countedOracle (w3Expand sk q)).run).run σ) (fun _ => 0) :=
              expectedValue_mono_of_support fun step hstep => by rw [hzero step hstep]
          _ = 0 := by simp [expectedValue_const probFailure_eq_zero]
          _ ≤ _ := zero_le

private theorem probEvent_eq_of_evalSPMF_eq {α : Type} {mx my : ProbComp α}
    (h : evalSPMF mx = evalSPMF my) (e : α → Prop) :
    Pr[e | mx] = Pr[e | my] := by
  rw [probEvent_def, h, ← probEvent_def]

private theorem mem_support_condUniform {α : Type} [Fintype α] (accept : α → Bool)
    (hne : ∃ s, accept s = true) {s : α} (hs : s ∈ support (condUniform accept hne)) :
    accept s = true := by
  classical
  unfold condUniform at hs
  rw [support_map] at hs
  obtain ⟨i, _, rfl⟩ := hs
  exact @Subtype.property α (fun s => accept s = true) _

private theorem mem_support_sampleDigestTape_acc {accept : CporsIdx → Bool}
    (hne : ∃ s, accept s = true) :
    ∀ {n : Nat} {t : DigestTape}, t ∈ support (sampleDigestTape (condIdxDist accept hne) n) →
      ∀ row ∈ t, accept row.2.1 = true
  | 0, t, ht => by
      simp only [sampleDigestTape, support_pure, Set.mem_singleton_iff] at ht
      subst ht; intro _ h; cases h
  | n + 1, t, ht => by
      rw [sampleDigestTape, mem_support_bind_iff] at ht
      obtain ⟨r, hr, ht⟩ := ht
      rw [mem_support_bind_iff] at ht
      obtain ⟨rest, hrest, ht⟩ := ht
      simp only [mem_support_pure_iff] at ht; subst ht
      intro row hrow
      simp only [List.mem_cons] at hrow
      rcases hrow with rfl | hm
      · unfold sampleDigestRow at hr
        rw [mem_support_bind_iff] at hr; obtain ⟨p, _, hr⟩ := hr
        rw [mem_support_bind_iff] at hr; obtain ⟨s, hs, hr⟩ := hr
        rw [mem_support_bind_iff] at hr; obtain ⟨h, _, hr⟩ := hr
        simp only [mem_support_pure_iff] at hr; subst hr
        exact mem_support_condUniform accept hne hs
      · exact mem_support_sampleDigestTape_acc hne hrest row hm

private theorem specSecurityExperiment_eq_bind_runCountedW (adversary : Adversary W3_SIZES) :
    specSecurityExperiment adversary =
    ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
      runCountedW (simulateQ (w3Expand sk) (exposedGame adversary)) ∅ := by
  unfold specSecurityExperiment
  rw [specGame_eq_bind_givenSk]
  have hlift : (simulateQ countedOracle
      ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
        fun sk => specGameGivenSk sk adversary)).run.run' ∅ =
      ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
        runCountedW (specGameGivenSk sk adversary) ∅ := by
    change runCountedW ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
      fun sk => specGameGivenSk sk adversary) ∅ = _
    simp only [runCountedW, simulateQ_bind, WriterT.run_bind, StateT.run_bind, StateT.run_map,
      map_bind, Functor.map_map]
    have hsk_sim : ((simulateQ countedOracle (liftM ($ᵗ SecretKey : ProbComp SecretKey) :
        OracleComp World SecretKey)).run).run ∅ =
        (fun sk => ((sk, Multiplicative.ofAdd 0), ∅)) <$> ($ᵗ SecretKey : ProbComp SecretKey) := by
      have hcomp : ∀ {α : Type} (p : ProbComp α) (σ : QueryCache HashSpec),
          ((simulateQ countedOracle (liftM p : OracleComp World α)).run).run σ =
          (fun a => ((a, Multiplicative.ofAdd 0), σ)) <$> p := by
        intro α p
        induction p using OracleComp.inductionOn with
        | pure a => intro σ; simp
        | query_bind n k ih =>
            intro σ
            rw [liftM_bind, simulateQ_bind, WriterT.run_bind, StateT.run_bind]
            have hq : ((simulateQ countedOracle
                (liftM (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) : OracleComp World _)).run).run σ =
                (fun a => ((a, Multiplicative.ofAdd 0), σ)) <$>
                  (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) := by
              change ((simulateQ countedOracle (liftM (OracleSpec.query (spec := World) (.inl n)))).run).run σ = _
              rw [simulateQ_query]
              simp only [countedOracle, QueryImpl.withAddCost_apply, hashCost]
              rfl
            rw [hq, bind_map_left, map_bind]
            refine bind_congr fun a => ?_
            dsimp only [Function.comp_def]
            rw [StateT.run_map, ih, Functor.map_map]
            rfl
      exact hcomp ($ᵗ SecretKey : ProbComp SecretKey) ∅
    rw [hsk_sim, bind_map_left]
    refine bind_congr fun sk => ?_
    simp
  rw [hlift]
  refine bind_congr fun sk => ?_
  rw [simulateQ_w3Expand_exposedGame]

/-- Exact zero forgery probability whenever `Q < Q_KG` (keygen itself costs `Q_KG = 325,631`). -/
theorem w3_zero_of_lt_qkg (adversary : Adversary W3_SIZES) (Q : Nat) (hQ : Q < Q_KG) :
    Pr[fun z : Bool × Nat => z.1 = true ∧ z.2 ≤ Q | specSecurityExperiment adversary] = 0 := by
  classical
  rw [specSecurityExperiment_eq_bind_runCountedW, probEvent_bind_eq_expectedValue]
  have hzero : ∀ sk : SecretKey,
      Pr[fun z : Bool × Nat => z.1 = true ∧ z.2 ≤ Q |
        runCountedW (simulateQ (w3Expand sk) (exposedGame adversary)) ∅] = 0 := by
    intro sk
    exact le_antisymm
      ((w3_counted_expand_le_cut sk (exposedGame adversary) (fun b => b = true) Q ∅).trans_eq
        (cut_none_of_lt_qkg (w3Expand sk) (exposedGame adversary)
          (startsWithKeygen_exposedGame adversary) Q hQ ∅ (fun b => b = true)))
      zero_le
  simp_rw [hzero]
  simp [expectedValue_const probFailure_eq_zero]

set_option linter.constructorNameAsVariable false in
/-- **Master Wave 3 Adaptive Coupling Bound:** exact hypothesis needed by
`w3Config.blind_security_of_coupling`! -/
theorem w3_coupling_bound (adversary : Adversary W3_SIZES) (Q : Nat) :
    Pr[fun z : Bool × Nat => z.1 = true ∧ z.2 ≤ Q | specSecurityExperiment adversary] ≤
    Pr[fun z : BlindConfig.BlindOutcome w3Config =>
        z.1 ∈ z.2.1.2.skGuesses ∨ z.2.1.2.advanceHit = true ∨
          z.2.1.2.covHit = true ∨ z.2.2.2 = true |
      sampleDigestTape w3IdxDist N_LIFE >>=
        w3Config.tapeBlindLaw w3RestLaw w3MkEnv (exposedGame adversary) Q] := by
  classical
  rw [specSecurityExperiment_eq_bind_runCountedW, probEvent_bind_eq_expectedValue]
  -- Step 2: Apply `w3_counted_expand_le_cut` pointwise in `sk`, then preplant + tape-world equality!
  have hstep1 :
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => Pr[fun z : Bool × Nat => z.1 = true ∧ z.2 ≤ Q |
          runCountedW (simulateQ (w3Expand sk) (exposedGame adversary)) ∅]) ≤
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => Pr[fun oa : Option Bool => oa = some true |
          Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk)
            (cut markedCost (exposedGame adversary) Q))).run ∅]) := by
    refine expectedValue_mono _ fun sk => ?_
    have h := w3_counted_expand_le_cut sk (exposedGame adversary) (fun b => b = true) Q ∅
    rw [probEvent_map]
    refine h.trans (le_of_eq ?_)
    congr 1; funext z; simp
  -- Step 3: Swap `worldOracle` to planted `ghostTapeStep`, apply `exposedGame_lifts_bad`, then match `tapeBlindLaw`!
  have hstep2 :
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => Pr[fun oa : Option Bool => oa = some true |
          Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk)
            (cut markedCost (exposedGame adversary) Q))).run ∅]) ≤
      Pr[fun z : BlindConfig.BlindOutcome w3Config =>
          z.1 ∈ z.2.1.2.skGuesses ∨ z.2.1.2.advanceHit = true ∨
            z.2.1.2.covHit = true ∨ z.2.2.2 = true |
        sampleDigestTape w3IdxDist N_LIFE >>=
          w3Config.tapeBlindLaw w3RestLaw w3MkEnv (exposedGame adversary) Q] := by
    -- Rewrite RHS by swapping `tape` and `sk` to match LHS order
    have hrhs :
        Pr[fun z : BlindConfig.BlindOutcome w3Config =>
            z.1 ∈ z.2.1.2.skGuesses ∨ z.2.1.2.advanceHit = true ∨
              z.2.1.2.covHit = true ∨ z.2.2.2 = true |
          sampleDigestTape w3IdxDist N_LIFE >>=
            w3Config.tapeBlindLaw w3RestLaw w3MkEnv (exposedGame adversary) Q] =
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey) fun sk =>
          expectedValue (sampleDigestTape w3IdxDist N_LIFE) fun tape =>
            expectedValue w3RestLaw fun rest =>
              expectedValue ($ᵗ Table w3Config.Source : ProbComp (Table w3Config.Source)) fun g =>
                Pr[fun z => IsBad sk z.2 |
                  (simulateQ (blindMonitorStep (w3MkEnv tape rest) g)
                    (cut markedCost (exposedGame adversary) Q)).run
                    (w3Config.initState tape, (fun _ => none, false))] := by
      have hswap :
          evalSPMF (sampleDigestTape w3IdxDist N_LIFE >>=
            w3Config.tapeBlindLaw w3RestLaw w3MkEnv (exposedGame adversary) Q) =
          evalSPMF (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
            sampleDigestTape w3IdxDist N_LIFE >>= fun tape =>
              w3RestLaw >>= fun rest =>
                ($ᵗ Table w3Config.Source : ProbComp (Table w3Config.Source)) >>= fun g =>
                  (simulateQ (blindMonitorStep (w3MkEnv tape rest) g)
                    (cut markedCost (exposedGame adversary) Q)).run
                    (w3Config.initState tape, (fun _ => none, false)) >>= fun z =>
                    pure (sk, ((z.1, z.2.1), z.2.2))) := by
        unfold BlindConfig.tapeBlindLaw
        rw [evalSPMF_bind_bind_swap]
        refine evalSPMF_bind_congr fun sk _ =>
          evalSPMF_bind_congr fun tape _ =>
          evalSPMF_bind_congr fun rest _ =>
          evalSPMF_bind_congr fun g _ => ?_
        have hsim :
            (simulateQ (blindMonitor g)
              (w3Config.compileBlind (w3MkEnv tape rest) (cut markedCost (exposedGame adversary) Q)
                (w3Config.initState tape))).run (fun _ => none, false) =
            (fun z => ((z.1, z.2.1), z.2.2)) <$>
              (simulateQ (blindMonitorStep (w3MkEnv tape rest) g)
                (cut markedCost (exposedGame adversary) Q)).run
                (w3Config.initState tape, (fun _ => none, false)) :=
          (simulateQ_blindMonitorStep_eq (C := w3Config) (w3MkEnv tape rest) g
            (cut markedCost (exposedGame adversary) Q) (w3Config.initState tape) (fun _ => none, false)).symm
        exact (congrArg (fun p => evalSPMF (p >>= fun res => pure (sk, res))) hsim).trans
          (congrArg evalSPMF (bind_map_left _ _ _))
      rw [probEvent_eq_of_evalSPMF_eq hswap]
      simp only [probEvent_bind_eq_expectedValue]
      congr 1; funext sk; congr 1; funext tape; congr 1; funext rest; congr 1; funext g
      rw [probEvent_eq_tsum_ite, expectedValue_def]
      refine tsum_congr fun z => ?_
      simp only [probEvent_pure, IsBad, IsBadC]
      by_cases h : sk ∈ z.2.1.skGuesses ∨ z.2.1.advanceHit = true ∨
        z.2.1.covHit = true ∨ z.2.2.2 = true <;> simp [h]
    rw [hrhs]
    refine expectedValue_mono _ fun sk => ?_
    -- Rewrite LHS `worldOracle` using `evalSPMF_planted_tapeWorld_eq_world`
    rw [← probEvent_eq_of_evalSPMF_eq
      (evalSPMF_planted_tapeWorld_eq_world sk (cut markedCost (exposedGame adversary) Q))]
    simp only [probEvent_bind_eq_expectedValue]
    refine expectedValue_mono_of_support fun tape htape => ?_
    refine expectedValue_mono_of_support fun rest hrest => ?_
    refine expectedValue_mono _ fun g => ?_
    have hwp : ∀ w, ValidWotsPrefix (rest.2 w) := by
      simp only [w3RestLaw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrest
      obtain ⟨_, _, wp, hwp_mem, heq⟩ := hrest
      rw [heq]
      exact mem_support_sampleWotsTable hwp_mem
    have htl : tape.length = N_LIFE := sampleDigestTape_length htape
    rw [← ghostTapeStep_map_fst sk (cut markedCost (exposedGame adversary) Q)
      (plantedCache sk g rest.1 rest.2) tape GhostTrace.init, probEvent_map]
    have htacc : ∀ row ∈ tape, w3IdxAccept row.2.1 = true := by
      change tape ∈ support (sampleDigestTape (condIdxDist w3IdxAccept w3IdxAccept_nonempty) N_LIFE) at htape
      exact mem_support_sampleDigestTape_acc (accept := w3IdxAccept) w3IdxAccept_nonempty (n := N_LIFE) htape
    exact exposedGame_lifts_bad sk g rest.1 rest.2 hwp tape htl htacc adversary Q
  exact hstep1.trans hstep2

end ShrincsGolfCandidate.W3.Sec.Coupling

#print axioms ShrincsGolfCandidate.W3.Sec.Coupling.w3_counted_expand_le_cut
#print axioms ShrincsGolfCandidate.W3.Sec.Coupling.exposedGame_lifts_bad
#print axioms ShrincsGolfCandidate.W3.Sec.Coupling.w3_zero_of_lt_qkg
#print axioms ShrincsGolfCandidate.W3.Sec.Coupling.w3_coupling_bound
