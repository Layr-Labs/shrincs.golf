import ShrincsGolfCandidate.M167_2832.SecR97Eager

/-!
# `M167_2832` R97 Eager Bridge — Part 2 (`SecR97EagerInv.lean`)

`otherBad` invariance (`erun_setOB`), `runO_eager`, and table invariants `TInv` / `Grow` /
`etouch_props` / `ehqLookup_props` / `esignLookup_props`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecR97Eager

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (runO)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 6. `otherBad` is never read -/

theorem etouch_setOB (P : Prm G D) (m : Msg) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D) (b : Bool) :
    etouch P m r0t V { c with otherBad := b } = { etouch P m r0t V c with otherBad := b } := by
  unfold etouch walkCore
  cases c.mst m <;> rfl

theorem ehqFresh_setOB (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) (b : Bool) :
    ehqFresh V r m { c with otherBad := b } =
      ((ehqFresh V r m c).1, { (ehqFresh V r m c).2 with otherBad := b }) := by
  rcases c with ⟨cache, mst, sd, bp, tg, er, ob⟩
  unfold ehqFresh
  dsimp only
  cases cache (r, m) with
  | some a => rfl
  | none => cases V (r, m) <;> rfl

theorem ehqLookup_setOB (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) (b : Bool) :
    ehqLookup V r m { c with otherBad := b } =
      ((ehqLookup V r m c).1, { (ehqLookup V r m c).2 with otherBad := b }) := by
  rcases c with ⟨cache, mst, sd, bp, tg, er, ob⟩
  have hF := ehqFresh_setOB V r m ⟨cache, mst, sd, bp, tg, er, ob⟩ b
  unfold ehqLookup
  dsimp only at hF ⊢
  cases mst m with
  | hidden x =>
    dsimp only
    split_ifs
    · cases V (x, m) <;> rfl
    · exact hF
  | earlyHit x g k =>
    dsimp only
    split_ifs
    · rfl
    · exact hF
  | signedFresh x g =>
    dsimp only
    split_ifs
    · rfl
    · exact hF
  | signedEarly x g k =>
    dsimp only
    split_ifs
    · rfl
    · exact hF
  | untouched => exact hF
  | noHon => exact hF

theorem esignLookup_setOB (V : G × Msg → Option D) (m : Msg) (c : Core G Msg D) (b : Bool) :
    esignLookup V m { c with otherBad := b } =
      ((esignLookup V m c).1, { (esignLookup V m c).2 with otherBad := b }) := by
  rcases c with ⟨cache, mst, sd, bp, tg, er, ob⟩
  unfold esignLookup
  dsimp only
  cases mst m with
  | hidden x => dsimp only; cases V (x, m) <;> rfl
  | _ => rfl

theorem erun_setOB (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) :
    ∀ (A : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (b : Bool),
      erun P r0t V A rem srem { c with otherBad := b } =
        ({ (erun P r0t V A rem srem c).1 with otherBad := b }, (erun P r0t V A rem srem c).2) := by
  intro A
  induction A with
  | done => intro rem srem c b; rfl
  | hq r m k ih =>
    intro rem srem c b
    cases rem with
    | zero => rfl
    | succ rem => simp only [erun]; rw [etouch_setOB, ehqLookup_setOB, ih]
  | sign m k ih =>
    intro rem srem c b
    cases rem with
    | zero => rfl
    | succ rem =>
      cases srem with
      | zero => rfl
      | succ srem => simp only [erun]; rw [etouch_setOB, esignLookup_setOB, ih]
  | other k ih =>
    intro rem srem c b
    cases rem with
    | zero => rfl
    | succ rem => simp only [erun]; rw [ih]

/-! ### 7. The lazy run is the eager run -/

theorem congr_erun (P : Prm G D) {X β : Type} (core : X → Core G Msg D) (adv : X → Adv G Msg D) (rem srem : Nat)
    (OUT : Core G Msg D × Nat → β) :
    Congr core (fun x r0 V => (pure (OUT (erun P r0 V (adv x) rem srem (core x))) : ProbComp β)) := by
  intro x r0 r0' V V' h0 hV
  beta_reduce
  rw [erun_congr P (adv x) rem srem (core x) h0 hV]

/-- **R97 lazy = eager.** The joint law of (core, `#other`) of `runO` on empty streams, read through any `OUT` that
    ignores `otherBad`, is the law of the eager run on tables drawn from any absorbing sampler `S`. -/
theorem runO_eager {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) :
    ∀ (A : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) {β : Type} (OUT : Core G Msg D × Nat → β),
      (∀ c b n, OUT ({ c with otherBad := b }, n) = OUT (c, n)) →
      𝒮[runO P A rem srem ⟨c, [], []⟩ >>= fun p => pure (OUT (p.1.core, p.2))] =
        𝒮[S >>= fun t => pure (OUT (erun P t.r0 (ext c t) A rem srem c))] := by
  intro A
  induction A with
  | done =>
    intro rem srem c β OUT _
    simp only [runO, erun, pure_bind]
    exact (const_bind S _).symm
  | hq r m k ih =>
    intro rem srem c β OUT hOUT
    cases rem with
    | zero =>
      simp only [runO, erun, pure_bind]
      exact (const_bind S _).symm
    | succ rem =>
      simp only [runO, erun]
      rw [hqStep_nil]
      simp only [bind_assoc, pure_bind]
      trans 𝒮[(hqPre P r m c >>= lfin P m) >>= fun p => S >>= fun t =>
          (pure (OUT (erun P t.r0 (ext p.2 t) (k p.1) rem srem p.2)) : ProbComp β)]
      · simp only [bind_assoc]
        apply evalSPMF_bind_congr'; intro pre
        apply evalSPMF_bind_congr'; intro p
        exact ih p.1 rem srem p.2 OUT hOUT
      · unfold hqPre
        simp only [bind_assoc]
        let Ψ : Option D × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp β :=
          fun p r0 V => pure (OUT (erun P r0 V (k p.1) rem srem p.2))
        have hΨ : Congr Prod.snd Ψ := congr_erun P Prod.snd (fun p => k p.1) rem srem OUT
        trans 𝒮[touch P m c >>= fun c1 => S >>= fun t => Ψ (ehqLookup (ext c1 t) r m c1) t.r0 (ext c1 t)]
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
    | zero =>
      simp only [runO, erun, pure_bind]
      exact (const_bind S _).symm
    | succ rem =>
      cases srem with
      | zero =>
        simp only [runO, erun, pure_bind]
        exact (const_bind S _).symm
      | succ srem =>
        simp only [runO, erun]
        rw [signStep_nil]
        simp only [bind_assoc, pure_bind]
        trans 𝒮[(sgPre P m c >>= sfin P m) >>= fun p => S >>= fun t =>
            (pure (OUT (erun P t.r0 (ext p.2 t) (k p.1) rem srem p.2)) : ProbComp β)]
        · simp only [bind_assoc]
          apply evalSPMF_bind_congr'; intro pre
          apply evalSPMF_bind_congr'; intro p
          exact ih p.1 rem srem p.2 OUT hOUT
        · unfold sgPre
          simp only [bind_assoc, pure_bind]
          let Ψ : Option (G × D) × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp β :=
            fun p r0 V => pure (OUT (erun P r0 V (k p.1) rem srem p.2))
          have hΨ : Congr Prod.snd Ψ := congr_erun P Prod.snd (fun p => k p.1) rem srem OUT
          trans 𝒮[touch P m c >>= fun c1 => S >>= fun t => Ψ (esignLookup (ext c1 t) m c1) t.r0 (ext c1 t)]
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
    | zero =>
      simp only [runO, erun, pure_bind]
      exact (const_bind S _).symm
    | succ rem =>
      simp only [runO, erun, otherStep, bind_assoc, pure_bind]
      trans 𝒮[P.oth >>= fun b => S >>= fun t =>
          (pure (OUT ((erun P t.r0 (ext c t) k rem srem c).1, (erun P t.r0 (ext c t) k rem srem c).2 + 1)) :
            ProbComp β)]
      · apply evalSPMF_bind_congr'; intro b
        have := ih rem srem { c with otherBad := c.otherBad || b } (fun z => OUT (z.1, z.2 + 1))
          (fun c' b' n => hOUT c' b' (n + 1))
        rw [this]
        apply evalSPMF_bind_congr'; intro t
        have hx : ext { c with otherBad := c.otherBad || b } t = ext c t := rfl
        rw [hx, erun_setOB, hOUT]
      · exact const_bind P.oth _

/-! ### 8. Table invariants of the eager run (answers are table lookups) -/

/-- Invariants of a core reached by the eager run on overlay `V` from the empty core. -/
structure TInv (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D) : Prop where
  cache : ∀ p a, c.cache p = some a → a = V p
  dig : ∀ m x g, (c.mst m).hon = some x → (c.mst m).dig = some g → V (x, m) = some g
  untouched : ∀ m r, c.mst m = .untouched → c.cache (r, m) = none
  tagged : ∀ p g, c.cache p = some (some g) → (p.1, p.2, g) ∈ c.tag3
  early : ∀ m x g k, c.mst m = .earlyHit x g k → (x, m, g) ∈ c.early
  hon : ∀ m, c.mst m ≠ .untouched → (c.mst m).hon = (ewalk P m (r0t m) V P.T 0 (fun _ => none)).1
  sd : ∀ m x g, (c.mst m = .signedFresh x g ∨ ∃ k, c.mst m = .signedEarly x g k) → g ∈ c.sd

theorem tinv_empty (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) :
    TInv P r0t V (emptyCore : Core G Msg D) where
  cache := fun _ _ h => by simp [emptyCore] at h
  dig := fun _ _ _ h _ => by simp [emptyCore, MState.hon] at h
  untouched := fun _ _ _ => rfl
  tagged := fun _ _ h => by simp [emptyCore] at h
  early := fun _ _ _ _ h => by simp [emptyCore] at h
  hon := fun _ h => absurd rfl h
  sd := fun _ _ _ h => by rcases h with h | ⟨_, h⟩ <;> simp [emptyCore] at h

theorem ext_empty (t : Tabs G Msg D) : ext (emptyCore : Core G Msg D) t = t.T := by
  funext p
  have h : ¬ IsHon (emptyCore : Core G Msg D) p := by unfold IsHon; simp [emptyCore, MState.hon]
  rw [ext_apply_nhon t h]; rfl

/-- The walk ignores cache entries of other messages, and a cache with no `(·, m)` entry walks like the empty one. -/
theorem ewalk_fst_of_cache (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
    ∀ (n i : Nat) (κ κ' : G × Msg → Option (Option D)), (∀ r, κ (r, m) = κ' (r, m)) →
      (ewalk P m r0 V n i κ).1 = (ewalk P m r0 V n i κ').1 := by
  intro n
  induction n with
  | zero => intro i κ κ' _; rfl
  | succ n ih =>
    intro i κ κ' h
    simp only [ewalk]
    rw [h (P.line r0 i)]
    cases κ' (P.line r0 i, m) with
    | some _ => exact ih (i + 1) κ κ' h
    | none =>
      cases V (P.line r0 i, m) with
      | some _ => rfl
      | none =>
        refine ih (i + 1) _ _ fun r => ?_
        by_cases e : (r, m) = (P.line r0 i, m)
        · rw [e]; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e, h r]

/-- Walk caches hold only rejections. -/
theorem ewalk_cache_rej (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
    ∀ (n i : Nat) (κ : G × Msg → Option (Option D)) (p : G × Msg) (a : Option D),
      (ewalk P m r0 V n i κ).2 p = some a → κ p = some a ∨ (a = none ∧ V p = none ∧ p.2 = m) := by
  intro n
  induction n with
  | zero => intro i κ p a h; exact Or.inl h
  | succ n ih =>
    intro i κ p a h
    simp only [ewalk] at h
    cases hc : κ (P.line r0 i, m) with
    | some _ => rw [hc] at h; exact ih (i + 1) κ p a h
    | none =>
      rw [hc] at h
      cases hv : V (P.line r0 i, m) with
      | some _ => rw [hv] at h; exact Or.inl h
      | none =>
        rw [hv] at h
        rcases ih (i + 1) _ p a h with h1 | h1
        · by_cases e : p = (P.line r0 i, m)
          · subst e; simp at h1; exact Or.inr ⟨h1.symm, hv, rfl⟩
          · rw [Function.update_of_ne e] at h1; exact Or.inl h1
        · exact Or.inr h1

/-- The accepted walk point has an accepted table entry. -/
theorem ewalk_some_acc (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
    ∀ (n i : Nat) (κ : G × Msg → Option (Option D)) (x : G),
      (ewalk P m r0 V n i κ).1 = some x → (V (x, m)).isSome = true := by
  intro n
  induction n with
  | zero => intro i κ x h; simp [ewalk] at h
  | succ n ih =>
    intro i κ x h
    simp only [ewalk] at h
    cases hc : κ (P.line r0 i, m) with
    | some _ => rw [hc] at h; exact ih (i + 1) κ x h
    | none =>
      rw [hc] at h
      cases hv : V (P.line r0 i, m) with
      | some _ => rw [hv] at h; simp only [Option.some.injEq] at h; subst h; simp [hv]
      | none => rw [hv] at h; exact ih (i + 1) _ x h

def IsSignedAt (c : Core G Msg D) (m : Msg) (x : G) : Prop :=
  ∃ g, c.mst m = .signedFresh x g ∨ ∃ k, c.mst m = .signedEarly x g k

/-- `c'` extends `c` for the final comparison: seen answers, signed points and signed digests persist, and no new
    point is signed. -/
structure Grow (c c' : Core G Msg D) : Prop where
  seen : ∀ e ∈ advSeen c, e ∈ advSeen c'
  signed : ∀ m x, IsSignedAt c m x → IsSignedAt c' m x
  sd : ∀ y ∈ c.sd, y ∈ c'.sd

theorem Grow.refl (c : Core G Msg D) : Grow c c := ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩
theorem Grow.trans {c1 c2 c3 : Core G Msg D} (h1 : Grow c1 c2) (h2 : Grow c2 c3) : Grow c1 c3 :=
  ⟨fun e h => h2.seen e (h1.seen e h), fun m x h => h2.signed m x (h1.signed m x h), fun y h => h2.sd y (h1.sd y h)⟩

theorem etouch_props (P : Prm G D) (m : Msg) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D)
    (hI : TInv P r0t V c) :
    TInv P r0t V (etouch P m r0t V c) ∧ (etouch P m r0t V c).mst m ≠ .untouched ∧ Grow c (etouch P m r0t V c) ∧
      (∀ m' x, IsSignedAt (etouch P m r0t V c) m' x → IsSignedAt c m' x) := by
  unfold etouch
  cases hm : c.mst m with
  | untouched =>
    dsimp only
    set w := ewalk P m (r0t m) V P.T 0 c.cache with hw
    have hmw : (walkCore c m w).mst m = (match w.1 with | none => MState.noHon | some x => MState.hidden x) := by
      unfold walkCore; simp only [Function.update_self]; rfl
    have hmo : ∀ m', m' ≠ m → (walkCore c m w).mst m' = c.mst m' := by
      intro m' e; simp [walkCore, Function.update_of_ne e]
    have hnotsig : ∀ m' x, IsSignedAt (walkCore c m w) m' x → IsSignedAt c m' x := by
      intro m' x h
      by_cases e : m' = m
      · subst e; obtain ⟨g, h⟩ := h; rw [hmw] at h
        rcases h with h | ⟨k, h⟩ <;> (revert h; cases w.1 <;> simp)
      · unfold IsSignedAt at h ⊢; rwa [hmo m' e] at h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨fun e h => h, ?_, fun y h => h⟩, hnotsig⟩
    · intro p a h
      rcases ewalk_cache_rej P m (r0t m) V P.T 0 c.cache p a h with h1 | ⟨rfl, hv, _⟩
      · exact hI.cache p a h1
      · exact hv.symm
    · intro m' x g hh hd
      by_cases e : m' = m
      · subst e; rw [hmw] at hd; revert hd; cases w.1 <;> simp [MState.dig]
      · rw [hmo m' e] at hh hd; exact hI.dig m' x g hh hd
    · intro m' r hu
      by_cases e : m' = m
      · subst e; rw [hmw] at hu; revert hu; cases w.1 <;> simp
      · rw [hmo m' e] at hu
        show w.2 (r, m') = none
        rw [hw, ewalk_cache_other P m (r0t m) V P.T 0 c.cache (r, m') e]
        exact hI.untouched m' r hu
    · intro p g h
      rcases ewalk_cache_rej P m (r0t m) V P.T 0 c.cache p (some g) h with h1 | ⟨h1, _⟩
      · exact hI.tagged p g h1
      · cases h1
    · intro m' x g k hm'
      by_cases e : m' = m
      · subst e; rw [hmw] at hm'; revert hm'; cases w.1 <;> simp
      · rw [hmo m' e] at hm'; exact hI.early m' x g k hm'
    · intro m' hu
      by_cases e : m' = m
      · subst e
        rw [hmw]
        have : w.1 = (ewalk P m' (r0t m') V P.T 0 (fun _ => none)).1 :=
          ewalk_fst_of_cache P m' (r0t m') V P.T 0 _ _ (fun r => hI.untouched m' r hm)
        rw [← this]; cases w.1 <;> rfl
      · rw [hmo m' e] at hu ⊢; exact hI.hon m' hu
    · intro m' x g h
      by_cases e : m' = m
      · subst e; rw [hmw] at h; rcases h with h | ⟨k, h⟩ <;> (revert h; cases w.1 <;> simp)
      · rw [hmo m' e] at h; exact hI.sd m' x g h
    · rw [hmw]; cases w.1 <;> simp
    · intro m' x h
      by_cases e : m' = m
      · subst e; exfalso; obtain ⟨g, h⟩ := h; rw [hm] at h; rcases h with h | ⟨k, h⟩ <;> cases h
      · unfold IsSignedAt at h ⊢; rwa [hmo m' e]
  | noHon => exact ⟨hI, by simp [hm], Grow.refl c, fun _ _ h => h⟩
  | hidden x => exact ⟨hI, by simp [hm], Grow.refl c, fun _ _ h => h⟩
  | earlyHit x g k => exact ⟨hI, by simp [hm], Grow.refl c, fun _ _ h => h⟩
  | signedFresh x g => exact ⟨hI, by simp [hm], Grow.refl c, fun _ _ h => h⟩
  | signedEarly x g k => exact ⟨hI, by simp [hm], Grow.refl c, fun _ _ h => h⟩

theorem ehqFresh_props {P : Prm G D} {r0t : Msg → G} {V : G × Msg → Option D} {c : Core G Msg D}
    (hI : TInv P r0t V c) (r : G) (m : Msg) (ht : c.mst m ≠ .untouched) :
    (ehqFresh V r m c).1 = V (r, m) ∧ TInv P r0t V (ehqFresh V r m c).2 ∧ Grow c (ehqFresh V r m c).2 ∧
      (∀ m' x, IsSignedAt (ehqFresh V r m c).2 m' x → IsSignedAt c m' x) ∧
      (∀ g, V (r, m) = some g → (r, m, g) ∈ advSeen (ehqFresh V r m c).2) := by
  unfold ehqFresh
  cases hc : c.cache (r, m) with
  | some a =>
    refine ⟨hI.cache _ a hc, hI, Grow.refl c, fun _ _ h => h, fun g hg => ?_⟩
    have : a = some g := (hI.cache _ a hc).trans hg
    subst this
    exact List.mem_append_left _ (hI.tagged _ g hc)
  | none =>
    have hne : ∀ m', c.mst m' = .untouched → ∀ r', (r', m') ≠ (r, m) := by
      intro m' hu r' e; have := congrArg Prod.snd e; simp at this; subst this; exact ht hu
    cases hv : V (r, m) with
    | some g =>
      dsimp only
      refine ⟨rfl, ⟨?_, hI.dig, ?_, ?_, hI.early, hI.hon, hI.sd⟩, ⟨?_, fun _ _ h => h, fun _ h => h⟩,
        fun _ _ h => h, ?_⟩
      · intro p a h
        by_cases e : p = (r, m)
        · subst e; simp at h; rw [← h, hv]
        · dsimp only at h; rw [Function.update_of_ne e] at h; exact hI.cache p a h
      · intro m' r' hu; dsimp only; rw [Function.update_of_ne (hne m' hu r')]; exact hI.untouched m' r' hu
      · intro p g' h
        by_cases e : p = (r, m)
        · subst e; simp at h; subst h; exact List.mem_cons_self
        · dsimp only at h; rw [Function.update_of_ne e] at h; exact List.mem_cons_of_mem _ (hI.tagged p g' h)
      · intro e he
        unfold advSeen at he ⊢
        rcases List.mem_append.mp he with h1 | h1
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
        · exact List.mem_append_right _ h1
      · intro g' hg'; cases hg'
        exact List.mem_append_left _ List.mem_cons_self
    | none =>
      dsimp only
      refine ⟨rfl, ⟨?_, hI.dig, ?_, ?_, hI.early, hI.hon, hI.sd⟩, ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩,
        fun _ _ h => h, fun g hg => by cases hg⟩
      · intro p a h
        by_cases e : p = (r, m)
        · subst e; simp at h; rw [← h, hv]
        · dsimp only at h; rw [Function.update_of_ne e] at h; exact hI.cache p a h
      · intro m' r' hu; dsimp only; rw [Function.update_of_ne (hne m' hu r')]; exact hI.untouched m' r' hu
      · intro p g' h
        by_cases e : p = (r, m)
        · subst e; simp at h
        · dsimp only at h; rw [Function.update_of_ne e] at h; exact hI.tagged p g' h

theorem ehqLookup_props {P : Prm G D} {r0t : Msg → G} {V : G × Msg → Option D} {c : Core G Msg D}
    (hI : TInv P r0t V c) (r : G) (m : Msg) (ht : c.mst m ≠ .untouched) :
    (ehqLookup V r m c).1 = V (r, m) ∧ TInv P r0t V (ehqLookup V r m c).2 ∧ Grow c (ehqLookup V r m c).2 ∧
      (∀ m' x, IsSignedAt (ehqLookup V r m c).2 m' x → IsSignedAt c m' x) ∧
      (∀ g, V (r, m) = some g → (r, m, g) ∈ advSeen (ehqLookup V r m c).2 ∨ IsSignedAt (ehqLookup V r m c).2 m r) := by
  have hF := ehqFresh_props hI r m ht
  have hF' : (ehqFresh V r m c).1 = V (r, m) ∧ TInv P r0t V (ehqFresh V r m c).2 ∧ Grow c (ehqFresh V r m c).2 ∧
      (∀ m' x, IsSignedAt (ehqFresh V r m c).2 m' x → IsSignedAt c m' x) ∧
      (∀ g, V (r, m) = some g → (r, m, g) ∈ advSeen (ehqFresh V r m c).2 ∨
        IsSignedAt (ehqFresh V r m c).2 m r) :=
    ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun g hg => Or.inl (hF.2.2.2.2 g hg)⟩
  unfold ehqLookup
  cases hm : c.mst m with
  | untouched => exact absurd hm ht
  | noHon => exact hF'
  | hidden x =>
    dsimp only
    split_ifs with hrx
    · subst hrx
      cases hv : V (r, m) with
      | none => exact ⟨rfl, hI, Grow.refl c, fun _ _ h => h, fun g hg => by cases hg⟩
      | some g =>
        dsimp only
        have hmo : ∀ m', m' ≠ m → (earlyUpd m r g c).mst m' = c.mst m' := by
          intro m' e; simp [earlyUpd, Function.update_of_ne e]
        have hmm : (earlyUpd m r g c).mst m = .earlyHit r g c.early.length := by simp [earlyUpd]
        refine ⟨rfl, ⟨hI.cache, ?_, ?_, hI.tagged, ?_, ?_, ?_⟩, ⟨?_, ?_, fun _ h => h⟩, ?_, ?_⟩
        · intro m' x' g' hh hd
          by_cases e : m' = m
          · subst e; rw [hmm] at hh hd; simp [MState.hon, MState.dig] at hh hd; subst hh; subst hd; exact hv
          · rw [hmo m' e] at hh hd; exact hI.dig m' x' g' hh hd
        · intro m' r' hu
          by_cases e : m' = m
          · subst e; rw [hmm] at hu; cases hu
          · rw [hmo m' e] at hu; exact hI.untouched m' r' hu
        · intro m' x' g' k' h
          by_cases e : m' = m
          · subst e; rw [hmm] at h; simp at h; obtain ⟨rfl, rfl, -⟩ := h
            simp [earlyUpd]
          · rw [hmo m' e] at h; simp [earlyUpd]; exact Or.inl (hI.early m' x' g' k' h)
        · intro m' hu
          by_cases e : m' = m
          · subst e; rw [hmm, ← hI.hon m' (by rw [hm]; simp), hm]; rfl
          · rw [hmo m' e] at hu ⊢; exact hI.hon m' hu
        · intro m' x' g' h
          by_cases e : m' = m
          · subst e; rw [hmm] at h; rcases h with h | ⟨k, h⟩ <;> cases h
          · rw [hmo m' e] at h; exact hI.sd m' x' g' h
        · intro e he; unfold advSeen at he ⊢; simp only [earlyUpd, List.mem_append] at he ⊢
          rcases he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · intro m' x' h
          by_cases e : m' = m
          · subst e; exfalso; obtain ⟨g', h⟩ := h; rw [hm] at h; rcases h with h | ⟨k, h⟩ <;> cases h
          · unfold IsSignedAt at h ⊢; rwa [hmo m' e]
        · intro m' x' h
          by_cases e : m' = m
          · subst e; exfalso; obtain ⟨g', h⟩ := h; rw [hmm] at h; rcases h with h | ⟨k, h⟩ <;> cases h
          · unfold IsSignedAt at h ⊢; rwa [← hmo m' e]
        · intro g' hg'; cases hg'
          left; unfold advSeen; simp [earlyUpd]
    · exact hF'
  | earlyHit x g k =>
    dsimp only
    split_ifs with hrx
    · subst hrx
      have hd := hI.dig m r g (by rw [hm]; rfl) (by rw [hm]; rfl)
      refine ⟨hd.symm, hI, Grow.refl c, fun _ _ h => h, fun g' hg' => ?_⟩
      rw [hd] at hg'; cases hg'
      left; exact List.mem_append_right _ (hI.early m r g k hm)
    · exact hF'
  | signedFresh x g =>
    dsimp only
    split_ifs with hrx
    · subst hrx
      have hd := hI.dig m r g (by rw [hm]; rfl) (by rw [hm]; rfl)
      exact ⟨hd.symm, hI, Grow.refl c, fun _ _ h => h, fun g' _ => Or.inr ⟨g, Or.inl hm⟩⟩
    · exact hF'
  | signedEarly x g k =>
    dsimp only
    split_ifs with hrx
    · subst hrx
      have hd := hI.dig m r g (by rw [hm]; rfl) (by rw [hm]; rfl)
      exact ⟨hd.symm, hI, Grow.refl c, fun _ _ h => h, fun g' _ => Or.inr ⟨g, Or.inr ⟨k, hm⟩⟩⟩
    · exact hF'

theorem esignLookup_props {P : Prm G D} {r0t : Msg → G} {V : G × Msg → Option D} {c : Core G Msg D}
    (hI : TInv P r0t V c) (m : Msg) (ht : c.mst m ≠ .untouched) :
    (esignLookup V m c).1 = ((c.mst m).hon).bind (fun x => (V (x, m)).map (fun g => (x, g))) ∧
      TInv P r0t V (esignLookup V m c).2 ∧ Grow c (esignLookup V m c).2 ∧
      (∀ m' x, IsSignedAt (esignLookup V m c).2 m' x → IsSignedAt c m' x ∨ (m' = m ∧ (c.mst m).hon = some x)) ∧
      (∀ x g, (esignLookup V m c).1 = some (x, g) →
        IsSignedAt (esignLookup V m c).2 m x ∧ g ∈ (esignLookup V m c).2.sd) := by
  unfold esignLookup
  cases hm : c.mst m with
  | untouched => exact absurd hm ht
  | noHon =>
    refine ⟨by simp [MState.hon], hI, Grow.refl c, fun _ _ h => Or.inl h, fun _ _ h => by cases h⟩
  | hidden x =>
    dsimp only
    cases hv : V (x, m) with
    | none => exact ⟨by simp [MState.hon, hv], hI, Grow.refl c, fun _ _ h => Or.inl h, fun _ _ h => by cases h⟩
    | some g =>
      dsimp only
      have hmo : ∀ m', m' ≠ m → (freshUpd m x g c).mst m' = c.mst m' := by
        intro m' e; simp [freshUpd, Function.update_of_ne e]
      have hmm : (freshUpd m x g c).mst m = .signedFresh x g := by simp [freshUpd]
      refine ⟨by simp [MState.hon, hv], ⟨hI.cache, ?_, ?_, hI.tagged, ?_, ?_, ?_⟩,
        ⟨fun e h => h, ?_, fun y h => by simp [freshUpd]; exact Or.inr h⟩, ?_, ?_⟩
      · intro m' x' g' hh hd
        by_cases e : m' = m
        · subst e; rw [hmm] at hh hd; simp [MState.hon, MState.dig] at hh hd; subst hh; subst hd; exact hv
        · rw [hmo m' e] at hh hd; exact hI.dig m' x' g' hh hd
      · intro m' r' hu
        by_cases e : m' = m
        · subst e; rw [hmm] at hu; cases hu
        · rw [hmo m' e] at hu; exact hI.untouched m' r' hu
      · intro m' x' g' k' h
        by_cases e : m' = m
        · subst e; rw [hmm] at h; cases h
        · rw [hmo m' e] at h; exact hI.early m' x' g' k' h
      · intro m' hu
        by_cases e : m' = m
        · subst e; rw [hmm, ← hI.hon m' (by rw [hm]; simp), hm]; rfl
        · rw [hmo m' e] at hu ⊢; exact hI.hon m' hu
      · intro m' x' g' h
        by_cases e : m' = m
        · subst e; rw [hmm] at h
          rcases h with h | ⟨k, h⟩
          · cases h; simp [freshUpd]
          · cases h
        · rw [hmo m' e] at h; simp [freshUpd]; exact Or.inr (hI.sd m' x' g' h)
      · intro m' x' h
        by_cases e : m' = m
        · subst e; exfalso; obtain ⟨g', h⟩ := h; rw [hm] at h; rcases h with h | ⟨k, h⟩ <;> cases h
        · unfold IsSignedAt at h ⊢; rwa [hmo m' e]
      · intro m' x' h
        by_cases e : m' = m
        · subst e; right; obtain ⟨g', h⟩ := h; rw [hmm] at h
          rcases h with h | ⟨k, h⟩
          · cases h; exact ⟨rfl, by simp [MState.hon]⟩
          · cases h
        · left; unfold IsSignedAt at h ⊢; rwa [← hmo m' e]
      · intro x' g' h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨g, Or.inl hmm⟩, by simp [freshUpd]⟩
  | earlyHit x g k =>
    dsimp only
    have hd := hI.dig m x g (by rw [hm]; rfl) (by rw [hm]; rfl)
    have hmo : ∀ m', m' ≠ m → (Function.update c.mst m (.signedEarly x g k)) m' = c.mst m' := by
      intro m' e; simp [Function.update_of_ne e]
    refine ⟨by simp [MState.hon, hd], ⟨hI.cache, ?_, ?_, hI.tagged, ?_, ?_, ?_⟩,
      ⟨fun e h => h, ?_, fun y h => by simp; exact Or.inr h⟩, ?_, ?_⟩
    · intro m' x' g' hh hdd
      by_cases e : m' = m
      · subst e; simp [MState.hon, MState.dig] at hh hdd; subst hh; subst hdd; exact hd
      · dsimp only at hh hdd; rw [hmo m' e] at hh hdd; exact hI.dig m' x' g' hh hdd
    · intro m' r' hu
      by_cases e : m' = m
      · subst e; simp at hu
      · dsimp only at hu; rw [hmo m' e] at hu; exact hI.untouched m' r' hu
    · intro m' x' g' k' h
      by_cases e : m' = m
      · subst e; simp at h
      · dsimp only at h; rw [hmo m' e] at h; exact hI.early m' x' g' k' h
    · intro m' hu
      by_cases e : m' = m
      · subst e; dsimp only; rw [Function.update_self, ← hI.hon m' (by rw [hm]; simp), hm]; rfl
      · dsimp only at hu ⊢; rw [hmo m' e] at hu ⊢; exact hI.hon m' hu
    · intro m' x' g' h
      by_cases e : m' = m
      · subst e; dsimp only at h; rw [Function.update_self] at h
        rcases h with h | ⟨k', h⟩
        · cases h
        · cases h; simp
      · dsimp only at h; rw [hmo m' e] at h; simp; exact Or.inr (hI.sd m' x' g' h)
    · intro m' x' h
      by_cases e : m' = m
      · subst e; exfalso; obtain ⟨g', h⟩ := h; rw [hm] at h; rcases h with h | ⟨k, h⟩ <;> cases h
      · unfold IsSignedAt at h ⊢; dsimp only; rwa [hmo m' e]
    · intro m' x' h
      by_cases e : m' = m
      · subst e; right; obtain ⟨g', h⟩ := h; dsimp only at h; rw [Function.update_self] at h
        rcases h with h | ⟨k', h⟩
        · cases h
        · cases h; exact ⟨rfl, by simp [MState.hon]⟩
      · left; unfold IsSignedAt at h ⊢; dsimp only at h; rwa [hmo m' e] at h
    · intro x' g' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨g, Or.inr ⟨k, by simp⟩⟩, by simp⟩
  | signedFresh x g =>
    have hd := hI.dig m x g (by rw [hm]; rfl) (by rw [hm]; rfl)
    refine ⟨by simp [MState.hon, hd], hI, Grow.refl c, fun _ _ h => Or.inl h, fun x' g' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨g, Or.inl hm⟩, hI.sd m x g (Or.inl hm)⟩
  | signedEarly x g k =>
    have hd := hI.dig m x g (by rw [hm]; rfl) (by rw [hm]; rfl)
    refine ⟨by simp [MState.hon, hd], hI, Grow.refl c, fun _ _ h => Or.inl h, fun x' g' h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨g, Or.inr ⟨k, hm⟩⟩, hI.sd m x g (Or.inr ⟨k, hm⟩)⟩


end ShrincsGolfCandidate.M167_2832.SecR97Eager
