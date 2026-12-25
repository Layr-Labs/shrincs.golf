-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Walk
import ShrincsGolfCandidate.Match.J4Bill
set_option debug.skipKernelTC true

/-! Table coupling for a private seed type. The lookup functions and the monotonicity relations are those of S2795.Eager. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D R : Type} [DecidableEq G] [DecidableEq Msg]
/-- The overlay of the known part of `c` on the tables. -/
noncomputable def ext (c : Core G Msg D) (t : Tabs G Msg D R) (p : G × Msg) : Option D := by
  classical
  exact if IsHon c p then some ((t.T p).getD (t.Gd p)) else
    match c.cache p with
    | some a => a
    | none => t.T p

def etouch (P : Prm G D R) (m : Msg) (r0t : Msg → R) (V : G × Msg → Option D) (c : Core G Msg D) :
    Core G Msg D :=
  match c.mst m with
  | .untouched => walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache)
  | _ => c

theorem ewalk_congr (P : Prm G D R) (m : Msg) (r0 : R) {V V' : G × Msg → Option D} :
    ∀ (n i : Nat) (cache : G × Msg → Option (Option D)),
      (∀ r, cache (r, m) = none → V (r, m) = V' (r, m)) →
      ewalk P m r0 V n i cache = ewalk P m r0 V' n i cache := by
  intro n
  induction n with
  | zero => intro i cache _; rfl
  | succ n ih =>
    intro i cache h
    simp only [ewalk]
    cases hc : cache (P.line r0 i, m) with
    | some _ => exact ih (i + 1) cache h
    | none =>
      rw [h _ hc]
      cases V' (P.line r0 i, m) with
      | some _ => rfl
      | none =>
        refine ih (i + 1) _ fun r hr => h r ?_
        by_cases e : (r, m) = (P.line r0 i, m)
        · rw [e]; exact hc
        · rwa [Function.update_of_ne e] at hr

/-- Walk caches only grow, and only at `(·, m)`. -/
theorem ewalk_cache (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
    ∀ (n i : Nat) (cache : G × Msg → Option (Option D)) (p : G × Msg),
      cache p ≠ none → (ewalk P m r0 V n i cache).2 p = cache p := by
  intro n
  induction n with
  | zero => intro i cache p _; rfl
  | succ n ih =>
    intro i cache p hp
    simp only [ewalk]
    cases hc : cache (P.line r0 i, m) with
    | some _ => exact ih (i + 1) cache p hp
    | none =>
      cases V (P.line r0 i, m) with
      | some _ => rfl
      | none =>
        have hne : p ≠ (P.line r0 i, m) := fun e => hp (e ▸ hc)
        rw [ih (i + 1) _ p (by rwa [Function.update_of_ne hne]), Function.update_of_ne hne]

theorem ewalk_cache_other (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
    ∀ (n i : Nat) (cache : G × Msg → Option (Option D)) (p : G × Msg),
      p.2 ≠ m → (ewalk P m r0 V n i cache).2 p = cache p := by
  intro n
  induction n with
  | zero => intro i cache p _; rfl
  | succ n ih =>
    intro i cache p hp
    simp only [ewalk]
    cases hc : cache (P.line r0 i, m) with
    | some _ => exact ih (i + 1) cache p hp
    | none =>
      cases V (P.line r0 i, m) with
      | some _ => rfl
      | none =>
        have hne : p ≠ (P.line r0 i, m) := fun e => hp (by rw [e])
        rw [ih (i + 1) _ p hp, Function.update_of_ne hne]

/-- An accepted walk point is uncached in the walk's cache. -/
theorem ewalk_some_uncached (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
    ∀ (n i : Nat) (cache : G × Msg → Option (Option D)) (x : G),
      (ewalk P m r0 V n i cache).1 = some x → (ewalk P m r0 V n i cache).2 (x, m) = none := by
  intro n
  induction n with
  | zero => intro i cache x h; simp [ewalk] at h
  | succ n ih =>
    intro i cache x h
    simp only [ewalk] at h ⊢
    cases hc : cache (P.line r0 i, m) with
    | some _ => rw [hc] at h; exact ih (i + 1) cache x h
    | none =>
      rw [hc] at h
      cases hv : V (P.line r0 i, m) with
      | some _ =>
        rw [hv] at h; simp only [Option.some.injEq] at h; subst h; exact hc
      | none => rw [hv] at h; exact ih (i + 1) _ x h

theorem etouch_mono (P : Prm G D R) (m : Msg) (r0t : Msg → R) (V : G × Msg → Option D) (c : Core G Msg D) :
    Mono c (etouch P m r0t V c) := by
  unfold etouch
  cases hm : c.mst m with
  | untouched =>
    dsimp only
    set w := ewalk P m (r0t m) V P.T 0 c.cache with hw
    have hcache : ∀ p, w.2 p = none → c.cache p = none := by
      intro p hp
      by_contra hne
      rw [hw, ewalk_cache P m (r0t m) V P.T 0 c.cache p hne] at hp
      exact hne hp
    refine ⟨fun m' h => ?_, fun p h => ?_⟩
    · by_cases e : m' = m
      · subst e; exact hm
      · simpa [walkCore, Function.update_of_ne e] using h
    · rcases h with h | ⟨hc, hh⟩
      · by_cases e : p.2 = m
        · right
          refine ⟨?_, ?_⟩
          · have h' : (match w.1 with | none => (MState.noHon : MState G D) | some x => MState.hidden x) = MState.hidden p.1 := by
              simp only [walkCore, e, Function.update_self] at h; cases hw1 : w.1 <;> rw [hw1] at h <;> exact h
            cases hw1 : w.1 with
            | none => rw [hw1] at h'; cases h'
            | some x =>
              rw [hw1] at h'
              cases h'
              have := ewalk_some_uncached P m (r0t m) V P.T 0 c.cache p.1 hw1
              exact hcache p (by rw [show p = (p.1, m) from Prod.ext rfl e]; exact this)
          · unfold IsHon; rw [e, hm]; simp [MState.hon]
        · left; simpa [walkCore, Function.update_of_ne e] using h
      · refine Or.inr ⟨hcache p hc, fun hh1 => hh ?_⟩
        unfold IsHon at hh1 ⊢
        by_cases e : p.2 = m
        · rw [e, hm] at hh1; simp [MState.hon] at hh1
        · simpa [walkCore, Function.update_of_ne e] using hh1
  | noHon => exact Mono.refl c
  | hidden x => exact Mono.refl c
  | earlyHit x g k => exact Mono.refl c
  | signedFresh x g => exact Mono.refl c
  | signedEarly x g k => exact Mono.refl c

theorem etouch_congr (P : Prm G D R) (m : Msg) {r0 r0' : Msg → R} {V V' : G × Msg → Option D} (c : Core G Msg D)
    (h0 : ∀ m', c.mst m' = .untouched → r0 m' = r0' m') (hV : ∀ p, Rel c p → V p = V' p) :
    etouch P m r0 V c = etouch P m r0' V' c := by
  unfold etouch
  cases hm : c.mst m with
  | untouched =>
    dsimp only
    rw [h0 m hm, ewalk_congr P m (r0' m) P.T 0 c.cache (fun r hr => hV _ (Or.inr ⟨hr, ?_⟩))]
    unfold IsHon; simp [hm, MState.hon]
  | _ => rfl

theorem ext_apply_hon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D R) (h : IsHon c p) :
    ext c t p = some ((t.T p).getD (t.Gd p)) := by
  unfold ext; rw [if_pos h]

theorem ext_apply_nhon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D R) (h : ¬ IsHon c p) :
    ext c t p = (match c.cache p with | some a => a | none => t.T p) := by
  unfold ext; rw [if_neg h]

/-- `ext` reads the core only through honest points and the cache. -/
theorem ext_congr_core {c c' : Core G Msg D} (t : Tabs G Msg D R) (hh : ∀ m, (c'.mst m).hon = (c.mst m).hon)
    (hc : c'.cache = c.cache) : ext c' t = ext c t := by
  funext q
  have hiff : IsHon c' q ↔ IsHon c q := by unfold IsHon; rw [hh]
  by_cases h : IsHon c q
  · rw [ext_apply_hon t h, ext_apply_hon t (hiff.mpr h)]
  · rw [ext_apply_nhon t h, ext_apply_nhon t (fun h' => h (hiff.mp h')), hc]

theorem ext_updT {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D R) (a : Option D) (hh : ¬ IsHon c p)
    (hc : c.cache p = none) :
    ext c { t with T := Function.update t.T p a } = Function.update (ext c t) p a := by
  funext q
  by_cases e : q = p
  · subst e; rw [ext_apply_nhon _ hh, hc]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h, ext_apply_hon _ h]; simp [Function.update_of_ne e]
    · rw [ext_apply_nhon _ h, ext_apply_nhon _ h]; simp [Function.update_of_ne e]

theorem ext_updTG {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D R) (a : Option D) (w : D) (hh : IsHon c p) :
    ext c { t with T := Function.update t.T p a, Gd := Function.update t.Gd p w } =
      Function.update (ext c t) p (some (a.getD w)) := by
  funext q
  by_cases e : q = p
  · subst e; rw [ext_apply_hon _ hh]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h, ext_apply_hon _ h]; simp [Function.update_of_ne e]
    · rw [ext_apply_nhon _ h, ext_apply_nhon _ h]; simp [Function.update_of_ne e]

theorem ext_cache_upd {c c' : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D R) (a : Option D) (hh : ¬ IsHon c p)
    (hm : c'.mst = c.mst) (hc : c'.cache = Function.update c.cache p (some a)) :
    ext c' t = Function.update (ext c t) p a := by
  have hiff : ∀ q, IsHon c' q ↔ IsHon c q := fun q => by unfold IsHon; rw [hm]
  funext q
  by_cases e : q = p
  · subst e; rw [ext_apply_nhon _ (fun h' => hh ((hiff _).mp h')), hc]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h, ext_apply_hon _ ((hiff _).mpr h)]
    · rw [ext_apply_nhon _ h, ext_apply_nhon _ (fun h' => h ((hiff _).mp h')), hc, Function.update_of_ne e]

/-- **Honest-point absorb.** At an honest point the overlay holds a fresh `dist` draw. -/
theorem hon_absorb {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) {c : Core G Msg D}
    {p : G × Msg} (hh : IsHon c p) {γ : Type} (K : (Msg → R) → (G × Msg → Option D) → ProbComp γ) :
    𝒮[S >>= fun t => K t.r0 (ext c t)] =
      𝒮[P.dist >>= fun g => S >>= fun t => K t.r0 (Function.update (ext c t) p (some g))] := by
  rw [← hS.T p]
  trans 𝒮[accDist P >>= fun a => P.dist >>= fun w => S >>= fun t =>
      K t.r0 (Function.update (ext c t) p (some (a.getD w)))]
  · apply evalSPMF_bind_congr'; intro a
    rw [← hS.Gd p]
    apply evalSPMF_bind_congr'; intro w
    apply evalSPMF_bind_congr'; intro t
    show 𝒮[K t.r0 (ext c { { t with Gd := Function.update t.Gd p w } with T := Function.update t.T p a })] = _
    have : ({ { t with Gd := Function.update t.Gd p w } with T := Function.update t.T p a } : Tabs G Msg D R) =
        { t with T := Function.update t.T p a, Gd := Function.update t.Gd p w } := rfl
    rw [this, ext_updTG t a w hh]
  · exact S2795.Eager.getD_law (lookupParams P) (fun g => S >>= fun t => K t.r0 (Function.update (ext c t) p (some g)))

/-- **Fresh-point absorb.** At an uncached non-honest point the overlay holds a fresh `accDist` draw. -/
theorem fresh_absorb {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) {c : Core G Msg D}
    {p : G × Msg} (hh : ¬ IsHon c p) (hc : c.cache p = none) {γ : Type}
    (K : (Msg → R) → (G × Msg → Option D) → ProbComp γ) :
    𝒮[S >>= fun t => K t.r0 (ext c t)] =
      𝒮[accDist P >>= fun a => S >>= fun t => K t.r0 (Function.update (ext c t) p a)] := by
  rw [← hS.T p]
  apply evalSPMF_bind_congr'; intro a
  apply evalSPMF_bind_congr'; intro t
  show 𝒮[K t.r0 (ext c { t with T := Function.update t.T p a })] = _
  rw [ext_updT t a hh hc]

/-! ### 5. Lazy steps on empty streams, and the one-step couplings -/

/-- Finish an `H_msg` query on empty streams (an early hit draws a fresh digest). -/
def lfin (P : Prm G D R) (m : Msg) : HqPre G Msg D → ProbComp (Option D × Core G Msg D)
  | .fin a c => pure (a, c)
  | .early x c => P.dist >>= fun g => pure (some g, earlyUpd m x g c)

/-- Finish a signing query on empty streams (a fresh signature draws a fresh digest). -/
def sfin (P : Prm G D R) (m : Msg) : SgPre G Msg D → ProbComp (Option (G × D) × Core G Msg D)
  | .fin a c => pure (a, c)
  | .fresh x c => P.dist >>= fun g => pure (some (x, g), freshUpd m x g c)

theorem hqStep_nil (P : Prm G D R) (r : G) (m : Msg) (c : Core G Msg D) :
    hqStep P r m ⟨c, [], []⟩ = (hqPre P r m c >>= lfin P m) >>= fun p => pure (p.1, ⟨p.2, [], []⟩) := by
  unfold hqStep
  simp only [bind_assoc]
  congr 1; funext pre
  cases pre <;> simp [lfin, popOr]

theorem signStep_nil (P : Prm G D R) (m : Msg) (c : Core G Msg D) :
    signStep P m ⟨c, [], []⟩ = (sgPre P m c >>= sfin P m) >>= fun p => pure (p.1, ⟨p.2, [], []⟩) := by
  unfold signStep
  simp only [bind_assoc]
  congr 1; funext pre
  cases pre <;> simp [sfin, popOr]

/-- A step continuation that reads `r0t` only at untouched messages and `V` only at relevant points. -/
def Congr {X γ : Type} (core : X → Core G Msg D) (Ψ : X → (Msg → R) → (G × Msg → Option D) → ProbComp γ) : Prop :=
  ∀ x (r0 r0' : Msg → R) (V V' : G × Msg → Option D),
    (∀ m', (core x).mst m' = .untouched → r0 m' = r0' m') → (∀ q, Rel (core x) q → V q = V' q) →
      Ψ x r0 V = Ψ x r0' V'

theorem hqLookup_eq_fresh (P : Prm G D R) (r : G) (m : Msg) (c : Core G Msg D) (hh : ¬ IsHon c (r, m)) :
    hqLookup P r m c = hqLookup.hqFresh P r m c := by
  unfold IsHon at hh
  unfold hqLookup
  cases hm : c.mst m with
  | hidden x => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | earlyHit x g k => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | signedFresh x g => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | signedEarly x g k => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | untouched => rfl
  | noHon => rfl

theorem fresh_step {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) (r : G) (m : Msg)
    (c : Core G Msg D) (hh : ¬ IsHon c (r, m)) {γ : Type}
    (Ψ : Option D × Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp γ) :
    𝒮[(hqLookup.hqFresh P r m c >>= lfin P m) >>= fun p => S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (ehqFresh (ext c t) r m c) t.r0 (ext c t)] := by
  cases hc : c.cache (r, m) with
  | some a =>
    have h1 : hqLookup.hqFresh P r m c = pure (.fin a c) := by unfold hqLookup.hqFresh; rw [hc]
    have h2 : ∀ V : G × Msg → Option D, ehqFresh V r m c = (a, c) := by intro V; unfold ehqFresh; rw [hc]
    simp only [h1, h2, pure_bind, lfin]
  | none =>
    have hext : ∀ v (t : Tabs G Msg D R), ext (freshCore r m c v) t = Function.update (ext c t) (r, m) v := by
      intro v t; cases v <;> exact ext_cache_upd t _ hh rfl rfl
    have hL : hqLookup.hqFresh P r m c >>= lfin P m =
        accDist P >>= fun v => pure (v, freshCore r m c v) := by
      unfold hqLookup.hqFresh accDist; rw [hc]
      simp only [bind_assoc]
      congr 1; funext b
      cases b <;> simp [lfin, freshCore]
    rw [hL]
    refine Eq.trans ?_ (fresh_absorb hS hh hc (fun r0 V => Ψ (ehqFresh V r m c) r0 V)).symm
    simp only [bind_assoc, pure_bind, ehqFresh_upd _ r m c hc, hext]

theorem lookup_step {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) (r : G) (m : Msg)
    (c : Core G Msg D) {γ : Type}
    (Ψ : Option D × Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp γ) (hΨ : Congr Prod.snd Ψ) :
    𝒮[(hqLookup P r m c >>= lfin P m) >>= fun p => S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (ehqLookup (ext c t) r m c) t.r0 (ext c t)] := by
  by_cases hh : IsHon c (r, m)
  · have hh' := hh
    unfold IsHon at hh'
    cases hm : c.mst m with
    | untouched => rw [hm] at hh'; simp [MState.hon] at hh'
    | noHon => rw [hm] at hh'; simp [MState.hon] at hh'
    | earlyHit x g k =>
      rw [hm] at hh'; simp only [MState.hon, Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c = pure (.fin (some g) c) := by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg → Option D, ehqLookup V x m c = (some g, c) := by intro V; unfold ehqLookup; simp [hm]
      simp only [h1, h2, pure_bind, lfin]
    | signedFresh x g =>
      rw [hm] at hh'; simp only [MState.hon, Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c = pure (.fin (some g) c) := by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg → Option D, ehqLookup V x m c = (some g, c) := by intro V; unfold ehqLookup; simp [hm]
      simp only [h1, h2, pure_bind, lfin]
    | signedEarly x g k =>
      rw [hm] at hh'; simp only [MState.hon, Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c = pure (.fin (some g) c) := by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg → Option D, ehqLookup V x m c = (some g, c) := by intro V; unfold ehqLookup; simp [hm]
      simp only [h1, h2, pure_bind, lfin]
    | hidden x =>
      rw [hm] at hh'; simp only [MState.hon, Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c = pure (.early x c) := by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg → Option D, ehqLookup V x m c =
          (match V (x, m) with | some g => (some g, earlyUpd m x g c) | none => (none, c)) := by
        intro V; unfold ehqLookup; simp [hm]; cases V (x,m) <;> rfl
      have hext : ∀ g (t : Tabs G Msg D R), ext (earlyUpd m x g c) t = ext c t := by
        intro g t
        refine ext_congr_core t (fun m' => ?_) rfl
        by_cases e : m' = m
        · subst e; simp [earlyUpd, hm, MState.hon]
        · simp [earlyUpd, Function.update_of_ne e]
      simp only [h1, h2, pure_bind, lfin, bind_assoc]
      refine Eq.trans ?_ (hon_absorb hS hh (fun r0 V => Ψ (match V (x, m) with
            | some g => (some g, earlyUpd m x g c) | none => (none, c)) r0 V)).symm
      apply evalSPMF_bind_congr'; intro g
      apply evalSPMF_bind_congr'; intro t
      simp only [Function.update_self, hext]
      rw [hΨ (some g, earlyUpd m x g c) t.r0 t.r0 (ext c t) (Function.update (ext c t) (x, m) (some g))
        (fun _ _ => rfl) (fun q hq => ?_)]
      have hne : q ≠ (x, m) := by
        rintro rfl
        rcases hq with hq | ⟨_, hq⟩
        · simp [earlyUpd] at hq
        · exact hq (by unfold IsHon; simp [earlyUpd, MState.hon])
      rw [Function.update_of_ne hne]
  · rw [hqLookup_eq_fresh P r m c hh]
    simp only [ehqLookup_eq_fresh _ r m c hh]
    exact fresh_step hS r m c hh Ψ

theorem upd_ext_walk {c : Core G Msg D} {m : Msg} (hm : c.mst m = .untouched) (x : G)
    (κ : G × Msg → Option (Option D)) (t : Tabs G Msg D R) (a : Option D) :
    Function.update (ext (walkCore c m (some x, κ)) t) (x, m) a =
      Function.update (ext { c with cache := κ } t) (x, m) a := by
  funext q
  by_cases e : q = (x, m)
  · subst e; simp
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    have hiff : IsHon (walkCore c m (some x, κ)) q ↔ IsHon { c with cache := κ } q := by
      unfold IsHon
      by_cases hq : q.2 = m
      · have hx : q.1 ≠ x := fun h1 => e (Prod.ext h1 hq)
        simp [walkCore, hq, hm, MState.hon, Ne.symm hx]
      · simp [walkCore, Function.update_of_ne hq]
    by_cases h : IsHon { c with cache := κ } q
    · rw [ext_apply_hon t h, ext_apply_hon t (hiff.mpr h)]
    · rw [ext_apply_nhon t h, ext_apply_nhon t (fun h' => h (hiff.mp h'))]; rfl

theorem ewalk_succ_upd (P : Prm G D R) (m : Msg) (v : R) (V : G × Msg → Option D) (n i : Nat)
    (κ : G × Msg → Option (Option D)) (hκ : κ (P.line v i, m) = none) (a : Option D) :
    ewalk P m v (Function.update V (P.line v i, m) a) (n + 1) i κ =
      match a with
      | some _ => (some (P.line v i), κ)
      | none => ewalk P m v (Function.update V (P.line v i, m) a) n (i + 1)
          (Function.update κ (P.line v i, m) (some none)) := by
  cases a <;> simp only [ewalk, hκ, Function.update_self]

theorem walk_step {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    (hm : c.mst m = .untouched) (v : R) {γ : Type}
    (Φ : Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp γ) :
    ∀ (n i : Nat) (κ : G × Msg → Option (Option D)),
      𝒮[walk P m v n i κ >>= fun w => S >>= fun t => Φ (walkCore c m w) t.r0 (ext (walkCore c m w) t)] =
        𝒮[S >>= fun t => Φ (walkCore c m (ewalk P m v (ext { c with cache := κ } t) n i κ)) t.r0
          (ext { c with cache := κ } t)] := by
  intro n
  induction n with
  | zero =>
    intro i κ
    simp only [walk, ewalk, pure_bind]
    apply evalSPMF_bind_congr'; intro t
    rw [show ext (walkCore c m (none, κ)) t = ext { c with cache := κ } t from
      ext_congr_core t (fun m' => ?_) rfl]
    by_cases e : m' = m
    · subst e; simp [walkCore, hm, MState.hon]
    · simp [walkCore, Function.update_of_ne e]
  | succ n ih =>
    intro i κ
    cases hκ : κ (P.line v i, m) with
    | some _ => simp only [walk, ewalk, hκ]; exact ih (i + 1) κ
    | none =>
      have hnh : ¬ IsHon { c with cache := κ } (P.line v i, m) := by unfold IsHon; simp [hm, MState.hon]
      refine Eq.trans ?_ (fresh_absorb hS hnh hκ (fun r0 V =>
        Φ (walkCore c m (ewalk P m v V (n + 1) i κ)) r0 V)).symm
      simp only [ewalk_succ_upd P m v _ n i κ hκ]
      simp only [walk, hκ]
      unfold accDist
      simp only [bind_assoc]
      apply evalSPMF_bind_congr'; intro b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        rw [ih (i + 1) _]
        apply evalSPMF_bind_congr'; intro t
        rw [ext_cache_upd (c := { c with cache := κ })
          (c' := { c with cache := Function.update κ (P.line v i, m) (some none) }) t none hnh rfl rfl]
      · simp only [↓reduceIte, pure_bind, bind_assoc]
        have hhx : IsHon (walkCore c m (some (P.line v i), κ)) (P.line v i, m) := by
          unfold IsHon; simp [walkCore, MState.hon]
        refine Eq.trans (hon_absorb hS hhx (fun r0 V => Φ (walkCore c m (some (P.line v i), κ)) r0 V)) ?_
        apply evalSPMF_bind_congr'; intro g
        apply evalSPMF_bind_congr'; intro t
        rw [upd_ext_walk hm]

theorem touch_step {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    {γ : Type} (Φ : Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp γ) (hΦ : Congr id Φ) :
    𝒮[touch P m c >>= fun c1 => S >>= fun t => Φ c1 t.r0 (ext c1 t)] =
      𝒮[S >>= fun t => Φ (etouch P m t.r0 (ext c t) c) t.r0 (ext c t)] := by
  cases hm : c.mst m with
  | untouched =>
    have h1 : touch P m c = P.r0Dist >>= fun r0 => walk P m r0 P.T 0 c.cache >>= fun w =>
        pure (walkCore c m w) := by unfold touch; rw [hm]; rfl
    have h2 : ∀ (r0t : Msg → R) V, etouch P m r0t V c = walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache) := by
      intro r0t V; unfold etouch; rw [hm]
    simp only [h1, h2, bind_assoc, pure_bind]
    refine Eq.trans ?_ (hS.r0 m γ (fun t =>
      Φ (walkCore c m (ewalk P m (t.r0 m) (ext c t) P.T 0 c.cache)) t.r0 (ext c t)))
    apply evalSPMF_bind_congr'; intro v
    refine (walk_step hS m c hm v Φ P.T 0 c.cache).trans ?_
    apply evalSPMF_bind_congr'; intro t
    simp only [Function.update_self]
    refine congrArg _ (hΦ _ _ _ _ _ (fun m' hu => ?_) (fun _ _ => rfl))
    have hne : m' ≠ m := by
      rintro rfl
      revert hu
      simp only [id, walkCore, Function.update_self]
      split <;> simp
    simp [Function.update_of_ne hne]
  | _ =>
    have h1 : touch P m c = pure c := by unfold touch; rw [hm]
    have h2 : ∀ (r0t : Msg → R) V, etouch P m r0t V c = c := by intro r0t V; unfold etouch; rw [hm]
    simp only [h1, h2, pure_bind]

theorem sign_step {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    {γ : Type} (Ψ : Option (G × D) × Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp γ)
    (hΨ : Congr Prod.snd Ψ) :
    𝒮[sfin P m (signLookup m c) >>= fun p => S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (esignLookup (ext c t) m c) t.r0 (ext c t)] := by
  cases hm : c.mst m with
  | hidden x =>
    have h1 : signLookup m c = .fresh x c := by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c =
        (match V (x, m) with | some g => (some (x, g), freshUpd m x g c) | none => (none, c)) := by
      intro V; unfold esignLookup; simp only [hm]; cases V (x,m) <;> rfl
    have hext : ∀ g (t : Tabs G Msg D R), ext (freshUpd m x g c) t = ext c t := by
      intro g t
      refine ext_congr_core t (fun m' => ?_) rfl
      by_cases e : m' = m
      · subst e; simp [freshUpd, hm, MState.hon]
      · simp [freshUpd, Function.update_of_ne e]
    have hh : IsHon c (x, m) := by unfold IsHon; simp [hm, MState.hon]
    simp only [h1, h2, sfin, bind_assoc, pure_bind]
    refine Eq.trans ?_ (hon_absorb hS hh (fun r0 V => Ψ (match V (x, m) with
      | some g => (some (x, g), freshUpd m x g c) | none => (none, c)) r0 V)).symm
    apply evalSPMF_bind_congr'; intro g
    apply evalSPMF_bind_congr'; intro t
    simp only [Function.update_self, hext]
    rw [hΨ (some (x, g), freshUpd m x g c) t.r0 t.r0 (ext c t) (Function.update (ext c t) (x, m) (some g))
      (fun _ _ => rfl) (fun q hq => ?_)]
    have hne : q ≠ (x, m) := by
      rintro rfl
      rcases hq with hq | ⟨_, hq⟩
      · simp [freshUpd] at hq
      · exact hq (by unfold IsHon; simp [freshUpd, MState.hon])
    rw [Function.update_of_ne hne]
  | earlyHit x g k =>
    have h1 : signLookup m c = .fin (some (x, g))
        { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd } := by
      unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c = (some (x, g),
        { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd }) := by
      intro V; unfold esignLookup; rw [hm]
    have hext : ∀ t : Tabs G Msg D R, ext { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd } t =
        ext c t := by
      intro t
      refine ext_congr_core t (fun m' => ?_) rfl
      by_cases e : m' = m
      · subst e; simp [hm, MState.hon]
      · simp [Function.update_of_ne e]
    simp only [h1, h2, sfin, pure_bind, hext]
  | untouched =>
    have h1 : signLookup m c = .fin none c := by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c = (none, c) := by intro V; unfold esignLookup; rw [hm]
    simp only [h1, h2, sfin, pure_bind]
  | noHon =>
    have h1 : signLookup m c = .fin none c := by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c = (none, c) := by intro V; unfold esignLookup; rw [hm]
    simp only [h1, h2, sfin, pure_bind]
  | signedFresh x g =>
    have h1 : signLookup m c = .fin (some (x, g)) c := by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c = (some (x, g), c) := by
      intro V; unfold esignLookup; rw [hm]
    simp only [h1, h2, sfin, pure_bind]
  | signedEarly x g k =>
    have h1 : signLookup m c = .fin (some (x, g)) c := by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c = (some (x, g), c) := by
      intro V; unfold esignLookup; rw [hm]
    simp only [h1, h2, sfin, pure_bind]


theorem etouch_setOB (P : Prm G D R) (m : Msg) (r0t : Msg → R) (V : G × Msg → Option D) (c : Core G Msg D) (b : Bool) :
    etouch P m r0t V { c with otherBad := b } = { etouch P m r0t V c with otherBad := b } := by
  unfold etouch walkCore
  cases c.mst m <;> rfl

/-! ### 8. Table invariants of the eager run (answers are table lookups) -/

/-- Invariants of a core reached by the eager run on overlay `V` from the empty core. -/
structure TInv (P : Prm G D R) (r0t : Msg → R) (V : G × Msg → Option D) (c : Core G Msg D) : Prop where
  cache : ∀ p a, c.cache p = some a → a = V p
  dig : ∀ m x g, (c.mst m).hon = some x → (c.mst m).dig = some g → V (x, m) = some g
  untouched : ∀ m r, c.mst m = .untouched → c.cache (r, m) = none
  tagged : ∀ p g, c.cache p = some (some g) → (p.1, p.2, g) ∈ c.tag3
  early : ∀ m x g k, c.mst m = .earlyHit x g k → (x, m, g) ∈ c.early
  hon : ∀ m, c.mst m ≠ .untouched → (c.mst m).hon = (ewalk P m (r0t m) V P.T 0 (fun _ => none)).1
  sd : ∀ m x g, (c.mst m = .signedFresh x g ∨ ∃ k, c.mst m = .signedEarly x g k) → g ∈ c.sd

theorem tinv_empty (P : Prm G D R) (r0t : Msg → R) (V : G × Msg → Option D) :
    TInv P r0t V (emptyCore : Core G Msg D) where
  cache := fun _ _ h => by simp [emptyCore] at h
  dig := fun _ _ _ h _ => by simp [emptyCore, MState.hon] at h
  untouched := fun _ _ _ => rfl
  tagged := fun _ _ h => by simp [emptyCore] at h
  early := fun _ _ _ _ h => by simp [emptyCore] at h
  hon := fun _ h => absurd rfl h
  sd := fun _ _ _ h => by rcases h with h | ⟨_, h⟩ <;> simp [emptyCore] at h

theorem ext_empty (t : Tabs G Msg D R) : ext (emptyCore : Core G Msg D) t = t.T := by
  funext p
  have h : ¬ IsHon (emptyCore : Core G Msg D) p := by unfold IsHon; simp [emptyCore, MState.hon]
  rw [ext_apply_nhon t h]; rfl

/-- The walk ignores cache entries of other messages, and a cache with no `(·, m)` entry walks like the empty one. -/
theorem ewalk_fst_of_cache (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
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
theorem ewalk_cache_rej (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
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
theorem ewalk_some_acc (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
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

theorem etouch_props (P : Prm G D R) (m : Msg) (r0t : Msg → R) (V : G × Msg → Option D) (c : Core G Msg D)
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

theorem ehqFresh_props {P : Prm G D R} {r0t : Msg → R} {V : G × Msg → Option D} {c : Core G Msg D}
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

theorem ehqLookup_props {P : Prm G D R} {r0t : Msg → R} {V : G × Msg → Option D} {c : Core G Msg D}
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

theorem esignLookup_props {P : Prm G D R} {r0t : Msg → R} {V : G × Msg → Option D} {c : Core G Msg D}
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

end ShrincsGolfCandidate.S54

/-! Invariants of the blind run and the covered-tag hazard. The lookup charge depends only on the digest law. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "covL_mono" => J3.rowCovered_mono
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open R97 (Inv CoreInv coreInv_of_agree coreInv_signLookup coreInv_earlyUpd coreInv_freshUpd phi phi_earlyUpd)
variable {G Msg D R : Type} [DecidableEq G] [DecidableEq Msg]
theorem coreInv_touch (P : Prm G D R) (m : Msg) {c : Core G Msg D} (h : CoreInv c) :
    ∀ c1 ∈ support (touch P m c), CoreInv c1 := by
  intro c1 hc1
  obtain ⟨hsd, hbp, _, hearly, _, hoth, hfix, hnew⟩ := touch_support P m c c1 hc1
  by_cases hu : c.mst m = .untouched
  · apply coreInv_of_agree h hsd hbp hearly
    · intro m' hm'
      by_cases he : m' = m
      · subst he; exact absurd hu hm'
      · exact hoth m' he
    · intro m' hm'
      by_cases he : m' = m
      · subst he
        rcases hnew hu with h1 | ⟨x, h1⟩
        · right; left; exact h1
        · right; right; exact ⟨x, h1⟩
      · left; rw [hoth m' he]; exact hm'
  · rw [hfix hu]; exact h

/-- `hqStep` preserves `Inv` (for any signing budget). -/
theorem inv_hqStep (P : Prm G D R) (r : G) (m : Msg) {base0 early0 : List D} {srem : Nat}
    {s : St G Msg D} (h : Inv base0 early0 srem s) :
    ∀ p ∈ support (hqStep P r m s), Inv base0 early0 srem p.2 := by
  intro p hp
  unfold hqStep hqPre at hp
  simp only [mem_support_bind_iff] at hp
  obtain ⟨pre, hpre, hfin⟩ := hp
  obtain ⟨c1, hc1, hpre1⟩ := hpre
  have hI1 : CoreInv c1 := coreInv_touch P m h.core c1 hc1
  obtain ⟨hsd1, hbp1, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  rcases hqLookup_support P r m c1 pre hpre1 with ⟨a, c2, rfl, hsd2, hbp2, hearly2, hmst2, _⟩ |
      ⟨x, rfl, hmx⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    refine ⟨?_, ?_, h.hsrem, ?_, ?_⟩
    · exact coreInv_of_agree hI1 hsd2 hbp2 hearly2 (fun m' _ => by rw [hmst2])
        (fun m' _ => by rw [hmst2]; left; assumption)
    · simp only []; rw [hbp2, hbp1]; exact h.hbase
    · simp only []; rw [hearly2, hearly1]; exact h.hrest
    · intro k x m' g he; simp only [] at he; rw [hearly2, hearly1] at he; exact h.hval k x m' g he
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, hq, rfl⟩ := hfin
    refine ⟨coreInv_earlyUpd hI1 hmx q.1, ?_, h.hsrem, ?_, ?_⟩
    · simp only [earlyUpd]; rw [hbp1]; exact h.hbase
    · -- the early rest advances by one
      simp only [earlyUpd, List.length_append, List.length_singleton]
      rw [hearly1]
      have hr := h.hrest
      cases he : s.eRest with
      | nil =>
        rw [he] at hq
        simp only [popOr, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
        obtain ⟨g, _, rfl⟩ := hq
        rw [he] at hr
        simp only []
        rw [← List.drop_drop, ← hr]; rfl
      | cons g0 rest =>
        rw [he] at hq
        simp only [popOr, support_pure, Set.mem_singleton_iff] at hq
        subst hq
        rw [he] at hr
        simp only []
        rw [← List.drop_drop, ← hr]; rfl
    · intro k x' m' g' he hk
      simp only [earlyUpd] at he
      by_cases hkl : k < c1.early.length
      · rw [List.getElem?_append_left hkl, hearly1] at he
        exact h.hval k x' m' g' he hk
      · have hkeq : k = c1.early.length := by
          have := (List.getElem?_eq_some_iff.mp he).choose
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hkeq
        rw [List.getElem?_append_right (le_refl _)] at he
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨_, _, rfl⟩ := he
        have hr := h.hrest
        have hlen1 : c1.early.length = s.core.early.length := by rw [hearly1]
        cases he' : s.eRest with
        | nil =>
          rw [he', eq_comm, List.drop_eq_nil_iff] at hr
          omega
        | cons g0 rest =>
          rw [he'] at hq
          simp only [popOr, support_pure, Set.mem_singleton_iff] at hq
          subst hq
          rw [he'] at hr
          have := congrArg List.head? hr
          simp only [List.head?_cons, List.head?_drop] at this
          rw [hlen1]
          exact this.symm

/-- `signStep` preserves `Inv`, spending one unit of the signing budget. -/
theorem inv_signStep (P : Prm G D R) (m : Msg) {base0 early0 : List D} {srem : Nat}
    {s : St G Msg D} (h : Inv base0 early0 (srem + 1) s) :
    ∀ p ∈ support (signStep P m s), Inv base0 early0 srem p.2 := by
  intro p hp
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pre, ⟨c1, hc1, rfl⟩, hfin⟩ := hp
  have hI1 : CoreInv c1 := coreInv_touch P m h.core c1 hc1
  obtain ⟨hsd1, hbp1, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  obtain ⟨hIs, hfresh⟩ := coreInv_signLookup hI1 m
  cases hsl : signLookup m c1 with
  | fin a c2 =>
    rw [hsl] at hfin hIs
    simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    -- `fin` results only change `mst`/`sd`
    have hpart : c2.basePops = c1.basePops ∧ c2.early = c1.early := by
      unfold signLookup at hsl
      cases hm : c1.mst m <;> rw [hm] at hsl <;> cases hsl <;> exact ⟨rfl, rfl⟩
    refine ⟨hIs, ?_, by have := h.hsrem; simp only []; omega, ?_, ?_⟩
    · simp only []; rw [hpart.1, hbp1]; exact h.hbase
    · simp only []; rw [hpart.2, hearly1]; exact h.hrest
    · intro k x m' g he; simp only [] at he; rw [hpart.2, hearly1] at he; exact h.hval k x m' g he
  | fresh x c2 =>
    rw [hsl] at hfin
    obtain ⟨rfl, hmx⟩ := hfresh x c2 hsl
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, hq, rfl⟩ := hfin
    have hlen := h.hsrem
    cases hb : s.bRest with
    | nil => rw [hb] at hlen; simp at hlen
    | cons g0 rest =>
      rw [hb] at hq hlen
      simp only [popOr, support_pure, Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨coreInv_freshUpd hI1 hmx g0, ?_, ?_, ?_, ?_⟩
      · simp only [freshUpd, List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hbp1, ← hb]; exact h.hbase
      · simp only [List.length_cons] at hlen; simp only []; omega
      · simp only [freshUpd]; rw [hearly1]; exact h.hrest
      · intro k x' m' g he; simp only [freshUpd] at he; rw [hearly1] at he; exact h.hval k x' m' g he

/-- `Inv` holds (for some remaining signing budget) at every reachable end state. -/
theorem run_inv (P : Prm G D R) (base0 early0 : List D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D), Inv base0 early0 srem s →
      ∀ s' ∈ support (run P adv rem srem s), ∃ srem', Inv base0 early0 srem' s' := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s h s' hs'
    simp only [run, support_pure, Set.mem_singleton_iff] at hs'
    subst hs'; exact ⟨srem, h⟩
  | hq r m k ih =>
    intro rem srem s h s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact ⟨srem, h⟩
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨p, hp, hs'⟩ := hs'
      exact ih p.1 rem srem p.2 (inv_hqStep P r m h p hp) s' hs'
  | sign m k ih =>
    intro rem srem s h s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact ⟨srem, h⟩
    | succ rem =>
      cases srem with
      | zero =>
        simp only [run, support_pure, Set.mem_singleton_iff] at hs'
        subst hs'; exact ⟨0, h⟩
      | succ srem =>
        simp only [run, mem_support_bind_iff] at hs'
        obtain ⟨p, hp, hs'⟩ := hs'
        exact ih p.1 rem srem p.2 (inv_signStep P m h p hp) s' hs'
  | other k ih =>
    intro rem srem s h s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact ⟨srem, h⟩
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨s1, hs1, hs'⟩ := hs'
      exact ih rem srem s1 (R97.inv_otherStep (lookupParams P) h s1 hs1) s' hs'

theorem phi_touch (covered : List D → D → Prop) (C : List D) (P : Prm G D R) (m : Msg)
    (c : Core G Msg D) : ∀ c1 ∈ support (touch P m c), phi covered C c1 = phi covered C c := by
  intro c1 hc1
  obtain ⟨_, _, h3, _, h5, _⟩ := touch_support P m c c1 hc1
  unfold phi; rw [h3, h5]

/-- An `H_msg` query raises the potential by at most `Ycov C` in expectation. -/
theorem hqStep_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D R) (r : G) (m : Msg)
    (s : St G Msg D) :
    expectedValue (hqStep P r m s) (fun p => phi covered C p.2.core) ≤
      phi covered C s.core + Ycov (lookupParams P) covered C := by
  unfold hqStep hqPre
  rw [expectedValue_bind, expectedValue_bind]
  have hfin : ∀ pre : HqPre G Msg D,
      expectedValue (match pre with
        | .fin a c => pure (a, (⟨c, s.bRest, s.eRest⟩ : St G Msg D))
        | .early x c => popOr P.dist s.eRest >>= fun p =>
            pure (some p.1, (⟨earlyUpd m x p.1 c, s.bRest, p.2⟩ : St G Msg D)))
        (fun p => phi covered C p.2.core) ≤ phi covered C pre.core := by
    intro pre
    cases pre with
    | fin a c => simp [HqPre.core]
    | early x c =>
      simp only [expectedValue_bind, expectedValue_pure, phi_earlyUpd, HqPre.core]
      exact expectedValue_le_of_le _ fun _ => le_rfl
  -- Keep the dependent match on HqPre in hfin. Applying the support
  -- bound directly avoids elaborating the same continuation twice.
  refine expectedValue_le_of_support fun c1 hc1 => ?_
  refine (expectedValue_mono _ hfin).trans ?_
  have eq : hqLookup P r m c1 = R97.hqLookup (lookupParams P) r m c1 := by
    unfold hqLookup R97.hqLookup
    cases c1.mst m <;> rfl
  rw [eq, ← phi_touch covered C P m s.core c1 hc1]
  exact R97.hqLookup_phi_le covered C (lookupParams P) r m c1

/-- At most one tag is prepended. In particular an early pop cannot create a tag. -/
theorem hq_tags (P : Prm G D R) (r : G) (m : Msg) (s : St G Msg D)
    (p : Option D × St G Msg D) (hp : p ∈ support (hqStep P r m s)) :
    p.2.core.otherBad = s.core.otherBad ∧
    (p.2.core.tag3 = s.core.tag3 ∨ ∃ g, p.2.core.tag3 = (r,m,g) :: s.core.tag3) := by
  let shape (c : Core G Msg D) := c.otherBad = s.core.otherBad ∧
    (c.tag3 = s.core.tag3 ∨ ∃ g, c.tag3 = (r,m,g) :: s.core.tag3)
  change shape p.2.core
  unfold hqStep hqPre at hp
  obtain ⟨pre,hpre,hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  obtain ⟨c,hc,hl⟩ := (mem_support_bind_iff _ _ _).1 hpre
  obtain ⟨_,_,ht,_,hb,_⟩ := touch_support P m s.core c hc
  have same : shape c := ⟨hb,.inl ht⟩
  have fresh (x) (hx : x ∈ support (hqLookup.hqFresh P r m c)) : shape x.core := by
    unfold hqLookup.hqFresh at hx
    split at hx
    · simp only [support_pure,Set.mem_singleton_iff] at hx
      subst x; exact same
    · obtain ⟨b,_,h⟩ := (mem_support_bind_iff _ _ _).1 hx
      cases b with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,support_pure,Set.mem_singleton_iff] at h
        subst x; exact same
      | true =>
        simp only [↓reduceIte,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
        obtain ⟨g,_,rfl⟩ := h
        exact ⟨hb,.inr ⟨g,congrArg _ ht⟩⟩
  have hshape : shape pre.core := by
    unfold hqLookup at hl
    cases hm : c.mst m <;> rw [hm] at hl <;> dsimp only at hl <;>
      first | exact fresh pre hl | split at hl
    all_goals first | exact fresh pre hl |
      (simp only [support_pure,Set.mem_singleton_iff] at hl; subst pre; exact same)
  cases pre with
  | fin a c' =>
    simp only [support_pure,Set.mem_singleton_iff] at hp
    subst p; exact hshape
  | early x c' =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
    obtain ⟨v,_,rfl⟩ := hp; exact hshape

/-- Conditional on the entire current state and fixed cap, the fresh covered-tag hazard. -/
theorem hq_hazard (P : Prm G D R) (covered : List D → D → Prop) (C : List D)
    (r : G) (m : Msg) (s : St G Msg D) :
    Pr[fun p => tagFlag covered C s p.2 = true | hqStep P r m s] ≤ Ycov (lookupParams P) covered C := by
  classical
  let V : Core G Msg D → ℝ≥0∞ := phi covered C
  have finite : V s.core ≠ ⊤ := by
    unfold V phi
    apply ENNReal.add_ne_top.mpr
    refine ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _), ?_⟩
    induction s.core.tag3 with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,ENNReal.add_ne_top]
      exact ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _),ih⟩
  apply ENNReal.le_of_add_le_add_left finite
  rw [← ev_const (hqStep P r m s) (V s.core), SpikeJ.pr_eq_ev, ← expectedValue_add, ev_const]
  refine (expectedValue_mono_of_support (h := fun p => V p.2.core) ?_).trans (hqStep_phi_le covered C P r m s)
  intro p hp
  obtain ⟨hb,ht | ⟨g,ht⟩⟩ := hq_tags P r m s p hp
  · have hn : ¬ NewTag covered C s p.2 := by
      rintro ⟨e,he,_⟩
      rw [ht] at he; have := congrArg List.length he; simp at this
    simp [V,phi,tagFlag,hn,hb,ht]
  · have iff : NewTag covered C s p.2 ↔ covered C g := by
      constructor
      · rintro ⟨e,he,cov⟩; rw [ht] at he; cases List.cons.inj he |>.1; exact cov
      · exact fun h => ⟨_,ht,h⟩
    change phi covered C s.core + (if tagFlag covered C s p.2 then 1 else 0) ≤ phi covered C p.2.core
    simp only [phi,hb,ht,List.map_cons,List.sum_cons,tagFlag,decide_eq_true_eq,iff]
    have h : (if covered C g then (1 : ℝ≥0∞) else 0) = ind (covered C g) := rfl
    rw [h, ← add_assoc, add_right_comm, add_assoc]

theorem hq_detects_tag (P : Prm G D R) (cov : List D → D → Prop) (C : List D)
    (r : G) (m : Msg) (s : St G Msg D) (p) (hp : p ∈ support (hqStep P r m s))
    (old : ¬ HasTag cov C s.core) (new : HasTag cov C p.2.core) : tagFlag cov C s p.2 = true := by
  classical
  obtain ⟨x,hx,hc⟩ := new
  obtain ⟨_,eq | ⟨g,eq⟩⟩ := hq_tags P r m s p hp
  · exact (old ⟨x,eq ▸ hx,hc⟩).elim
  · rw [eq] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact decide_eq_true ⟨_,eq,hc⟩
    · exact (old ⟨x,hx,hc⟩).elim

theorem sign_logs (P : Prm G D R) (m : Msg) (s : St G Msg D) (p) (hp : p ∈ support (signStep P m s)) :
    p.2.core.tag3 = s.core.tag3 ∧ p.2.core.early = s.core.early := by
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  obtain ⟨pre,⟨c,hc,rfl⟩,hp⟩ := hp
  obtain ⟨_,_,ht,he,_⟩ := touch_support P m s.core c hc
  unfold signLookup at hp
  cases h : c.mst m <;> rw [h] at hp <;> dsimp only at hp <;>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  all_goals first | (subst p; exact ⟨ht,he⟩) | (obtain ⟨v,_,rfl⟩ := hp; exact ⟨ht,he⟩)

end ShrincsGolfCandidate.S54

/-! Joint price and digest law for observers that can read an independent hash table. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "covL_mono" => J3.rowCovered_mono
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2795.Eager (ehqLookup_setOB esignLookup_setOB ehqLookup_congr esignLookup_congr ehqLookup_mono esignLookup_mono)
open SpikeJ (SAdv)

abbrev Player := AdvY Salt Message S2769.PairedVerify.Item Query
abbrev CCore := Core Salt Message S2769.PairedVerify.Item
abbrev CState := St Salt Message S2769.PairedVerify.Item

variable {G Msg D Qry R : Type}
variable [DecidableEq G] [DecidableEq Msg]

/-- Joint node law of a table query. The R97 other step costs the same single step. -/
def callStep (P : Prm G D R) (s : St G Msg D) (answer : ProbComp (BitVec 256)) :=
  answer >>= fun y => otherStep P s >>= fun s' => pure (y, s')

/-- The total budget is supplied to SAdv.play. The interpreter enforces the signing budget. -/
noncomputable def tree (P : Prm G D R) (flag : St G Msg D → St G Msg D → Bool)
    (answer : Qry → ProbComp (BitVec 256)) : AdvY G Msg D Qry → ℕ → St G Msg D → SAdv
  | .done, _, _ => .done
  | .hq r m k, l, s => .node (hqStep P r m s) (fun p => flag s p.2) 0 fun p =>
      tree P flag answer (k p.1) l p.2
  | .sign _ _, 0, _ => .done
  | .sign m k, l + 1, s => .node (signStep P m s) (fun _ => false) 0 fun p =>
      tree P flag answer (k p.1) l p.2
  | .other k, l, s => .node (otherStep P s) (fun _ => false) 0 fun s' =>
      tree P flag answer k l s'
  | .call q hit g k, l, s => .node (callStep P s (answer q)) (fun p => hit p.1) g fun p =>
      tree P flag answer (k p.1) l p.2

noncomputable abbrev lazyTree (P : Prm G D R) (flag : St G Msg D → St G Msg D → Bool) :=
  tree (Qry := Qry) P flag (fun _ => $ᵗ BitVec 256)


section
variable [DecidableEq Qry]
variable (P : Prm G D R) (flag : St G Msg D → St G Msg D → Bool)

noncomputable abbrev eagerTree (t : Qry → BitVec 256) := tree P flag (fun q => pure (t q))

theorem eager_congr (A : AdvY G Msg D Qry) : ∀ S, Fresh S A →
    ∀ t t' : Qry → BitVec 256, (∀ x ∉ S, t x = t' x) →
    ∀ l s, eagerTree P flag t A l s = eagerTree P flag t' A l s := by
  induction A with
  | done => intros; rfl
  | hq r m k ih =>
    intro S h t t' eq l s
    simp only [eagerTree, tree]; congr 1; funext p
    exact ih _ S (h _) t t' eq l p.2
  | sign m k ih =>
    intro S h t t' eq l s
    cases l with
    | zero => rfl
    | succ l =>
      simp only [eagerTree, tree]; congr 1; funext p
      exact ih _ S (h _) t t' eq l p.2
  | other k ih =>
    intro S h t t' eq l s
    simp only [eagerTree, tree]; congr 1; funext s'
    exact ih S h t t' eq l s'
  | call q hit g k ih =>
    intro S h t t' eq l s
    simp only [eagerTree, tree, eq q h.1]; congr 1; funext p
    exact ih _ _ (h.2 _) t t' (fun x hx => eq x fun hs => hx (Finset.mem_insert_of_mem hs)) l p.2

/-- The extension is unrestricted off the footprint. -/
theorem eager_lazy (domain : Finset Qry) [SampleableType (domain → BitVec 256)]
    (ext : (domain → BitVec 256) → Qry → BitVec 256)
    (hin : ∀ t (q : domain), ext t q = t q)
    (hout : ∀ t t' q, q ∉ domain → ext t q = ext t' q)
    (A : AdvY G Msg D Qry) : ∀ S, Fresh S A → Inside domain A →
    ∀ l s n (F : Bool × ℝ≥0∞ → ℝ≥0∞),
      expectedValue ($ᵗ (domain → BitVec 256)) (fun t =>
        expectedValue (play (eagerTree P flag (ext t) A l s) n) F) =
      expectedValue (play (lazyTree P flag A l s) n) F := by
  induction A with
  | done =>
    intros; simp only [eagerTree, lazyTree, tree, play, expectedValue_pure, ev_const]
  | hq r m k ih =>
    intro S hf hd l s n F
    cases n with
    | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
    | succ n =>
      simp only [eagerTree, lazyTree, tree, ev_play_node]
      rw [ev_swap]; congr 1; funext p
      exact ih _ S (hf _) (hd _) l p.2 n _
  | sign m k ih =>
    intro S hf hd l s n F
    cases l with
    | zero => simp only [eagerTree, lazyTree, tree, play, expectedValue_pure, ev_const]
    | succ l =>
      cases n with
      | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
      | succ n =>
        simp only [eagerTree, lazyTree, tree, ev_play_node]
        rw [ev_swap]; congr 1; funext p
        exact ih _ S (hf _) (hd _) l p.2 n _
  | other k ih =>
    intro S hf hd l s n F
    cases n with
    | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
    | succ n =>
      simp only [eagerTree, lazyTree, tree, ev_play_node]
      rw [ev_swap]; congr 1; funext s'
      exact ih S hf hd l s' n _
  | call q hit g k ih =>
    intro S hf hd l s n F
    cases n with
    | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
    | succ n =>
      let point : domain := ⟨q, hd.1⟩
      simp only [eagerTree, lazyTree, tree, ev_play_node, callStep, expectedValue_bind, expectedValue_pure]
      let V := fun y (t : domain → BitVec 256) => expectedValue (otherStep P s) fun s' =>
        expectedValue (play (eagerTree P flag (ext t) (k y) l s') n) fun r => F (hit y || r.1, g + r.2)
      change expectedValue _ (fun t => V (ext t q) t) = _
      have atPoint : ∀ t, ext t q = t point := fun t => hin t point
      simp only [atPoint]
      have absorb := ev_congr_S (S2795.Budgets.absorb point
        (fun t => (pure (V (t point) t) : ProbComp ℝ≥0∞))) id
      simp only [expectedValue_bind, expectedValue_pure, id, Function.update_self] at absorb
      rw [← absorb]
      congr 1; funext y
      have forget : ∀ t, V y (Function.update t point y) = V y t := by
        intro t; unfold V; congr 1; funext s'
        rw [eager_congr P flag (k y) _ (hf.2 y) (ext (Function.update t point y)) (ext t) ?_ l s']
        intro x hx
        by_cases dx : x ∈ domain
        · have atX : ∀ u, ext u x = u ⟨x, dx⟩ := fun u => hin u ⟨x, dx⟩
          rw [atX, atX]
          exact Function.update_of_ne (fun eq => hx (Finset.mem_insert.2 (.inl (congrArg Subtype.val eq)))) _ _
        · exact hout _ _ x dx
      simp only [forget, V]
      rw [ev_swap]; congr 1; funext s'
      exact ih y _ (hf.2 y) (hd.2 y) l s' n _


end
/-- Eager run of an `AdvY` at fixed table `t`: returns `(finalCore, anyCallHit, sumOfPrices)`. -/
def erunY (P : Prm G D R) (r0 : Msg → R) (T : G × Msg → Option D) (t : Qry → BitVec 256) :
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
noncomputable def runY (P : Prm G D R) (t : Qry → BitVec 256) :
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

noncomputable def detGameY (P : Prm G D R) (t : Qry → BitVec 256) (A : AdvY G Msg D Qry) (Q L : ℕ) :
    ProbComp (Core G Msg D × Bool × ℝ≥0∞) :=
  runY P t A Q L (initSt [] []) >>= fun p => pure (p.1.core, p.2)

theorem erunY_zero (P : Prm G D R) (r0 : Msg → R) (T : G × Msg → Option D) (t : Qry → BitVec 256)
    (A : AdvY G Msg D Qry) (srem : ℕ) (c : Core G Msg D) :
    erunY P r0 T t A 0 srem c = (c, false, 0) := by
  cases A <;> rfl

theorem erunY_congr (P : Prm G D R) (t : Qry → BitVec 256) :
    ∀ (A : AdvY G Msg D Qry) (rem srem : ℕ) (c : Core G Msg D)
      {r0 r0' : Msg → R} {V V' : G × Msg → Option D},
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

theorem erunY_setOB (P : Prm G D R) (r0t : Msg → R) (V : G × Msg → Option D) (t : Qry → BitVec 256) :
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

/-- Forgetting `(hit, price)` from `runY` gives `run` on `toAdv t A`! -/
theorem runY_fst (P : Prm G D R) (t : Qry → BitVec 256) :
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
theorem runY_stream_law (P : Prm G D R) (t : Qry → BitVec 256) {β : Type} :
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

theorem detGameY_eq_blind (P : Prm G D R) (t : Qry → BitVec 256) (A : AdvY G Msg D Qry) (Q L N : ℕ) :
    𝒮[detGameY P t A Q L] =
      𝒮[sampleList P.dist L >>= fun b =>
          sampleList P.dist N >>= fun e =>
          runY P t A Q L (initSt b e) >>= fun p => pure (p.1.core, p.2)] :=
  (runY_stream_law P t A Q L emptyCore L N (fun z => z)).symm

private theorem congr_erunY (P : Prm G D R) (t : Qry → BitVec 256) {X β : Type}
    (core : X → Core G Msg D) (adv : X → AdvY G Msg D Qry) (rem srem : ℕ)
    (OUT : Core G Msg D × Bool × ℝ≥0∞ → β) :
    Congr core (fun x r0 V => (pure (OUT (erunY P r0 V t (adv x) rem srem (core x))) : ProbComp β)) := by
  intro x r0 r0' V V' h0 hV
  beta_reduce
  rw [erunY_congr P t (adv x) rem srem (core x) h0 hV]

/-- Eager-table equivalence for `runY` (parallel to `S2795.Eager.runO_eager`). -/
theorem runY_eager {P : Prm G D R} {S : ProbComp (Tabs G Msg D R)} (hS : Absorbs P S) (t : Qry → BitVec 256) :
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
        let Ψ : Option D × Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp β :=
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
          let Ψ : Option (G × D) × Core G Msg D → (Msg → R) → (G × Msg → Option D) → ProbComp β :=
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

theorem runY_price_eq_play (P : Prm G D R) (flag : St G Msg D → St G Msg D → Bool)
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
theorem runY_le_play (P : Prm G D R) (flag : St G Msg D → St G Msg D → Bool) (seen : Core G Msg D → Prop)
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

/-- The caller supplies an absorbing distribution over the tables. -/
theorem game_law_Y (P : Params S2769.PairedVerify.Item) {S : ProbComp (Tabs Salt Message S2769.PairedVerify.Item Seed)}
    (hS : Absorbs P S) (t : Query → BitVec 256)
    (A : Player) (Q L : ℕ) (F : CCore × Bool × ℝ≥0∞ → ℝ≥0∞)
    (hF : ∀ c b z, F ({ c with otherBad := b }, z) = F (c, z)) :
    expectedValue (detGameY P t A Q L) F =
      expectedValue S fun tabs => F (erunY P tabs.r0 tabs.T t A Q L emptyCore) := by
  have h := ev_congr_S (runY_eager hS t A Q L emptyCore F hF) id
  simp only [expectedValue_bind, expectedValue_pure, ext_empty, id] at h
  unfold detGameY
  simp only [expectedValue_bind, expectedValue_pure]
  exact h

/-- Per-tape blind bill for `runY`: splits `detBadH` into `HasTag` (absorbed into `SpikeJ.J`)
and `EarlyException` (measured on `run P (toAdv g A) n l (initSt b e)`!). -/
theorem blind_bill_Y (P : Params S2769.PairedVerify.Item) (skip : ∀ s : CState, otherStep P s = pure s) (A : Player) (g : Hash) (n l : ℕ)
    (b e : List S2769.PairedVerify.Item) (length : l ≤ b.length) :
    expectedValue (runY P g A n l (initSt b e))
        (fun p => ind (p.2.1 = true ∨ detBadH covL p.1.core) + p.2.2) ≤
      expectedValue (play (eagerTree P (tagFlag covL (b ++ e)) g A l (initSt b e)) n) SpikeJ.J +
      Pr[fun s => EarlyException covL b e s.core | run P (toAdv g A) n l (initSt b e)] := by
  classical
  let s0 : CState := initSt b e
  have hEarly : expectedValue (runY P g A n l s0) (fun p => ind (EarlyException covL b e p.1.core)) =
      Pr[fun s => EarlyException covL b e s.core | run P (toAdv g A) n l s0] := by
    rw [probEvent_eq_ev_ind, ← runY_fst P g A n l s0, expectedValue_bind]
    simp only [expectedValue_pure]
  rw [← hEarly]
  have cmp := runY_le_play P (tagFlag covL (b ++ e)) (HasTag covL (b ++ e)) skip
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

end ShrincsGolfCandidate.S54

/-! The priced player on the prime field. Noncanonical message queries are answered from an independent table and never touch a walk. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd advSeen isHonestSig)
open S2795.Eager (IsHon walkCore ehqFresh ehqLookup esignLookup Rel Mono ehqLookup_eq_fresh freshCore ehqFresh_upd const_bind IsSignedAt Grow)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

open R97 (ev_const ev_swap ev_congr_S sampleList_pop_law sampleList_length_of_mem ev_const_mul
  ind ind_le_one ind_of ind_of_not probEvent_eq_ev_ind inv_init Ycov)
local notation "covL" => J3.rowCovered
local notation "covL_mono" => J3.rowCovered_mono
local notation "cE" => S2769.Red.PkE.circuitCharge
open J3 (AdvY toAdv Fresh Inside HasTag tagFlag NewTag EarlyException hidden_observed)
open SpikeJ (play ev_play_node ev_play_stop)
open S2795.Cost (detBadH)
open S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J3 (FSpec checkFlag record_hMsg Recorded points Agrees agrees_record callT)
open J8 (priceR1 guessSumR1)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks billed)
open S2795.Budgets (extend tableDraw tableSampler)

open J8 (GoodW baseGuessR1_le_nS step_scaled lemmaSW_one)
open J8.Shared (weight weight_le weight_nil valid_nil flagged_step)
open J4 (nS_ne_top nS_le_cE cE_lt_one tapeMean survival)
open SpikeJ (J pr_split)
open R97 (ev_cat)
open J3 (real_Ycov_lt_one)

/-- The message log uses 91 bits. Only canonical field elements
are used as signature points. The spare words have independent answers. -/
def pack (x : Salt) : MRVal := BitVec.ofNat SALT_BITS x.val
def unpack (r : MRVal) : Salt := (r.toNat : Salt)
theorem pack_val (x : Salt) : (pack x).toNat = x.val :=
  Nat.mod_eq_of_lt ((salt_fits x).trans_le (by decide))
theorem unpack_pack (x : Salt) : unpack (pack x) = x := by
  rw [unpack, pack_val, ZMod.natCast_zmod_val]
theorem pack_unpack {r : MRVal} (h : r.toNat < modulus) : pack (unpack r) = r := by
  apply BitVec.eq_of_toNat_eq
  rw [pack_val, unpack, ZMod.val_natCast, Nat.mod_eq_of_lt h]
theorem pack_widen (x : Salt) : S2769.widen (pack x) = widen x := by
  apply BitVec.eq_of_toNat_eq
  rw [S2769.widen_toNat, pack_val, widen_toNat]

structure Fibers where
  dig : FibTab
  spare : Hash

section
variable (ans : Opening)
variable (w : Plant) (raw : CtrTab) (fib : Fibers) (tp : Tape)
variable (flag : DetSt → Query → BitVec 256 → Bool) (price : DetSt → Query → ℝ≥0∞)

/-- An open answer takes precedence over a previously recorded one. Only a miss reads the table. -/
noncomputable def hashY (st : DetSt) (q : Query) (next : BitVec 256 → DetSt → Player) : Player :=
  match SaltCore.hMsgFrameM q with
  | some (r, m) =>
    if r.toNat < modulus then .hq (unpack r) m fun o =>
      let y := fib.dig ((unpack r,m),o)
      next y (st.record (wordsOf w.vals w.sr raw) q y)
    else .other (next (fib.spare q) (st.record (wordsOf w.vals w.sr raw) q (fib.spare q)))
  | none => match ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
    | some a => .other (next a st)
    | none => match checkMemo st q with
      | some a => .other (next a st)
      | none => .call q (flag st q) (price st q) fun y => next y (st.record (wordsOf w.vals w.sr raw) q y)

noncomputable def playerY {α : Type} : OracleComp FSpec α → ℕ → DetSt → Player :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => hashY ans w raw fib flag price st q fun y => next y i
    | .inr m, next => .sign m fun o =>
      let a := signDone w raw st m (o.map fun y => (pack y.1, y.2))
      next a.1 i a.2

set_option maxRecDepth 8192 in
theorem playerY_valid {α : Type} (p : OracleComp FSpec α) :
    ∀ i st S domain, Recorded S st → points p ⊆ domain →
      Fresh S (playerY ans w raw fib tp flag price p i st) ∧
        Inside domain (playerY ans w raw fib tp flag price p i st) := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => intros; exact ⟨trivial,trivial⟩
  | query_bind q k ih =>
    intro i st S domain hS hD
    rcases q with (n | q) | m
    · change Finset.univ.biUnion (fun x => points (k x)) ⊆ domain at hD
      exact ih _ (i+1) st S domain hS ((Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ _)).trans hD)
    · change insert q (Finset.univ.biUnion (fun x => points (k x))) ⊆ domain at hD
      obtain ⟨hq, hrest⟩ := Finset.insert_subset_iff.mp hD
      have sub (x) : points (k x) ⊆ domain :=
        (Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ x)).trans hrest
      change Fresh S (hashY ans w raw fib flag price st q (fun y => playerY ans w raw fib tp flag price (k y) i)) ∧ Inside domain (hashY ans w raw fib flag price st q (fun y => playerY ans w raw fib tp flag price (k y) i))
      unfold hashY
      cases hd : SaltCore.hMsgFrameM q with
      | some a =>
        obtain ⟨r,m⟩ := a
        by_cases hr : r.toNat < modulus
        swap
        · simp only [if_neg hr]
          exact ih _ i _ S domain (by rw [record_hMsg _ st hd]; exact hS) (sub _)
        simp only [if_pos hr]
        have good (o : Option S2769.PairedVerify.Item) := ih (fib.dig ((unpack r,m),o)) i
          (st.record (wordsOf w.vals w.sr raw) q (fib.dig ((unpack r,m),o))) S domain (by rw [record_hMsg _ st hd]; exact hS) (sub _)
        exact ⟨fun o => (good o).1,fun o => (good o).2⟩
      | none =>
        cases ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a => exact ih a i st S domain hS (sub _)
        | none =>
          cases hm : checkMemo st q with
          | some y => exact ih y i st S domain hS (sub _)
          | none =>
            have hn := checkMemo_none hm
            have recorded (y) : Recorded (insert q S) (st.record (wordsOf w.vals w.sr raw) q y) := by
              intro x hx
              unfold DetSt.record
              rw [hd]; simp only [if_neg hn]
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact ⟨_,List.mem_cons_self ..,rfl⟩
              · obtain ⟨ch,hc,e⟩ := hS x hx
                exact ⟨ch,List.mem_cons_of_mem _ hc,e⟩
            have good (y) := ih y i _ _ domain (recorded y) (sub _)
            exact ⟨⟨fun h => hn (hS q h),fun y => (good y).1⟩,
              hq,fun y => (good y).2⟩
    · change Finset.univ.biUnion (fun x => points (k x)) ⊆ domain at hD
      let result := fun (o : Option (Salt × S2769.PairedVerify.Item)) => signDone w raw st m (o.map fun y => (pack y.1,y.2))
      have good (o) := ih (result o).1 i (result o).2 S domain (by
        intro x hx; obtain ⟨ch,hc,e⟩ := hS x hx
        exact ⟨ch,by simpa only [result, signDone_checks] using hc,e⟩)
        ((Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ _)).trans hD)
      exact ⟨fun o => (good o).1, fun o => (good o).2⟩


end

variable (ans : Opening)

noncomputable abbrev pricedPlayerR1 (B : Plant → CtrTab → List Check → Prop)
    (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab) (fib : Fibers) (tp : Tape) : Player :=
  playerY ans w raw fib tp (checkFlag w raw (B w raw)) (priceR1 w) (withVerify adv w.pk) 0 ⟨[], [], []⟩

/-- Every lazy run of `playerY` for `billed` + `priceR1` satisfies `GoodW PkE.nS h`
with weight `weight w raw st.checks`. -/
theorem playerY_goodW_R1 (w : Plant) (raw : CtrTab) (fib : Fibers) (tp : Tape)
    (P : Params S2769.PairedVerify.Item) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    {α : Type} (p : OracleComp FSpec α) :
    ∀ i (st : DetSt) l s, J8.Shared.Valid st.sd st.checks →
      GoodW PkE.nS h (weight w raw st.checks)
        (lazyTree P flagH
          (playerY ans w raw fib tp (checkFlag w raw (billed w raw)) (priceR1 w) p i st)
          l s) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i st l s hv
    exact weight_le w raw st.checks
  | query_bind q k ih =>
    intro i st l s hv
    rcases q with (a | q) | m
    · exact ih _ (i + 1) st l s hv
    · change GoodW PkE.nS h (weight w raw st.checks)
        (lazyTree P flagH
          (hashY ans w raw fib (checkFlag w raw (billed w raw)) (priceR1 w) st q
            (fun y => playerY ans w raw fib tp _ _ (k y) i)) l s)
      unfold hashY
      cases hd : SaltCore.hMsgFrameM q with
      | some rm =>
        obtain ⟨r, m⟩ := rm
        by_cases hr : r.toNat < modulus
        swap
        · simp only [if_neg hr]
          simp only [lazyTree, tree]
          refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
            fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
            exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
          · have hrec : (st.record (wordsOf w.vals w.sr raw) q (fib.spare q)).checks = st.checks := by
              rw [DetSt.record,hd]
            rw [← hrec]
            exact ih _ i _ l s' (hv.record _ q _)
        simp only [if_pos hr, lazyTree, tree]
        refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
          fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · have hE_eq : expectedValue (hqStep P (unpack r) m s)
              (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else weight w raw st.checks) =
              (expectedValue (hqStep P (unpack r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) *
              weight w raw st.checks := by
            rw [← expectedValue_mul_const]
            congr 1; funext res; cases flagH s res.2 <;> simp
          have hM_le : weight w raw st.checks ≤
              expectedValue (hqStep P (unpack r) m s)
                (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else weight w raw st.checks) +
              (PkE.nS + h) * weight w raw st.checks := by
            rw [hE_eq, ← add_mul]
            calc weight w raw st.checks = 1 * weight w raw st.checks := (one_mul _).symm
              _ = ((expectedValue (hqStep P (unpack r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) +
                    Pr[fun res => flagH s res.2 = true | hqStep P (unpack r) m s]) * weight w raw st.checks := by
                  rw [pr_split]
              _ ≤ _ := mul_le_mul' (add_le_add le_rfl (hhq (unpack r) m s)) le_rfl
          exact step_scaled (weight_le w raw st.checks) hsv hh bot_le (by rw [zero_add]) hM_le
        · have hrec : (st.record (wordsOf w.vals w.sr raw) q (fib.dig ((unpack r, m), res.1))).checks = st.checks := by
            rw [DetSt.record,hd]
          rw [← hrec]
          exact ih _ i _ l res.2 (hv.record _ q _)
      | none =>
        cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a =>
          simp only [lazyTree, tree]
          refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
            fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ih a i st l s' hv⟩
          simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
        | none =>
          cases hm : checkMemo st q with
          | some y =>
            simp only [lazyTree, tree]
            refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
              fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ih y i st l s' hv⟩
            simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
            exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
          | none =>
            simp only [lazyTree, tree]
            refine ⟨weight_le w raw st.checks, baseGuessR1_le_nS w st.checks st.sd q,
              fun res => weight w raw (st.record (wordsOf w.vals w.sr raw) q res.1).checks,
              fun res => weight_le w raw _, fun sv hsv => ?_, fun res => ih res.1 i _ l res.2 (hv.record _ q res.1)⟩
            have hcall : expectedValue (callStep P s ($ᵗ BitVec 256))
                (fun res => if checkFlag w raw (billed w raw) st q res.1 then (0 : ℝ≥0∞)
                  else weight w raw (st.record (wordsOf w.vals w.sr raw) q res.1).checks) =
                expectedValue ($ᵗ BitVec 256)
                (fun y => if checkFlag w raw (billed w raw) st q y then (0 : ℝ≥0∞)
                  else weight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
              simp only [callStep, expectedValue_bind, expectedValue_pure, ev_const]
            rw [hcall]
            exact flagged_step w raw hh hc st hv q hd hm sv hsv
    · cases l with
      | zero =>
        simp only [lazyTree]
        exact weight_le w raw st.checks
      | succ l =>
        simp only [lazyTree]
        refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
          fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
        · rw [← J8.Shared.weight_sign w raw st m (res.1.map fun y => (pack y.1, y.2))]
          exact ih _ i _ l res.2 (hv.sign w raw m _)

theorem pricedPlayerR1_goodW (w : Plant) (raw : CtrTab) (fib : Fibers) (tp : Tape)
    (P : Params S2769.PairedVerify.Item) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l : ℕ) (s : CState) :
    GoodW PkE.nS h 1 (lazyTree P flagH
      (pricedPlayerR1 ans billed adv w raw fib tp) l s) := by
  have hg := playerY_goodW_R1 ans w raw fib tp P flagH hh hc hhq (withVerify adv w.pk)
    0 ⟨[], [], []⟩ l s (valid_nil _)
  rw [weight_nil] at hg
  exact hg

/-- Lazy survival with all output hits in the hazard and the R1 guess price. -/
theorem lazy_J_le_R1 (w : Plant) (raw : CtrTab) (fib : Fibers) (tp : Tape)
    (P : Params S2769.PairedVerify.Item) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l n : ℕ) (s : CState) :
    expectedValue (play (lazyTree P flagH
      (pricedPlayerR1 ans billed adv w raw fib tp) l s) n) J ≤
      PkE.nS * (n : ℝ≥0∞) + (1 - (1 - h) ^ n) := by
  exact lemmaSW_one PkE.nS h nS_ne_top _
    (pricedPlayerR1_goodW ans w raw fib tp P flagH hh hc hhq adv l s) n

noncomputable def markedCost (x : CCore × Bool × ℝ≥0∞) :=
  ind (x.2.1 = true ∨ detBadH covL x.1) + x.2.2

noncomputable def earlyTape (Q cap : ℕ) (P : Params S2769.PairedVerify.Item) (A : Adv Salt Message S2769.PairedVerify.Item) :=
  expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) fun b =>
    expectedValue (sampleList P.dist cap) fun e =>
      Pr[fun s => EarlyException covL b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)]

section
variable (ans : Opening) (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab)
  (fib : Fibers) (tp : Tape) (P : Params S2769.PairedVerify.Item) {S : Finset HTPos}
  (key : IsKey S P) (skip : ∀ s : CState, otherStep P s = pure s)
  (D : Finset Query) (Q : ℕ)

local notation "A" => pricedPlayerR1 ans billed adv w raw fib tp
local notation "L" => ShrincsGolf.LIFETIME

include key skip

theorem fixed_tape (hf : J3.Fresh ∅ A) (hi : J3.Inside D A)
    (b e : List S2769.PairedVerify.Item) (hl : L ≤ b.length) :
    expectedValue (tableDraw D) (fun t =>
      expectedValue (runY P (extend D ∅ t) A Q L (initSt b e)) (fun p => markedCost (p.1.core,p.2))) ≤
      survival (coverageParams P) Q (b ++ e) + expectedValue (tableDraw D) (fun t =>
        Pr[fun s => EarlyException covL b e s.core |
          run P (J3.toAdv (extend D ∅ t) A) Q L (initSt b e)]) := by
  let f : CState → CState → Bool := tagFlag covL (b ++ e)
  let s : CState := initSt b e
  let h := max cE (Ycov (coverageParams P) covL (b ++ e)) - PkE.nS
  have he : PkE.nS + h = max cE (Ycov (coverageParams P) covL (b ++ e)) :=
    add_tsub_cancel_of_le (nS_le_cE.trans (le_max_left _ _))
  have hh : h ≠ ⊤ := ne_top_of_le_ne_top
    (ne_top_of_lt (max_lt cE_lt_one (real_Ycov_lt_one key.digest.acc_lt_one (b ++ e)))) tsub_le_self
  refine (expectedValue_mono (tableDraw D)
    (fun t => blind_bill_Y P skip A (extend D ∅ t) Q L b e hl)).trans ?_
  rw [expectedValue_add]
  refine add_le_add ?_ le_rfl
  let := tableSampler D
  change expectedValue ($ᵗ (D → BitVec 256)) (fun t =>
    expectedValue (SpikeJ.play (eagerTree P f (extend D ∅ t) A L s) Q) SpikeJ.J) ≤ _
  rw [eager_lazy P f D (extend D ∅) (fun t q => by simp [extend,q.2])
    (fun _ _ q hq => by simp [extend,hq]) A ∅ hf hi]
  exact lazy_J_le_R1 ans w raw fib tp P f hh (by rw [he]; exact le_max_left _ _)
    (fun r m st => (hq_hazard P covL (b ++ e) r m st).trans
      (by rw [he]; exact le_max_right _ _)) adv L Q s

theorem table_mean (cap : ℕ) (hf : J3.Fresh ∅ A) (hi : J3.Inside D A) :
    expectedValue (tableDraw D) (fun t =>
      expectedValue (detGameY P (extend D ∅ t) A Q L) markedCost) ≤
      tapeMean Q cap (coverageParams P) + expectedValue (tableDraw D) (fun t =>
        earlyTape Q cap P (J3.toAdv (extend D ∅ t) A)) := by
  have ht (t : D → BitVec 256) := ev_congr_S (detGameY_eq_blind P (extend D ∅ t) A Q L cap) markedCost
  simp only [expectedValue_bind,expectedValue_pure] at ht
  simp_rw [ht]
  unfold tapeMean earlyTape
  rw [← ev_cat (coverageParams P) L cap, S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (tableDraw D),
    show (coverageParams P).dist = P.dist from rfl, ← expectedValue_add]
  refine expectedValue_mono_of_support fun b hb => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (tableDraw D), ← expectedValue_add]
  exact expectedValue_mono _ fun e => fixed_tape ans adv w raw fib tp P key skip D Q hf hi b e
    (sampleList_length_of_mem _ _ b hb).ge

end

end ShrincsGolfCandidate.S54
