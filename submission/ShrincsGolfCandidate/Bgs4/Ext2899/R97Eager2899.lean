import ShrincsGolfCandidate.Bgs4.Ext2899.BlindBound2899Core

/-!
# EXT-15C-H · `R97Eager2899.lean`: R97's lazy `runO` equals an eager run on pre-sampled tables

For any `P : Prm G D`, any `R97.Adv`, budgets and start core `c`, and any sampler `S` of tables
`Tabs = (r0 : Msg → G, T : G × Msg → Option D, Gd : G × Msg → D)` whose coordinates absorb single fresh draws
(`r0Dist`, `accDist P`, `P.dist`), the joint law of (core, `#other`) of the lazy `runO` (empty streams) is the
law of the **pure** run `erun` reading the overlay `ext c t` (`runO_eager`). `ext` puts each honest point's digest
at `(T p).getD (Gd p)`, then the cache, then `T`.

This is the R97 half of the §5c `(H)` projection: the eager table `T` can then be identified pointwise with the
decoded `H_msg` table of the 2,899 B detached game.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (runO)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. Tables, the overlay, eager steps -/

structure Tabs (G Msg D : Type) where
  r0 : Msg → G
  T : G × Msg → Option D
  Gd : G × Msg → D

/-- The law of one fresh `H_msg` answer. -/
def accDist (P : Prm G D) : ProbComp (Option D) :=
  P.acc >>= fun b => if b then P.dist >>= fun g => pure (some g) else pure none

/-- Honest point of `m` in `c` at `p`. -/
def IsHon (c : Core G Msg D) (p : G × Msg) : Prop := (c.mst p.2).hon = some p.1

/-- The overlay of the known part of `c` on the tables. -/
noncomputable def ext (c : Core G Msg D) (t : Tabs G Msg D) (p : G × Msg) : Option D := by
  classical
  exact if IsHon c p then some ((t.T p).getD (t.Gd p)) else
    match c.cache p with
    | some a => a
    | none => t.T p

def ewalk (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
    Nat → Nat → (G × Msg → Option (Option D)) → Option G × (G × Msg → Option (Option D))
  | 0, _, cache => (none, cache)
  | n + 1, i, cache =>
      match cache (P.line r0 i, m) with
      | some _ => ewalk P m r0 V n (i + 1) cache
      | none =>
        match V (P.line r0 i, m) with
        | some _ => (some (P.line r0 i), cache)
        | none => ewalk P m r0 V n (i + 1) (Function.update cache (P.line r0 i, m) (some none))

/-- The core after a walk. -/
def walkCore (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) : Core G Msg D :=
  { c with cache := w.2, mst := Function.update c.mst m (match w.1 with | none => .noHon | some x => .hidden x) }

def etouch (P : Prm G D) (m : Msg) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D) :
    Core G Msg D :=
  match c.mst m with
  | .untouched => walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache)
  | _ => c

def ehqFresh (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) : Option D × Core G Msg D :=
  match c.cache (r, m) with
  | some a => (a, c)
  | none =>
    match V (r, m) with
    | some g => (some g, { c with cache := Function.update c.cache (r, m) (some (some g)), tag3 := (r, m, g) :: c.tag3 })
    | none => (none, { c with cache := Function.update c.cache (r, m) (some none) })

def ehqLookup (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) : Option D × Core G Msg D :=
  match c.mst m with
  | .hidden x =>
      if r = x then
        (match V (x, m) with
         | some g => (some g, earlyUpd m x g c)
         | none => (none, c))
      else ehqFresh V r m c
  | .earlyHit x g _ => if r = x then (some g, c) else ehqFresh V r m c
  | .signedFresh x g => if r = x then (some g, c) else ehqFresh V r m c
  | .signedEarly x g _ => if r = x then (some g, c) else ehqFresh V r m c
  | _ => ehqFresh V r m c

def esignLookup (V : G × Msg → Option D) (m : Msg) (c : Core G Msg D) : Option (G × D) × Core G Msg D :=
  match c.mst m with
  | .hidden x =>
      match V (x, m) with
      | some g => (some (x, g), freshUpd m x g c)
      | none => (none, c)
  | .earlyHit x g k => (some (x, g), { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd })
  | .signedFresh x g => (some (x, g), c)
  | .signedEarly x g _ => (some (x, g), c)
  | _ => (none, c)

/-- The eager run: a pure function of the start core, the `R₀` table and one overlay `V`. -/
def erun (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) :
    Adv G Msg D → Nat → Nat → Core G Msg D → Core G Msg D × Nat
  | .done, _, _, c => (c, 0)
  | .hq r m k, rem, srem, c =>
      match rem with
      | 0 => (c, 0)
      | rem' + 1 =>
        erun P r0t V (k (ehqLookup V r m (etouch P m r0t V c)).1) rem' srem (ehqLookup V r m (etouch P m r0t V c)).2
  | .sign m k, rem, srem, c =>
      match rem, srem with
      | rem' + 1, srem' + 1 =>
        erun P r0t V (k (esignLookup V m (etouch P m r0t V c)).1) rem' srem' (esignLookup V m (etouch P m r0t V c)).2
      | _, _ => (c, 0)
  | .other k, rem, srem, c =>
      match rem with
      | 0 => (c, 0)
      | rem' + 1 => ((erun P r0t V k rem' srem c).1, (erun P r0t V k rem' srem c).2 + 1)

/-! ### 2. Relevance and congruence of the eager run -/

/-- Points the eager run may still read in `V`: hidden honest points, and uncached non-honest points. -/
def Rel (c : Core G Msg D) (p : G × Msg) : Prop :=
  c.mst p.2 = .hidden p.1 ∨ (c.cache p = none ∧ ¬ IsHon c p)

theorem ewalk_congr (P : Prm G D) (m : Msg) (r0 : G) {V V' : G × Msg → Option D} :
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
theorem ewalk_cache (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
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

theorem ewalk_cache_other (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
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
theorem ewalk_some_uncached (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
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

/-- `c1` is a successor of `c`: untouched messages and relevant points only shrink. -/
def Mono (c c1 : Core G Msg D) : Prop :=
  (∀ m', c1.mst m' = .untouched → c.mst m' = .untouched) ∧ (∀ p, Rel c1 p → Rel c p)

theorem Mono.refl (c : Core G Msg D) : Mono c c := ⟨fun _ h => h, fun _ h => h⟩

theorem Mono.trans {c c1 c2 : Core G Msg D} (h1 : Mono c c1) (h2 : Mono c1 c2) : Mono c c2 :=
  ⟨fun m h => h1.1 m (h2.1 m h), fun p h => h1.2 p (h2.2 p h)⟩

theorem mono_of_mst_cache {c1 c2 : Core G Msg D} (hcache : ∀ p, c2.cache p = none → c1.cache p = none)
    (hmst : ∀ m', c2.mst m' = c1.mst m' ∨
      ((c2.mst m').hon = (c1.mst m').hon ∧ (∀ x, c2.mst m' ≠ .hidden x) ∧ c2.mst m' ≠ .untouched)) :
    Mono c1 c2 := by
  refine ⟨fun m' h => ?_, fun p h => ?_⟩
  · rcases hmst m' with e | ⟨_, _, hu⟩
    · rwa [← e]
    · exact absurd h hu
  · rcases h with h | ⟨hc, hh⟩
    · rcases hmst p.2 with e | ⟨_, hx, _⟩
      · left; rwa [← e]
      · exact absurd h (hx _)
    · refine Or.inr ⟨hcache p hc, fun hh1 => hh ?_⟩
      unfold IsHon at hh1 ⊢
      rcases hmst p.2 with e | ⟨e, _, _⟩ <;> rw [e] <;> exact hh1

theorem ehqFresh_mono (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) :
    Mono c (ehqFresh V r m c).2 := by
  unfold ehqFresh
  cases hc : c.cache (r, m) with
  | some a => exact Mono.refl c
  | none =>
    cases V (r, m) with
    | some g =>
      refine mono_of_mst_cache (fun p hp => ?_) (fun _ => Or.inl rfl)
      by_cases e : p = (r, m)
      · rw [e]; exact hc
      · simpa [Function.update_of_ne e] using hp
    | none =>
      refine mono_of_mst_cache (fun p hp => ?_) (fun _ => Or.inl rfl)
      by_cases e : p = (r, m)
      · rw [e]; exact hc
      · simpa [Function.update_of_ne e] using hp

theorem ehqLookup_mono (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) :
    Mono c (ehqLookup V r m c).2 := by
  unfold ehqLookup
  cases hm : c.mst m with
  | untouched => exact ehqFresh_mono V r m c
  | noHon => exact ehqFresh_mono V r m c
  | hidden x =>
    dsimp only
    split_ifs with hrx
    · cases V (x, m) with
      | none => exact Mono.refl c
      | some g =>
        refine mono_of_mst_cache (fun p hp => hp) (fun m' => ?_)
        by_cases e : m' = m
        · subst e; right; simp [earlyUpd, hm, MState.hon]
        · left; simp [earlyUpd, Function.update_of_ne e]
    · exact ehqFresh_mono V r m c
  | earlyHit x g k => dsimp only; split_ifs; exact Mono.refl c; exact ehqFresh_mono V r m c
  | signedFresh x g => dsimp only; split_ifs; exact Mono.refl c; exact ehqFresh_mono V r m c
  | signedEarly x g k => dsimp only; split_ifs; exact Mono.refl c; exact ehqFresh_mono V r m c

theorem esignLookup_mono (V : G × Msg → Option D) (m : Msg) (c : Core G Msg D) :
    Mono c (esignLookup V m c).2 := by
  unfold esignLookup
  cases hm : c.mst m with
  | untouched => exact Mono.refl c
  | noHon => exact Mono.refl c
  | hidden x =>
    dsimp only
    cases V (x, m) with
    | none => exact Mono.refl c
    | some g =>
      refine mono_of_mst_cache (fun p hp => hp) (fun m' => ?_)
      by_cases e : m' = m
      · subst e; right; simp [freshUpd, hm, MState.hon]
      · left; simp [freshUpd, Function.update_of_ne e]
  | earlyHit x g k =>
    refine mono_of_mst_cache (fun p hp => hp) (fun m' => ?_)
    by_cases e : m' = m
    · subst e; right; simp [hm, MState.hon]
    · left; simp [Function.update_of_ne e]
  | signedFresh x g => exact Mono.refl c
  | signedEarly x g k => exact Mono.refl c

theorem etouch_mono (P : Prm G D) (m : Msg) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D) :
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
              simpa [walkCore, e] using h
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

theorem etouch_congr (P : Prm G D) (m : Msg) {r0 r0' : Msg → G} {V V' : G × Msg → Option D} (c : Core G Msg D)
    (h0 : ∀ m', c.mst m' = .untouched → r0 m' = r0' m') (hV : ∀ p, Rel c p → V p = V' p) :
    etouch P m r0 V c = etouch P m r0' V' c := by
  unfold etouch
  cases hm : c.mst m with
  | untouched =>
    dsimp only
    rw [h0 m hm, ewalk_congr P m (r0' m) P.T 0 c.cache (fun r hr => hV _ (Or.inr ⟨hr, ?_⟩))]
    unfold IsHon; simp [hm, MState.hon]
  | _ => rfl

theorem ehqFresh_congr {V V' : G × Msg → Option D} (r : G) (m : Msg) (c : Core G Msg D)
    (hV : c.cache (r, m) = none → V (r, m) = V' (r, m)) :
    ehqFresh V r m c = ehqFresh V' r m c := by
  unfold ehqFresh
  cases hc : c.cache (r, m) with
  | some a => rfl
  | none => rw [hV hc]

theorem ehqLookup_congr {V V' : G × Msg → Option D} (r : G) (m : Msg) (c : Core G Msg D)
    (hV : ∀ p, Rel c p → V p = V' p) :
    ehqLookup V r m c = ehqLookup V' r m c := by
  have hF : ∀ (hh : ¬ IsHon c (r, m)), ehqFresh V r m c = ehqFresh V' r m c :=
    fun hh => ehqFresh_congr r m c fun hc => hV _ (Or.inr ⟨hc, hh⟩)
  unfold ehqLookup
  cases hm : c.mst m with
  | untouched => exact hF (by unfold IsHon; simp [hm, MState.hon])
  | noHon => exact hF (by unfold IsHon; simp [hm, MState.hon])
  | hidden x =>
    dsimp only
    split_ifs with hrx
    · rw [hV (x, m) (Or.inl hm)]
    · exact hF (by unfold IsHon; simp [hm, MState.hon]; exact fun e => hrx e.symm)
  | earlyHit x g k =>
    dsimp only; split_ifs with hrx
    · rfl
    · exact hF (by unfold IsHon; simp [hm, MState.hon]; exact fun e => hrx e.symm)
  | signedFresh x g =>
    dsimp only; split_ifs with hrx
    · rfl
    · exact hF (by unfold IsHon; simp [hm, MState.hon]; exact fun e => hrx e.symm)
  | signedEarly x g k =>
    dsimp only; split_ifs with hrx
    · rfl
    · exact hF (by unfold IsHon; simp [hm, MState.hon]; exact fun e => hrx e.symm)

theorem esignLookup_congr {V V' : G × Msg → Option D} (m : Msg) (c : Core G Msg D)
    (hV : ∀ p, Rel c p → V p = V' p) :
    esignLookup V m c = esignLookup V' m c := by
  unfold esignLookup
  cases hm : c.mst m with
  | hidden x => dsimp only; rw [hV (x, m) (Or.inl hm)]
  | _ => rfl

/-- **Congruence of the eager run**: it reads `r0t` only at untouched messages and `V` only at relevant points. -/
theorem erun_congr (P : Prm G D) :
    ∀ (A : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) {r0 r0' : Msg → G} {V V' : G × Msg → Option D},
      (∀ m', c.mst m' = .untouched → r0 m' = r0' m') → (∀ p, Rel c p → V p = V' p) →
      erun P r0 V A rem srem c = erun P r0' V' A rem srem c := by
  intro A
  induction A with
  | done => intro rem srem c r0 r0' V V' _ _; rfl
  | hq r m k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem =>
      simp only [erun]
      have ht := etouch_congr P m (r0 := r0) (r0' := r0') (V := V) (V' := V') c h0 hV
      have hmt := etouch_mono P m r0 V c
      rw [← ht, ehqLookup_congr r m _ (fun p hp => hV p (hmt.2 p hp))]
      have hml := (hmt.trans (ehqLookup_mono V' r m (etouch P m r0 V c)))
      exact ih _ rem srem _ (fun m' hu => h0 m' (hml.1 m' hu)) (fun p hp => hV p (hml.2 p hp))
  | sign m k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem =>
      cases srem with
      | zero => rfl
      | succ srem =>
        simp only [erun]
        have ht := etouch_congr P m (r0 := r0) (r0' := r0') (V := V) (V' := V') c h0 hV
        have hmt := etouch_mono P m r0 V c
        rw [← ht, esignLookup_congr m _ (fun p hp => hV p (hmt.2 p hp))]
        have hml := (hmt.trans (esignLookup_mono V' m (etouch P m r0 V c)))
        exact ih _ rem srem _ (fun m' hu => h0 m' (hml.1 m' hu)) (fun p hp => hV p (hml.2 p hp))
  | other k ih =>
    intro rem srem c r0 r0' V V' h0 hV
    cases rem with
    | zero => rfl
    | succ rem => simp only [erun]; rw [ih rem srem c h0 hV]

/-! ### 3. Pointwise algebra of the overlay -/

theorem ext_apply_hon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (h : IsHon c p) :
    ext c t p = some ((t.T p).getD (t.Gd p)) := by
  unfold ext; rw [if_pos h]

theorem ext_apply_nhon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (h : ¬ IsHon c p) :
    ext c t p = (match c.cache p with | some a => a | none => t.T p) := by
  unfold ext; rw [if_neg h]

/-- `ext` reads the core only through honest points and the cache. -/
theorem ext_congr_core {c c' : Core G Msg D} (t : Tabs G Msg D) (hh : ∀ m, (c'.mst m).hon = (c.mst m).hon)
    (hc : c'.cache = c.cache) : ext c' t = ext c t := by
  funext q
  have hiff : IsHon c' q ↔ IsHon c q := by unfold IsHon; rw [hh]
  by_cases h : IsHon c q
  · rw [ext_apply_hon t h, ext_apply_hon t (hiff.mpr h)]
  · rw [ext_apply_nhon t h, ext_apply_nhon t (fun h' => h (hiff.mp h')), hc]

theorem ext_updT {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (a : Option D) (hh : ¬ IsHon c p)
    (hc : c.cache p = none) :
    ext c { t with T := Function.update t.T p a } = Function.update (ext c t) p a := by
  funext q
  by_cases e : q = p
  · subst e; rw [ext_apply_nhon _ hh, hc]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h, ext_apply_hon _ h]; simp [Function.update_of_ne e]
    · rw [ext_apply_nhon _ h, ext_apply_nhon _ h]; simp [Function.update_of_ne e]

theorem ext_updTG {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (a : Option D) (w : D) (hh : IsHon c p) :
    ext c { t with T := Function.update t.T p a, Gd := Function.update t.Gd p w } =
      Function.update (ext c t) p (some (a.getD w)) := by
  funext q
  by_cases e : q = p
  · subst e; rw [ext_apply_hon _ hh]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h, ext_apply_hon _ h]; simp [Function.update_of_ne e]
    · rw [ext_apply_nhon _ h, ext_apply_nhon _ h]; simp [Function.update_of_ne e]

theorem ext_cache_upd {c c' : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (a : Option D) (hh : ¬ IsHon c p)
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

/-! ### 4. Absorbing samplers -/

/-- `S` absorbs a fresh draw at any single coordinate of each table. -/
structure Absorbs (P : Prm G D) (S : ProbComp (Tabs G Msg D)) : Prop where
  r0 : ∀ (m : Msg) (γ : Type) (k : Tabs G Msg D → ProbComp γ),
    𝒮[P.r0Dist >>= fun v => S >>= fun t => k { t with r0 := Function.update t.r0 m v }] = 𝒮[S >>= k]
  T : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D → ProbComp γ),
    𝒮[accDist P >>= fun v => S >>= fun t => k { t with T := Function.update t.T p v }] = 𝒮[S >>= k]
  Gd : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D → ProbComp γ),
    𝒮[P.dist >>= fun v => S >>= fun t => k { t with Gd := Function.update t.Gd p v }] = 𝒮[S >>= k]

theorem const_bind {α β : Type} (m : ProbComp α) (k : ProbComp β) : 𝒮[m >>= fun _ => k] = 𝒮[k] :=
  R97ProbBase.evalSPMF_bind_const_of_probFailure_zero m (by simp) k

/-- The honest digest `(T p).getD (Gd p)` is a fresh `dist` draw. -/
theorem getD_law (P : Prm G D) {γ : Type} (F : D → ProbComp γ) :
    𝒮[accDist P >>= fun a => P.dist >>= fun w => F (a.getD w)] = 𝒮[P.dist >>= F] := by
  unfold accDist
  simp only [bind_assoc]
  rw [← const_bind P.acc (P.dist >>= F)]
  apply evalSPMF_bind_congr'; intro b
  cases b
  · simp
  · simp only [if_true, bind_assoc, pure_bind, Option.getD_some]
    apply evalSPMF_bind_congr'; intro g
    exact const_bind P.dist (F g)

/-- **Honest-point absorb.** At an honest point the overlay holds a fresh `dist` draw. -/
theorem hon_absorb {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) {c : Core G Msg D}
    {p : G × Msg} (hh : IsHon c p) {γ : Type} (K : (Msg → G) → (G × Msg → Option D) → ProbComp γ) :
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
    have : ({ { t with Gd := Function.update t.Gd p w } with T := Function.update t.T p a } : Tabs G Msg D) =
        { t with T := Function.update t.T p a, Gd := Function.update t.Gd p w } := rfl
    rw [this, ext_updTG t a w hh]
  · exact getD_law P (fun g => S >>= fun t => K t.r0 (Function.update (ext c t) p (some g)))

/-- **Fresh-point absorb.** At an uncached non-honest point the overlay holds a fresh `accDist` draw. -/
theorem fresh_absorb {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) {c : Core G Msg D}
    {p : G × Msg} (hh : ¬ IsHon c p) (hc : c.cache p = none) {γ : Type}
    (K : (Msg → G) → (G × Msg → Option D) → ProbComp γ) :
    𝒮[S >>= fun t => K t.r0 (ext c t)] =
      𝒮[accDist P >>= fun a => S >>= fun t => K t.r0 (Function.update (ext c t) p a)] := by
  rw [← hS.T p]
  apply evalSPMF_bind_congr'; intro a
  apply evalSPMF_bind_congr'; intro t
  show 𝒮[K t.r0 (ext c { t with T := Function.update t.T p a })] = _
  rw [ext_updT t a hh hc]

/-! ### 5. Lazy steps on empty streams, and the one-step couplings -/

/-- Finish an `H_msg` query on empty streams (an early hit draws a fresh digest). -/
def lfin (P : Prm G D) (m : Msg) : HqPre G Msg D → ProbComp (Option D × Core G Msg D)
  | .fin a c => pure (a, c)
  | .early x c => P.dist >>= fun g => pure (some g, earlyUpd m x g c)

/-- Finish a signing query on empty streams (a fresh signature draws a fresh digest). -/
def sfin (P : Prm G D) (m : Msg) : SgPre G Msg D → ProbComp (Option (G × D) × Core G Msg D)
  | .fin a c => pure (a, c)
  | .fresh x c => P.dist >>= fun g => pure (some (x, g), freshUpd m x g c)

theorem hqStep_nil (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) :
    hqStep P r m ⟨c, [], []⟩ = (hqPre P r m c >>= lfin P m) >>= fun p => pure (p.1, ⟨p.2, [], []⟩) := by
  unfold hqStep
  simp only [bind_assoc]
  congr 1; funext pre
  cases pre <;> simp [lfin, popOr]

theorem signStep_nil (P : Prm G D) (m : Msg) (c : Core G Msg D) :
    signStep P m ⟨c, [], []⟩ = (sgPre P m c >>= sfin P m) >>= fun p => pure (p.1, ⟨p.2, [], []⟩) := by
  unfold signStep
  simp only [bind_assoc]
  congr 1; funext pre
  cases pre <;> simp [sfin, popOr]

/-- A step continuation that reads `r0t` only at untouched messages and `V` only at relevant points. -/
def Congr {X γ : Type} (core : X → Core G Msg D) (Ψ : X → (Msg → G) → (G × Msg → Option D) → ProbComp γ) : Prop :=
  ∀ x (r0 r0' : Msg → G) (V V' : G × Msg → Option D),
    (∀ m', (core x).mst m' = .untouched → r0 m' = r0' m') → (∀ q, Rel (core x) q → V q = V' q) →
      Ψ x r0 V = Ψ x r0' V'

theorem hqLookup_eq_fresh (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) (hh : ¬ IsHon c (r, m)) :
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

theorem ehqLookup_eq_fresh (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) (hh : ¬ IsHon c (r, m)) :
    ehqLookup V r m c = ehqFresh V r m c := by
  unfold IsHon at hh
  unfold ehqLookup
  cases hm : c.mst m with
  | hidden x => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | earlyHit x g k => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | signedFresh x g => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | signedEarly x g k => rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x := fun e => hh (by rw [e]); simp [hne]
  | untouched => rfl
  | noHon => rfl

/-- The core after a fresh answer `v` at `(r, m)`. -/
def freshCore (r : G) (m : Msg) (c : Core G Msg D) : Option D → Core G Msg D
  | some g => { c with cache := Function.update c.cache (r, m) (some (some g)), tag3 := (r, m, g) :: c.tag3 }
  | none => { c with cache := Function.update c.cache (r, m) (some none) }

theorem ehqFresh_upd (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) (hc : c.cache (r, m) = none)
    (a : Option D) : ehqFresh (Function.update V (r, m) a) r m c = (a, freshCore r m c a) := by
  unfold ehqFresh; rw [hc]; cases a <;> simp [freshCore]

theorem fresh_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (r : G) (m : Msg)
    (c : Core G Msg D) (hh : ¬ IsHon c (r, m)) {γ : Type}
    (Ψ : Option D × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp γ) :
    𝒮[(hqLookup.hqFresh P r m c >>= lfin P m) >>= fun p => S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (ehqFresh (ext c t) r m c) t.r0 (ext c t)] := by
  cases hc : c.cache (r, m) with
  | some a =>
    have h1 : hqLookup.hqFresh P r m c = pure (.fin a c) := by unfold hqLookup.hqFresh; rw [hc]
    have h2 : ∀ V : G × Msg → Option D, ehqFresh V r m c = (a, c) := by intro V; unfold ehqFresh; rw [hc]
    simp only [h1, h2, pure_bind, lfin]
  | none =>
    have hext : ∀ v t, ext (freshCore r m c v) t = Function.update (ext c t) (r, m) v := by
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

theorem lookup_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (r : G) (m : Msg)
    (c : Core G Msg D) {γ : Type}
    (Ψ : Option D × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp γ) (hΨ : Congr Prod.snd Ψ) :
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
        intro V; unfold ehqLookup; simp [hm]
      have hext : ∀ g t, ext (earlyUpd m x g c) t = ext c t := by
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
    (κ : G × Msg → Option (Option D)) (t : Tabs G Msg D) (a : Option D) :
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

theorem ewalk_succ_upd (P : Prm G D) (m : Msg) (v : G) (V : G × Msg → Option D) (n i : Nat)
    (κ : G × Msg → Option (Option D)) (hκ : κ (P.line v i, m) = none) (a : Option D) :
    ewalk P m v (Function.update V (P.line v i, m) a) (n + 1) i κ =
      match a with
      | some _ => (some (P.line v i), κ)
      | none => ewalk P m v (Function.update V (P.line v i, m) a) n (i + 1)
          (Function.update κ (P.line v i, m) (some none)) := by
  cases a <;> simp only [ewalk, hκ, Function.update_self]

theorem walk_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    (hm : c.mst m = .untouched) (v : G) {γ : Type}
    (Φ : Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp γ) :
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

theorem touch_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    {γ : Type} (Φ : Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp γ) (hΦ : Congr id Φ) :
    𝒮[touch P m c >>= fun c1 => S >>= fun t => Φ c1 t.r0 (ext c1 t)] =
      𝒮[S >>= fun t => Φ (etouch P m t.r0 (ext c t) c) t.r0 (ext c t)] := by
  cases hm : c.mst m with
  | untouched =>
    have h1 : touch P m c = P.r0Dist >>= fun r0 => walk P m r0 P.T 0 c.cache >>= fun w =>
        pure (walkCore c m w) := by unfold touch; rw [hm]; rfl
    have h2 : ∀ (r0t : Msg → G) V, etouch P m r0t V c = walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache) := by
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
    have h2 : ∀ (r0t : Msg → G) V, etouch P m r0t V c = c := by intro r0t V; unfold etouch; rw [hm]
    simp only [h1, h2, pure_bind]

theorem sign_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    {γ : Type} (Ψ : Option (G × D) × Core G Msg D → (Msg → G) → (G × Msg → Option D) → ProbComp γ)
    (hΨ : Congr Prod.snd Ψ) :
    𝒮[sfin P m (signLookup m c) >>= fun p => S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (esignLookup (ext c t) m c) t.r0 (ext c t)] := by
  cases hm : c.mst m with
  | hidden x =>
    have h1 : signLookup m c = .fresh x c := by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg → Option D, esignLookup V m c =
        (match V (x, m) with | some g => (some (x, g), freshUpd m x g c) | none => (none, c)) := by
      intro V; unfold esignLookup; rw [hm]
    have hext : ∀ g t, ext (freshUpd m x g c) t = ext c t := by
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
    have hext : ∀ t, ext { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd } t =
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
        simp only [bind_assoc, pure_bind] at this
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
      simp [walkCore]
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

end ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager
