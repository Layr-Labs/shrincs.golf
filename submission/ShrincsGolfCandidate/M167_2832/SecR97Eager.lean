import ShrincsGolfCandidate.M167_2832.MaxFormClosure

/-!
# `M167_2832` R97 Eager Bridge — Part 1 (`SecR97Eager.lean`)

Generic lazy-to-eager coupling for `R97` (100% polymorphic over `{G Msg D}`, zero `Bgs4.Scheme`
dependency): `Tabs`, `ext`, `ewalk`, `erun`, `Mono`, `erun_congr`, `Absorbs`, `hon_absorb`,
`fresh_absorb`, `lookup_step`, `walk_step`, `touch_step`, `sign_step`.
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


end ShrincsGolfCandidate.M167_2832.SecR97Eager
