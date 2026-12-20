-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Cost

/-!
# Digest game on tables, part 1 (`RedProjEager.lean`, copied from `SecR97Eager.lean`)

Generic lazy-to-eager coupling for `R97` (100% polymorphic over `{G Msg D}`, zero `Bgs4.Scheme`
dependency): `Tabs`, `ext`, `ewalk`, `erun`, `Mono`, `erun_congr`, `Absorbs`, `hon_absorb`,
`fresh_absorb`, `lookup_step`, `walk_step`, `touch_step`, `sign_step`.
-/

namespace ShrincsGolfCandidate.S2795.Eager

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Cost (runO)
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

end ShrincsGolfCandidate.S2795.Eager
