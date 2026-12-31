import ShrincsGolfCandidate.S2795.Cost
set_option debug.skipKernelTC true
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
structure Tabs (G Msg D : Type) where
  r0 : Msg → G
  T : G × Msg → Option D
  Gd : G × Msg → D
def accDist (P : Prm G D) : ProbComp (Option D) :=
  P.acc >>= fun b => if b then P.dist >>= fun g => pure (some g) else pure none
def IsHon (c : Core G Msg D) (p : G × Msg) : Prop := (c.mst p.2).hon = some p.1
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
def Rel (c : Core G Msg D) (p : G × Msg) : Prop :=
  c.mst p.2 = .hidden p.1 ∨ (c.cache p = none ∧ ¬ IsHon c p)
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
theorem ext_apply_hon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (h : IsHon c p) :
    ext c t p = some ((t.T p).getD (t.Gd p)) := by
  unfold ext; rw [if_pos h]
theorem ext_apply_nhon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (h : ¬ IsHon c p) :
    ext c t p = (match c.cache p with | some a => a | none => t.T p) := by
  unfold ext; rw [if_neg h]
structure Absorbs (P : Prm G D) (S : ProbComp (Tabs G Msg D)) : Prop where
  r0 : ∀ (m : Msg) (γ : Type) (k : Tabs G Msg D → ProbComp γ),
    𝒮[P.r0Dist >>= fun v => S >>= fun t => k { t with r0 := Function.update t.r0 m v }] = 𝒮[S >>= k]
  T : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D → ProbComp γ),
    𝒮[accDist P >>= fun v => S >>= fun t => k { t with T := Function.update t.T p v }] = 𝒮[S >>= k]
  Gd : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D → ProbComp γ),
    𝒮[P.dist >>= fun v => S >>= fun t => k { t with Gd := Function.update t.Gd p v }] = 𝒮[S >>= k]
theorem const_bind {α β : Type} (m : ProbComp α) (k : ProbComp β) : 𝒮[m >>= fun _ => k] = 𝒮[k] :=
  R97ProbBase.evalSPMF_bind_const_of_probFailure_zero m (by simp) k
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
def lfin (P : Prm G D) (m : Msg) : HqPre G Msg D → ProbComp (Option D × Core G Msg D)
  | .fin a c => pure (a, c)
  | .early x c => P.dist >>= fun g => pure (some g, earlyUpd m x g c)
def sfin (P : Prm G D) (m : Msg) : SgPre G Msg D → ProbComp (Option (G × D) × Core G Msg D)
  | .fin a c => pure (a, c)
  | .fresh x c => P.dist >>= fun g => pure (some (x, g), freshUpd m x g c)
def Congr {X γ : Type} (core : X → Core G Msg D) (Ψ : X → (Msg → G) → (G × Msg → Option D) → ProbComp γ) : Prop :=
  ∀ x (r0 r0' : Msg → G) (V V' : G × Msg → Option D),
    (∀ m', (core x).mst m' = .untouched → r0 m' = r0' m') → (∀ q, Rel (core x) q → V q = V' q) →
      Ψ x r0 V = Ψ x r0' V'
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
end ShrincsGolfCandidate.S2795.Eager
