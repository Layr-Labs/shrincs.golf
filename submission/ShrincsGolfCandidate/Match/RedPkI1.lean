-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPlantUp
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.S2795.BudFPr

/-!
# From the random oracle to streams (`PkI1.lean`)

A program that never repeats a call gets fresh answers, so a uniform stream and the random oracle give the same result (`stream_law`). `run_hash`: every
run on a stream is a run on some hash, so facts about all hashes hold on all streams. `Memo.law` also handles repeated reads and arbitrary initial caches.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkI

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun absorb)
open scoped ENNReal

variable {α : Type}

/-- The hash gives the cached answers. -/
def Agr (c : RCache) (h : Hash) : Prop := ∀ q v, c q = some v → h q = v
/-- On every hash that agrees with the cache, `p` makes new calls only, none of them twice. -/
def New (c : RCache) (p : OracleComp HashSpec α) : Prop := ∀ h, Agr c h → (asked h p).Nodup ∧ ∀ q ∈ asked h p, c q = none

theorem agr_self (c : RCache) : Agr c fun q => (c q).getD 0 := fun q v e => by simp [e]

theorem cache_at (c : RCache) (q : Query) (v : BitVec 256) : (c.cacheQuery q v) q = some v := by simp
theorem cache_ne (c : RCache) {q x : Query} (v : BitVec 256) (h : x ≠ q) : (c.cacheQuery q v) x = c x := by simp [h]

theorem agr_cache {c : RCache} {q : Query} {v : BitVec 256} (hq : c q = none) {h : Hash} (e : Agr (c.cacheQuery q v) h) : Agr c h ∧ h q = v := by
  refine ⟨fun x u hx => ?_, e q v (cache_at c q v)⟩
  by_cases hxq : x = q
  · subst hxq; rw [hq] at hx; cases hx
  · exact e x u (by rw [cache_ne c v hxq]; exact hx)

theorem New.head {c : RCache} {q : Query} {k : BitVec 256 → OracleComp HashSpec α} (e : New c (hQuery q >>= k)) : c q = none :=
  (e _ (agr_self c)).2 q (List.mem_cons_self ..)

theorem New.tail {c : RCache} {q : Query} {k : BitVec 256 → OracleComp HashSpec α} (e : New c (hQuery q >>= k)) (v : BitVec 256) :
    New (c.cacheQuery q v) (k v) := by
  intro h hh
  obtain ⟨h1, h2⟩ := agr_cache e.head hh
  have a : asked h (hQuery q >>= k) = q :: asked h (k v) := by rw [← h2]; rfl
  obtain ⟨n, m⟩ := e h h1
  rw [a] at n m
  refine ⟨(List.nodup_cons.1 n).2, fun x hx => ?_⟩
  have hne : x ≠ q := fun e => (List.nodup_cons.1 n).1 (by rw [← e]; exact hx)
  rw [cache_ne c v hne]
  exact m x (List.mem_cons_of_mem _ hx)

theorem run_query (g : Nat → BitVec 256) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (i : Nat) :
    runS g (hQuery q >>= k) i = ((runS g (k (g i)) (i + 1)).1, q :: (runS g (k (g i)) (i + 1)).2) := rfl

/-- **Every run on a stream is a run on a hash**, if the program never repeats a call. -/
theorem run_hash (g : Nat → BitVec 256) (p : OracleComp HashSpec α) : ∀ (c : RCache) (i : Nat), New c p →
    ∃ h, Agr c h ∧ asked h p = (runS g p i).2 ∧ evalWithAnswerFn h p = (runS g p i).1 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun c i _ => ⟨_, agr_self c, rfl, rfl⟩
  | query_bind q k ih =>
    intro c i e
    have e : New c (hQuery q >>= k) := e
    obtain ⟨h, h1, h2, h3⟩ := ih (g i) (c.cacheQuery q (g i)) (i + 1) (e.tail (g i))
    obtain ⟨h4, h5⟩ := agr_cache e.head h1
    refine ⟨h, h4, ?_, ?_⟩
    · change asked h (hQuery q >>= k) = (runS g (hQuery q >>= k) i).2
      rw [run_query, ← h2, ← h5]; rfl
    · change evalWithAnswerFn h (hQuery q >>= k) = (runS g (hQuery q >>= k) i).1
      rw [run_query, ← h3, ← h5]; rfl

/-- A run reads only its own part of the stream. -/
theorem run_congr {f g : Nat → BitVec 256} (p : OracleComp HashSpec α) : ∀ i, (∀ j, i ≤ j → j < i + (runS g p i).2.length → f j = g j) → runS f p i = runS g p i := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ _ => rfl
  | query_bind q k ih =>
    intro i e
    change runS f (hQuery q >>= k) i = runS g (hQuery q >>= k) i
    have e : ∀ j, i ≤ j → j < i + (runS g (hQuery q >>= k) i).2.length → f j = g j := e
    rw [run_query] at e
    simp only [List.length_cons] at e
    rw [run_query, run_query, e i le_rfl (by omega), ih (g i) (i + 1) fun j h1 h2 => e j (by omega) (by omega)]

/-- **A uniform stream is a random oracle** for a program that never repeats a call. -/
theorem stream_law (p : OracleComp HashSpec α) : ∀ (c : RCache) (i : Nat), New c p → (∀ h, Agr c h → i + (asked h p).length ≤ TIMES) →
    𝒮[(simulateQ HashSpec.randomOracle p).run' c] = 𝒮[do let f ← $ᵗ (TimeN → BitVec 256); pure (runS (stream f) p i).1] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro c i _ _
    apply evalSPMF_ext; intro y; simp [runS]
  | query_bind q k ih =>
    intro c i e hl
    have e : New c (hQuery q >>= k) := e
    have hl : ∀ h, Agr c h → i + (asked h (hQuery q >>= k)).length ≤ TIMES := hl
    have hi : i < TIMES := by
      have := hl _ (agr_self c)
      have a : asked (fun q => (c q).getD 0) (hQuery q >>= k) = q :: asked (fun q => (c q).getD 0) (k ((c q).getD 0)) := rfl
      rw [a, List.length_cons] at this; omega
    have hl' : ∀ v h, Agr (c.cacheQuery q v) h → i + 1 + (asked h (k v)).length ≤ TIMES := fun v h hh => by
      obtain ⟨h1, h2⟩ := agr_cache e.head hh
      have a : asked h (hQuery q >>= k) = q :: asked h (k v) := by rw [← h2]; rfl
      have := hl h h1
      rw [a, List.length_cons] at this; omega
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u => (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq, e.head]
    simp only [bind_assoc, pure_bind]
    let F : (TimeN → BitVec 256) → ProbComp α := fun f => pure (runS (stream f) (hQuery q >>= k) i).1
    trans 𝒮[do let v ← $ᵗ BitVec 256; let f ← $ᵗ (TimeN → BitVec 256); F (Function.update f ⟨i, hi⟩ v)]
    · apply evalSPMF_bind_congr' _
      intro v
      rw [ih v (c.cacheQuery q v) (i + 1) (e.tail v) (hl' v)]
      apply evalSPMF_bind_congr' _
      intro f
      have h0 : stream (Function.update f ⟨i, hi⟩ v) i = v := by simp [stream, Nat.mod_eq_of_lt hi]
      have h1 : runS (stream (Function.update f ⟨i, hi⟩ v)) (k v) (i + 1) = runS (stream f) (k v) (i + 1) := by
        refine run_congr _ _ fun j j1 j2 => ?_
        obtain ⟨h, a1, a2, _⟩ := run_hash (stream f) (k v) (c.cacheQuery q v) (i + 1) (e.tail v)
        have := hl' v h a1
        rw [a2] at this
        have hj : j < TIMES := by omega
        have hne : (⟨j % TIMES, Nat.mod_lt _ (by decide)⟩ : TimeN) ≠ ⟨i, hi⟩ := fun e => by
          have := congrArg Fin.val e
          simp only [Nat.mod_eq_of_lt hj] at this
          omega
        simp only [stream, Function.update_of_ne hne]
      simp only [F, run_query, h0, h1]
    · exact absorb (⟨i, hi⟩ : TimeN) F

end ShrincsGolfCandidate.S2769.Red.PkI

namespace ShrincsGolfCandidate.S2769.Red.Memo

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun roRun_bind roRun_hQuery absorb)
open PkI (Agr agr_self agr_cache)
open scoped ENNReal

variable {α : Type}

/-- Use a stream only on cache misses. Return the final cache as well. -/
noncomputable def serve (f : Nat → Raw) : OracleComp HashSpec α → RCache → Nat → α × RCache :=
  OracleComp.construct (fun a c _ => (a,c)) fun q _ next c i =>
    match c q with
    | some v => next v c i
    | none => next (f i) (c.cacheQuery q (f i)) (i+1)

theorem serve_query (f : Nat → Raw) (q : Query) (g : Raw → OracleComp HashSpec α)
    (c : RCache) (i : Nat) :
    serve f (hQuery q >>= g) c i =
      match c q with
      | some v => serve f (g v) c i
      | none => serve f (g (f i)) (c.cacheQuery q (f i)) (i+1) := rfl

/-- Cache represented by the initial answers and first-read list. -/
def table (base : RCache) (f : Nat → Raw) (ks : List Query) : RCache :=
  fun q => if q ∈ ks then some (f (ks.idxOf q)) else base q

theorem table_add (base : RCache) (f : Nat → Raw) (ks : List Query) (q : Query)
    (hq : q ∉ ks) :
    table base f (ks ++ [q]) = (table base f ks).cacheQuery q (f ks.length) := by
  ext x : 1
  by_cases e : x = q
  · subst x
    rw [PkI.cache_at]
    simp [table, List.idxOf_append_of_notMem hq]
  · rw [PkI.cache_ne _ _ e]
    by_cases h : x ∈ ks
    · simp [table, h, List.idxOf_append_of_mem h]
    · simp [table, h, e]

theorem serve_run (base : RCache) (f : Nat → Raw) (p : OracleComp HashSpec α)
    (ks : List Query) (hk : ∀ q ∈ ks, base q = none) :
    serve f p (table base f ks) ks.length =
      ((run base f p ks).out, table base f (run base f p ks).keys) := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q g ih =>
    change serve f (hQuery q >>= g) _ _ = _
    rw [serve_query]
    erw [query]
    dsimp only
    by_cases h : q ∈ ks
    · have hq : table base f ks q = some (f (ks.idxOf q)) := if_pos h
      rw [hq]
      simpa only [answer, hk _ h, Option.getD_none, insert, List.contains_iff_mem.mpr h,
        Bool.or_true, if_true] using ih (f (ks.idxOf q)) ks hk
    · have hq : table base f ks q = base q := if_neg h
      rw [hq]
      cases he : base q with
      | some v =>
        simp only [answer, he, Option.getD_some, insert, Option.isSome_some, Bool.true_or, if_true]
        exact ih v ks hk
      | none =>
        have hn : ∀ r ∈ ks ++ [q], base r = none := by
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hk r hr
          · rw [List.mem_singleton.mp hr, he]
        have e := ih (f ks.length) (ks ++ [q]) hn
        rw [table_add _ _ _ _ h, List.length_append, List.length_singleton] at e
        simpa [answer, insert, he, h, List.idxOf_eq_length h] using e

def Room (p : OracleComp HashSpec α) (c : RCache) (i : Nat) : Prop :=
  ∀ h, Agr c h → i + (asked h p).length ≤ TIMES

section
variable {q : Query} {g : Raw → OracleComp HashSpec α} {c : RCache} {i : Nat}
  (h : Room (hQuery q >>= g) c i)
include h

theorem Room.lt : i < TIMES := by
  have a := h _ (agr_self c)
  change i + (q :: asked _ (g _)).length ≤ TIMES at a
  rw [List.length_cons] at a
  omega

theorem Room.hit {v : Raw} (hv : c q = some v) : Room (g v) c i := by
  intro H hh
  have e : asked H (hQuery q >>= g) = q :: asked H (g v) := by rw [← hh q v hv]; rfl
  have a := h _ hh
  rw [e, List.length_cons] at a
  omega

theorem Room.miss (hv : c q = none) (v : Raw) : Room (g v) (c.cacheQuery q v) (i+1) := by
  intro H hh
  obtain ⟨h1, h2⟩ := agr_cache hv hh
  have e : asked H (hQuery q >>= g) = q :: asked H (g v) := by rw [← h2]; rfl
  have a := h _ h1
  rw [e, List.length_cons] at a
  omega
end

theorem serve_congr (p : OracleComp HashSpec α) {f f' : Nat → Raw} {c : RCache} {i : Nat}
    (h : Room p c i) (e : ∀ j, i ≤ j → j < TIMES → f j = f' j) :
    serve f p c i = serve f' p c i := by
  induction p using OracleComp.inductionOn generalizing c i with
  | pure => rfl
  | query_bind q g ih =>
    have h : Room (hQuery q >>= g) c i := h
    change serve f (hQuery q >>= g) _ _ = serve f' (hQuery q >>= g) _ _
    rw [serve_query, serve_query]
    cases hv : c q with
    | some v => exact ih v (h.hit hv) e
    | none =>
      rw [e i le_rfl h.lt]
      exact ih _ (h.miss hv _) fun j hj => e j (by omega)

theorem serve_law (p : OracleComp HashSpec α) (c : RCache) (i : Nat) (h : Room p c i) :
    𝒮[roRun p c] = 𝒮[do let f ← $ᵗ (TimeN → Raw); pure (serve (stream f) p c i)] := by
  induction p using OracleComp.inductionOn generalizing c i with
  | pure a =>
    apply evalSPMF_ext
    intro y
    simp [serve]
  | query_bind q g ih =>
    have h : Room (hQuery q >>= g) c i := h
    change 𝒮[roRun (hQuery q >>= g) c] = 𝒮[do let f ← $ᵗ (TimeN → Raw); pure (serve (stream f) (hQuery q >>= g) c i)]
    rw [roRun_bind, roRun_hQuery, randomOracle.run_eq]
    cases hv : c q with
    | some v =>
      simp only [pure_bind, serve_query, hv]
      exact ih v c i (h.hit hv)
    | none =>
      simp only [bind_assoc, pure_bind]
      let F : (TimeN → Raw) → ProbComp (α × RCache) := fun f =>
        pure (serve (stream f) (hQuery q >>= g) c i)
      trans 𝒮[do let v ← $ᵗ Raw; let f ← $ᵗ (TimeN → Raw); F (Function.update f ⟨i,h.lt⟩ v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v _ _ (h.miss hv v)]
        apply evalSPMF_bind_congr' _
        intro f
        have h0 : stream (Function.update f ⟨i,h.lt⟩ v) i = v := by simp [stream, Nat.mod_eq_of_lt h.lt]
        have he : serve (stream (Function.update f ⟨i,h.lt⟩ v)) (g v) (c.cacheQuery q v) (i+1) =
            serve (stream f) (g v) (c.cacheQuery q v) (i+1) := by
          refine serve_congr _ (h.miss hv v) fun j hj hj' => ?_
          have hn : (⟨j % TIMES, Nat.mod_lt _ (by decide)⟩ : TimeN) ≠ ⟨i,h.lt⟩ := by
            intro eq
            have := congrArg Fin.val eq
            simp only [Nat.mod_eq_of_lt hj'] at this
            omega
          simp only [stream, Function.update_of_ne hn]
        simp only [F, serve_query, hv, h0, he]
      · exact absorb (⟨i,h.lt⟩ : TimeN) F

/-- A random oracle and the memo sampler agree jointly on the result and
the final cache. There is no restriction on repeats in the tape. -/
theorem law (p : OracleComp HashSpec α) (c : RCache) (h : Room p c 0) :
    𝒮[roRun p c] = 𝒮[do
      let f ← $ᵗ (TimeN → Raw)
      let r := run c (stream f) p []
      pure (r.out, table c (stream f) r.keys)] := by
  rw [serve_law p c 0 h]
  apply evalSPMF_bind_congr' _
  intro f
  have e := serve_run c (stream f) p [] (by simp)
  have he : table c (stream f) [] = c := by ext q : 1; simp [table]
  rw [he, List.length_nil] at e
  rw [e]

theorem event (p : OracleComp HashSpec α) (c : RCache) (h : Room p c 0) (E : α → Prop) :
    Pr[fun x => E x.1 | roRun p c] =
      Pr[fun f => E (run c (stream f) p []).out | $ᵗ (TimeN → Raw)] := by
  let G := fun f : TimeN → Raw =>
    let r := run c (stream f) p []
    (r.out, table c (stream f) r.keys)
  have e : Pr[fun x => E x.1 | roRun p c] =
      Pr[fun x => E x.1 | G <$> ($ᵗ (TimeN → Raw))] :=
    probEvent_congr' (fun _ _ => Iff.rfl) (by rw [law p c h, map_eq_bind_pure_comp]; rfl)
  rw [e, probEvent_map]; rfl

theorem ignore_cache (p : OracleComp HashSpec α) (f : Nat → Raw)
    (ks : List Query) (c : RCache) (h : ∀ q ∈ (run c f p ks).tape, c q = none) :
    run c f p ks = run (∅ : RCache) f p ks := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q g ih =>
    erw [query] at h
    have e := h q List.mem_cons_self
    have ht := ih (answer c f ks q) (insert c ks q) (fun r hr => h r (List.mem_cons_of_mem q hr))
    erw [query, query]
    simp only [ht]
    simp only [insert, answer, e, QueryCache.empty_apply]

/-- Initial cache entries outside the program's support are irrelevant,
even when some answers are used several times within the program. -/
theorem fresh_event (p : OracleComp HashSpec α) (c : RCache) (h : Room p c 0)
    (hc : ∀ H, ∀ q ∈ asked H p, c q = none) (E : α → Prop) :
    Pr[fun x => E x.1 | roRun p c] =
      Pr[fun f => E (run (∅ : RCache) (stream f) p []).out | $ᵗ (TimeN → Raw)] := by
  rw [event p c h E]
  refine congrArg (fun e => Pr[e | $ᵗ (TimeN → Raw)]) (funext fun f => ?_)
  rw [ignore_cache p (stream f) [] c (by rw [← (realizes c (stream f) p).2]; apply hc)]

end ShrincsGolfCandidate.S2769.Red.Memo
