/-
GAME-T stream, hop H6 / H7 of `big/HOPS.md` for the layer-digest class (ODIG, event (B3)), with the verifier's
conditions C6 and C7 of `notes/VERIFY-HOPS.md`: the layer-digest side of the game as ONE component with its own
state, in the style of `Sec/TapeDigest`.

The component owns the table of the layer-digest oracle (a lazy oracle: nothing is ever programmed or
overwritten). The rest of the game talks to it through two operations (`LOp`, `LayerSpec`):

* `request k`, `k = (layer, key index, signed value M)`: the honest layer search of the one-time key for the
  value `M`: the retry search of cutoff `n` against the lazy oracle at the inputs
  `odigQuery i q c M`, `c = 0, 1, …` (`lpts k`), with the acceptance test `Spec.LayerAccept (Spec.layer i)`. It is
  run ONCE per `k`; its transcript is stored and returned to every later request (a failed search fails again).
* `probe q M?`: a hash call of the adversary or of the final verification routed to the layer-digest oracle,
  together with (if `q` is an ODIG input addressed to a real one-time key) the value `M` that this key signs.
  If `q` parses as an ODIG input and `M? = some M`, the search of the addressed key for `M` is run FIRST
  (`ensure`: whatever the counter and the signed value inside `q`), so the target is fixed before the call is
  answered. Then the call is answered by the lazy oracle; every probe is logged (`probes`), and a FRESH answer is
  logged with the key it was tested against (`fresh`) and raises the flag `hit` when its 128 pinned bits (`T128`)
  equal those of the accepted answer of that search. No test when the search failed, when the answer was already
  in the table (a repeated probe, a point of a search), or when no key is supplied.

Proved here, for every handler `hb` of the rest of the game (any state) and every program:

* **`layer_charged`**: `Pr[hit] ≤ E[sum of layerRate over the logged probes]`, `layerRate q = 2^-128` if `q` is of
  ODIG class and `0` otherwise (the ODIG row of the rate table; it is `Accounting.odigRate`, see
  `Sec/LayerAccounting`). No assumption on the program: the bound holds whatever values `M` it supplies.
* **`origin_run`**, `LOrigin`: every reachable state has: stored transcripts of the shape of a search, held by the
  table; every table entry is a point of a stored search or a logged fresh answer; a logged fresh answer with a
  key was tested against the stored transcript of that key (`LOrigin.tested`: no flag, so its pinned bits differ
  from those of the accepted answer), and the key is the one its input addresses; stored transcripts and table
  entries never change (`ensure_done_mono`, `table_mono_run`).

What the component assumes about the rest of the game, and where:
* for the BOUND: nothing;
* for the link with EXT's `LayerMatch` (`Sec/LayerMatch`): every hash call of ODIG class goes through `probe` (no
  one else answers an ODIG input), and the value supplied with a probe or a request addressed to a real key is
  the honest value that key signs (the root label below it, a node label, readable at any time).

What is NOT here: the identification of this component with the plain lazy oracle of the game before the blind
handler (running a search early does not change the law of the answers), and the routing itself.
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeOrigin

namespace ShrincsGolfCandidate.BigRung.Sec.LayerDigest

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### A retry search against the lazy oracle, from any table -/

/-- One call of the lazy oracle: the answer is in the table afterwards, every old entry is kept, and the only
possible new entry is the answer at the point asked. -/
theorem oracle_step (q₀ : Query) (cache : QueryCache HashSpec) :
    ∀ w ∈ support ((HashSpec.randomOracle q₀).run cache),
      w.2 q₀ = some w.1 ∧ (∀ q y, cache q = some y → w.2 q = some y) ∧
        ∀ q y, w.2 q = some y → cache q = some y ∨ (q = q₀ ∧ y = w.1) := by
  intro w hw
  rw [randomOracle.run_eq] at hw
  cases hc : cache q₀ with
  | some u =>
    simp only [hc, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hc, fun _ _ h => h, fun _ _ h => Or.inl h⟩
  | none =>
    simp only [hc, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨u, -, rfl⟩ := hw
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun q y h => ?_, fun q y h => ?_⟩
    · have hne : q ≠ q₀ := by
        rintro rfl
        rw [hc] at h
        cases h
      change cache.cacheQuery q₀ u q = some y
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact h
    · change cache.cacheQuery q₀ u q = some y at h
      change cache q = some y ∨ (q = q₀ ∧ y = u)
      by_cases hq : q = q₀
      · subst hq
        rw [QueryCache.cacheQuery_self, Option.some_inj] at h
        exact Or.inr ⟨rfl, h.symm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ hq] at h
        exact Or.inl h

section Search

variable (accept : BitVec 256 → Prop) [DecidablePred accept]

/-- A transcript of the lazy search has the shape of a search of cutoff `n`, whatever the table. -/
theorem lazySearch_shape (pts : ℕ → Query) (n : ℕ) (cache : QueryCache HashSpec) :
    ∀ z ∈ support ((lazySearch accept pts n).run cache), Shape accept n z.1 := by
  induction n generalizing pts cache with
  | zero =>
    intro z hz
    rw [lazySearch_zero, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro z hz
    rw [lazySearch_succ, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, -, hz⟩ := hz
    by_cases hy : accept w.1
    · rw [if_pos hy, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨by simp, by simpa using hy, by simp, by simp⟩
    · rw [if_neg hy, StateT.run_map, support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ z' hz'
      refine ⟨?_, h2, ?_, ?_⟩
      · intro y hy'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact hy
        · exact h1 y hy'
      · intro h
        exact Nat.succ_lt_succ (h3 h)
      · intro h
        exact congrArg Nat.succ (h4 h)

/-- The lazy search keeps every entry of the table. -/
theorem lazySearch_extends (pts : ℕ → Query) (n : ℕ) (cache : QueryCache HashSpec) :
    ∀ z ∈ support ((lazySearch accept pts n).run cache), ∀ q y, cache q = some y → z.2 q = some y := by
  induction n generalizing pts cache with
  | zero =>
    intro z hz q y h
    rw [lazySearch_zero, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | succ n ih =>
    intro z hz q y h
    rw [lazySearch_succ, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw' := (oracle_step _ cache w hw).2.1 q y h
    by_cases hy : accept w.1
    · rw [if_pos hy, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hw'
    · rw [if_neg hy, StateT.run_map, support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact ih _ _ z' hz' q y hw'

/-- After the lazy search the table holds the transcript at the inputs tried. -/
theorem lazySearch_holds (pts : ℕ → Query) (n : ℕ) (cache : QueryCache HashSpec) :
    ∀ z ∈ support ((lazySearch accept pts n).run cache),
      ∀ j (hj : j < (answers z.1).length), z.2 (pts j) = some (answers z.1)[j] := by
  induction n generalizing pts cache with
  | zero =>
    intro z hz j hj
    rw [lazySearch_zero, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact absurd hj (by simp [answers])
  | succ n ih =>
    intro z hz j hj
    rw [lazySearch_succ, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw0 := (oracle_step _ cache w hw).1
    by_cases hy : accept w.1
    · rw [if_pos hy, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have hj0 : j = 0 := by
        simp [answers] at hj
        omega
      subst hj0
      simpa [answers] using hw0
    · rw [if_neg hy, StateT.run_map, support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      cases j with
      | zero =>
        have h0 := lazySearch_extends accept _ n w.2 z' hz' _ _ hw0
        simpa [answers, reject] using h0
      | succ j =>
        have hj' : j < (answers z'.1).length := by
          simp [answers, reject] at hj
          simp [answers]
          omega
        have hj1 := ih (fun c => pts (c + 1)) w.2 z' hz' j hj'
        simpa [answers, reject] using hj1

/-- After the lazy search every entry of the table is an old entry or the answer of a try. -/
theorem lazySearch_new (pts : ℕ → Query) (n : ℕ) (cache : QueryCache HashSpec) :
    ∀ z ∈ support ((lazySearch accept pts n).run cache), ∀ q y, z.2 q = some y →
      cache q = some y ∨ ∃ j, ∃ hj : j < (answers z.1).length, q = pts j ∧ y = (answers z.1)[j] := by
  induction n generalizing pts cache with
  | zero =>
    intro z hz q y h
    rw [lazySearch_zero, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl h
  | succ n ih =>
    intro z hz q y h
    rw [lazySearch_succ, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hnew := (oracle_step _ cache w hw).2.2
    by_cases hy : accept w.1
    · rw [if_pos hy, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rcases hnew q y h with hold | ⟨rfl, rfl⟩
      · exact Or.inl hold
      · exact Or.inr ⟨0, by simp [answers], rfl, by simp [answers]⟩
    · rw [if_neg hy, StateT.run_map, support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      rcases ih (fun c => pts (c + 1)) w.2 z' hz' q y h with hold | ⟨j, hj, rfl, rfl⟩
      · rcases hnew q y hold with hold' | ⟨rfl, rfl⟩
        · exact Or.inl hold'
        · exact Or.inr ⟨0, by simp [answers, reject], rfl, by simp [answers, reject]⟩
      · exact Or.inr ⟨j + 1, by simpa [answers, reject] using hj, rfl, by simp [answers, reject]⟩

end Search

/-! ### The interface -/

/-- A one-time key with the value it signs: the layer, the index of the key in its layer (the 40-bit field of
the ODIG input), the 128-bit signed value. -/
abbrev LKey : Type := Fin Spec.LAYERS × BitVec 40 × BitVec 128

/-- The ODIG input of try `c` of the layer search of `k`. -/
def lpts (k : LKey) (c : ℕ) : Query := Spec.odigQuery k.1 k.2.1 (BitVec.ofNat 64 c) k.2.2

/-- The acceptance test of the layer of `k`. -/
abbrev LAccept (k : LKey) : BitVec 256 → Prop := Spec.LayerAccept (Spec.layer k.1)

/-- The search inputs of two keys (with their signed values) never coincide. -/
theorem lpts_key {k k' : LKey} {c c' : ℕ} (h : lpts k c = lpts k' c') : k = k' := by
  obtain ⟨h1, h2, -, h4⟩ := Spec.odigQuery_injective h
  exact Prod.ext h1 (Prod.ext h2 h4)

/-- The operations of the layer-digest component. -/
inductive LOp where
  /-- A hash call routed to the layer-digest oracle, with the value that the addressed key signs (if any). -/
  | probe (q : Query) (M : Option (BitVec 128))
  /-- The honest layer search of a one-time key for a signed value. -/
  | request (k : LKey)

/-- What each operation returns: the answer of the call; the transcript of the search (the rejected answers
in the order of the tries and the accepted answer, `none` at the cutoff). -/
def LayerSpec : OracleSpec LOp
  | .probe _ _ => BitVec 256
  | .request _ => Transcript

/-! ### The component -/

/-- The state of the layer-digest component. -/
structure LState where
  /-- The table of the layer-digest oracle. -/
  table : QueryCache HashSpec
  /-- The stored transcript of every search run so far. -/
  done : LKey → Option Transcript
  /-- The flag (event (B3)): a fresh answer to a probe had the 128 pinned bits of the accepted answer of the
  search it was tested against. -/
  hit : Bool
  /-- The probes, most recent first, repetitions included. -/
  probes : List Query
  /-- The fresh answers given to probes: input, answer, and the key the answer was tested against (if any),
  most recent first. -/
  fresh : List (Query × BitVec 256 × Option LKey)

/-- Nothing asked, no search run. -/
def LState.init : LState := ⟨∅, fun _ => none, false, [], []⟩

/-- The key a probe is tested against: the layer and key index that the input addresses (any counter, any
signed value inside the input) with the signed value supplied by the caller. -/
def target (q : Query) (M : Option (BitVec 128)) : Option LKey :=
  match Spec.parseOdig q, M with
  | some f, some M => some (f.1, f.2.1, M)
  | _, _ => none

/-- A probe with a target is an ODIG input addressed to the layer and key index of the target. -/
theorem target_some {q : Query} {M : Option (BitVec 128)} {k : LKey} (h : target q M = some k) :
    ∃ (c : BitVec 64) (M' : BitVec 128), q = Spec.odigQuery k.1 k.2.1 c M' := by
  unfold target at h
  cases hp : Spec.parseOdig q with
  | none => simp [hp] at h
  | some f =>
    cases M with
    | none => simp [hp] at h
    | some M =>
      simp only [hp, Option.some.injEq] at h
      subst h
      exact ⟨f.2.2.1, f.2.2.2, Spec.parseOdig_sound hp⟩

/-- A probe with a target is of ODIG class. -/
theorem target_class {q : Query} {M : Option (BitVec 128)} {k : LKey} (h : target q M = some k) :
    Spec.classOf q = some .odig := by
  obtain ⟨c, M', rfl⟩ := target_some h
  exact Spec.classOf_odig _ _ _ _

/-- The test: the answer `y` has the 128 pinned bits of the accepted answer of the transcript `t` (never, when
the search failed). -/
def hits (t : Transcript) (y : BitVec 256) : Bool :=
  match t.2 with
  | some a => decide (Spec.T128 y = Spec.T128 a)
  | none => false

/-- Make sure the search of `k` has been run: a stored transcript is returned; otherwise the search of cutoff
`n` is run against the lazy oracle on the table and its transcript is stored. -/
def ensure (n : ℕ) (k : LKey) (s : LState) : ProbComp (Transcript × LState) :=
  match s.done k with
  | some t => pure (t, s)
  | none =>
    (fun z : Transcript × QueryCache HashSpec =>
        (z.1, ({ s with table := z.2, done := Function.update s.done k (some z.1) } : LState))) <$>
      (lazySearch (LAccept k) (lpts k) n).run s.table

/-- Answer a probe by the lazy oracle on the table. The probe is logged; a fresh answer is logged with the key
it is tested against, and raises the flag when the test `hits` succeeds. -/
def answer (q : Query) (ko : Option (LKey × Transcript)) (s : LState) : ProbComp (BitVec 256 × LState) :=
  match s.table q with
  | some y => pure (y, { s with probes := q :: s.probes })
  | none => ($ᵗ BitVec 256) >>= fun y => pure (y, { s with
      table := s.table.cacheQuery q y
      hit := s.hit || ko.elim false fun kt => hits kt.2 y
      probes := q :: s.probes
      fresh := (q, y, ko.map Prod.fst) :: s.fresh })

/-- A probe: the search of the target first (if there is one), then `answer`. -/
def probeStep (n : ℕ) (q : Query) (M : Option (BitVec 128)) (s : LState) : ProbComp (BitVec 256 × LState) :=
  match target q M with
  | none => answer q none s
  | some k => ensure n k s >>= fun z => answer q (some (k, z.1)) z.2

/-- **The layer-digest component** (cutoff `n`). -/
def layer (n : ℕ) : QueryImpl LayerSpec (StateT LState ProbComp)
  | .probe q M => fun s => probeStep n q M s
  | .request k => fun s => ensure n k s

theorem layer_probe (n : ℕ) (q : Query) (M : Option (BitVec 128)) (s : LState) :
    (layer n (.probe q M)).run s = probeStep n q M s := rfl

theorem layer_request (n : ℕ) (k : LKey) (s : LState) : (layer n (.request k)).run s = ensure n k s := rfl

/-! ### What the steps do -/

/-- What `ensure` can return and do: the stored transcript and nothing; or a transcript of the lazy search,
stored, with the table after the search. -/
theorem ensure_support {n : ℕ} {k : LKey} {s : LState} {z : Transcript × LState}
    (hz : z ∈ support (ensure n k s)) :
    (s.done k = some z.1 ∧ z.2 = s) ∨
      (s.done k = none ∧ ∃ w ∈ support ((lazySearch (LAccept k) (lpts k) n).run s.table),
        z.1 = w.1 ∧ z.2 = { s with table := w.2, done := Function.update s.done k (some w.1) }) := by
  unfold ensure at hz
  cases hd : s.done k with
  | some t =>
    simp only [hd, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hd, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact Or.inr ⟨rfl, w, hw, rfl, rfl⟩

/-- What `answer` can return and do. -/
theorem answer_support {q : Query} {ko : Option (LKey × Transcript)} {s : LState} {z : BitVec 256 × LState}
    (hz : z ∈ support (answer q ko s)) :
    (s.table q = some z.1 ∧ z.2 = { s with probes := q :: s.probes }) ∨
      (s.table q = none ∧ z.2 = { s with
        table := s.table.cacheQuery q z.1
        hit := s.hit || ko.elim false fun kt => hits kt.2 z.1
        probes := q :: s.probes
        fresh := (q, z.1, ko.map Prod.fst) :: s.fresh }) := by
  unfold answer at hz
  cases hq : s.table q with
  | some y =>
    simp only [hq, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hq, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact Or.inr ⟨rfl, rfl⟩

/-- `ensure` returns the transcript that is stored afterwards, and touches neither the flag nor the logs. -/
theorem ensure_spec {n : ℕ} {k : LKey} {s : LState} :
    ∀ z ∈ support (ensure n k s),
      z.2.done k = some z.1 ∧ z.2.hit = s.hit ∧ z.2.probes = s.probes ∧ z.2.fresh = s.fresh := by
  intro z hz
  rcases ensure_support hz with ⟨hd, hz2⟩ | ⟨-, w, -, hz1, hz2⟩
  · rw [hz2]
    exact ⟨hd, rfl, rfl, rfl⟩
  · rw [hz2]
    refine ⟨?_, rfl, rfl, rfl⟩
    change Function.update s.done k (some w.1) k = some z.1
    rw [Function.update_self, hz1]

/-- A stored transcript is never changed by `ensure`. -/
theorem ensure_done_mono {n : ℕ} {k : LKey} {s : LState} :
    ∀ z ∈ support (ensure n k s), ∀ k' t, s.done k' = some t → z.2.done k' = some t := by
  intro z hz k' t hk'
  rcases ensure_support hz with ⟨-, hz2⟩ | ⟨hd, w, -, -, hz2⟩
  · rw [hz2]
    exact hk'
  · rw [hz2]
    change Function.update s.done k (some w.1) k' = some t
    have hne : k' ≠ k := by
      rintro rfl
      rw [hd] at hk'
      cases hk'
    rw [Function.update_of_ne hne]
    exact hk'

/-- No table entry is changed by `ensure`. -/
theorem ensure_table_mono {n : ℕ} {k : LKey} {s : LState} :
    ∀ z ∈ support (ensure n k s), ∀ q y, s.table q = some y → z.2.table q = some y := by
  intro z hz q y hq
  rcases ensure_support hz with ⟨-, hz2⟩ | ⟨-, w, hw, -, hz2⟩
  · rw [hz2]
    exact hq
  · rw [hz2]
    exact lazySearch_extends (LAccept k) (lpts k) n s.table w hw q y hq

/-! ### The rate -/

/-- What a probe is charged for the layer-digest match: `2^-128` if it is of ODIG class, nothing otherwise. -/
noncomputable def layerRate (q : Query) : ℝ≥0∞ :=
  if Spec.classOf q = some .odig then ((2 : ℝ≥0∞) ^ 128)⁻¹ else 0

/-- A uniform answer has the pinned bits of a fixed answer with probability `2^-128`. -/
theorem prob_pinned (a : BitVec 256) :
    Pr[fun y : BitVec 256 => Spec.T128 y = Spec.T128 a | $ᵗ BitVec 256] = ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  BlindRates.prob_extract 128 128 (Spec.T128 a)

/-- **The conditional rate of the flag at an answered probe.** From an unflagged state, answering a probe
raises the flag with probability at most `layerRate q` (a target is only supplied for an ODIG input). -/
theorem answer_rate (q : Query) (ko : Option (LKey × Transcript)) (s : LState) (h0 : s.hit = false)
    (hk : ko ≠ none → Spec.classOf q = some .odig) :
    Pr[fun z => z.2.hit = true | answer q ko s] ≤ layerRate q := by
  unfold answer
  cases hq : s.table q with
  | some y =>
    refine le_trans (le_of_eq (probEvent_eq_zero fun z hz hf => ?_)) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rw [h0] at hf
    cases hf
  | none =>
    simp only [bind_pure_comp, probEvent_map]
    cases ko with
    | none =>
      refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hf => ?_)) zero_le
      change (s.hit || false) = true at hf
      rw [h0] at hf
      cases hf
    | some kt =>
      have hc : Spec.classOf q = some .odig := hk (by simp)
      unfold layerRate
      rw [if_pos hc]
      cases ht : kt.2.2 with
      | none =>
        refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hf => ?_)) zero_le
        change (s.hit || hits kt.2 y) = true at hf
        rw [h0, hits, ht] at hf
        cases hf
      | some a =>
        rw [← prob_pinned a]
        refine probEvent_mono fun y _ hf => ?_
        change (s.hit || hits kt.2 y) = true at hf
        rw [h0, hits, ht] at hf
        simpa using hf

/-- **The conditional rate of the flag at a probe.** -/
theorem probeStep_rate (n : ℕ) (q : Query) (M : Option (BitVec 128)) (s : LState) (h0 : s.hit = false) :
    Pr[fun z => z.2.hit = true | probeStep n q M s] ≤ layerRate q := by
  unfold probeStep
  cases ht : target q M with
  | none => exact answer_rate q none s h0 fun h => absurd rfl h
  | some k =>
    simp only []
    rw [probEvent_bind_eq_expectedValue]
    refine expectedValue_le_of_support fun z hz => ?_
    exact answer_rate q (some (k, z.1)) z.2 ((ensure_spec z hz).2.1.trans h0) fun _ => target_class ht

/-- A search never raises the flag. -/
theorem ensure_rate (n : ℕ) (k : LKey) (s : LState) (h0 : s.hit = false) :
    Pr[fun z => z.2.hit = true | ensure n k s] = 0 :=
  probEvent_eq_zero fun z hz hf => by
    rw [(ensure_spec z hz).2.1, h0] at hf
    cases hf

/-- A probe logs itself. -/
theorem probeStep_probes {n : ℕ} {q : Query} {M : Option (BitVec 128)} {s : LState} :
    ∀ z ∈ support (probeStep n q M s), z.2.probes = q :: s.probes := by
  intro z hz
  unfold probeStep at hz
  cases ht : target q M with
  | none =>
    rw [ht] at hz
    rcases answer_support hz with ⟨-, hz2⟩ | ⟨-, hz2⟩ <;> rw [hz2]
  | some k =>
    rw [ht] at hz
    simp only [mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hp := (ensure_spec w hw).2.2.1
    rcases answer_support hz with ⟨-, hz2⟩ | ⟨-, hz2⟩ <;> rw [hz2] <;> exact congrArg (q :: ·) hp

/-! ### The whole run: the bound -/

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

theorem par_inl (hb : QueryImpl Base (StateT S ProbComp)) (n : ℕ) (b : ι) (s : S) (d : LState) :
    ((hb.parallelStateT (layer n)) (.inl b)).run (s, d) =
      (fun z : Base.Range b × S => (z.1, (z.2, d))) <$> (hb b).run s := rfl

theorem par_inr (hb : QueryImpl Base (StateT S ProbComp)) (n : ℕ) (op : LOp) (s : S) (d : LState) :
    ((hb.parallelStateT (layer n)) (.inr op)).run (s, d) =
      (fun z : LayerSpec.Range op × LState => (z.1, (s, z.2))) <$> (layer n op).run d := rfl

/-- The query that a step of the game logs as a probe of the layer-digest component. -/
def lprobeOf : ι ⊕ LOp → Option Query
  | .inr (.probe q _) => some q
  | _ => none

/-- Every step logs exactly its probe. -/
theorem probes_log (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (q : ι ⊕ LOp) (st : S × LState) :
    ∀ x ∈ support (((hb.parallelStateT (layer n)) q).run st),
      x.2.2.probes = SecBase.PublicTrace.extend (spec := Base + LayerSpec) lprobeOf q st.2.probes := by
  obtain ⟨s, d⟩ := st
  intro x hx
  rcases q with b | (⟨q', M⟩ | k)
  · rw [par_inl, support_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rfl
  · rw [par_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact probeStep_probes w hw
  · rw [par_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact (ensure_spec w hw).2.2.1

/-- The conditional rate of the flag at every step of the game. -/
theorem hit_rate_run (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (q : ι ⊕ LOp) (st : S × LState)
    (h0 : ¬ st.2.hit = true) :
    Pr[fun x => x.2.2.hit = true | ((hb.parallelStateT (layer n)) q).run st] ≤
      SecBase.PublicTrace.charge (spec := Base + LayerSpec) lprobeOf layerRate q st := by
  obtain ⟨s, d⟩ := st
  have hd : d.hit = false := by simpa using h0
  rcases q with b | (⟨q', M⟩ | k)
  · rw [par_inl, probEvent_map]
    exact le_trans (le_of_eq (probEvent_eq_zero fun w _ hf => h0 hf)) zero_le
  · rw [par_inr, probEvent_map]
    exact probeStep_rate n q' M d hd
  · rw [par_inr, probEvent_map]
    exact le_trans (le_of_eq (ensure_rate n k d hd)) zero_le

/-- **The layer-digest match is charged `2^-128` per probe of ODIG class.** For every handler `hb` of the rest
of the game, every program over `Base + LayerSpec` and every state `s` of the rest: the flag `hit` of the
layer-digest component is raised with probability at most the expected sum of `layerRate` over the probes it
logged. -/
theorem layer_charged (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + LayerSpec) α) (s : S) :
    Pr[fun z => z.2.2.hit = true |
        (simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init))
        (fun z => (z.2.2.probes.map layerRate).sum) := by
  have h1 := AdvanceLedger.flag_le_sumRisk (hb.parallelStateT (layer n))
    (fun st : S × LState => st.2.hit = true)
    (SecBase.PublicTrace.charge (spec := Base + LayerSpec) lprobeOf layerRate)
    (fun _ => True) (fun _ _ _ _ _ => trivial) (fun q st _ h0 => hit_rate_run n hb q st h0)
    p (s, LState.init) trivial (by simp [LState.init])
  have h3 := AdvanceLedger.expected_log (hb.parallelStateT (layer n)) (fun st : S × LState => st.2.probes)
    (lprobeOf (ι := ι)) (probes_log n hb) layerRate p (s, LState.init)
  have hnil : ((LState.init.probes).map layerRate).sum = 0 := by simp [LState.init]
  rw [h3]
  change _ ≤ _ + ((LState.init.probes).map layerRate).sum
  rw [hnil, add_zero]
  exact h1

end Run

/-! ### The invariant -/

/-- The state `s` of the layer-digest component is as a run from `LState.init` with cutoff `n` leaves it. -/
structure LOrigin (n : ℕ) (s : LState) : Prop where
  /-- A stored transcript has the shape of a search of cutoff `n` with the test of its layer, and the table
  holds it at the inputs tried. -/
  stored : ∀ k t, s.done k = some t → Shape (LAccept k) n t ∧
    ∀ j (hj : j < (answers t).length), s.table (lpts k j) = some (answers t)[j]
  /-- A table entry is the answer of a try of a stored search, or a logged fresh answer to a probe. -/
  origin : ∀ q y, s.table q = some y →
    (∃ k t, s.done k = some t ∧ ∃ j, ∃ hj : j < (answers t).length, q = lpts k j ∧ y = (answers t)[j]) ∨
      ∃ ko, (q, y, ko) ∈ s.fresh
  /-- A logged fresh answer with a key: its input is an ODIG input addressed to the layer and key index of
  that key, the search of the key is stored, and unless the flag is up the answer failed the test against it. -/
  tested : ∀ q y k, (q, y, some k) ∈ s.fresh →
    (∃ (c : BitVec 64) (M' : BitVec 128), q = Spec.odigQuery k.1 k.2.1 c M') ∧
      ∃ t, s.done k = some t ∧ (s.hit = false → hits t y = false)
  /-- A logged fresh answer is in the table (the lazy oracle never changes an entry). -/
  kept : ∀ q y ko, (q, y, ko) ∈ s.fresh → s.table q = some y

theorem lorigin_init (n : ℕ) : LOrigin n LState.init where
  stored := fun _ _ h => by cases h
  origin := fun _ _ h => by cases h
  tested := fun _ _ _ h => by cases h
  kept := fun _ _ _ h => by cases h

/-- `ensure` keeps the invariant. -/
theorem lorigin_ensure {n : ℕ} {k : LKey} {s : LState} (h : LOrigin n s) :
    ∀ z ∈ support (ensure n k s), LOrigin n z.2 := by
  intro z hz
  rcases ensure_support hz with ⟨-, hz2⟩ | ⟨hd, w, hw, -, hz2⟩
  · rw [hz2]
    exact h
  · have hext := lazySearch_extends (LAccept k) (lpts k) n s.table w hw
    rw [hz2]
    refine ⟨fun k' t hk' => ?_, fun q y hq => ?_, fun q y k' hf => ?_, fun q y ko hf => hext q y (h.kept q y ko hf)⟩
    · change Function.update s.done k (some w.1) k' = some t at hk'
      by_cases hkk : k' = k
      · subst hkk
        rw [Function.update_self, Option.some_inj] at hk'
        subst hk'
        exact ⟨lazySearch_shape (LAccept k') (lpts k') n s.table w hw,
          lazySearch_holds (LAccept k') (lpts k') n s.table w hw⟩
      · rw [Function.update_of_ne hkk] at hk'
        exact ⟨(h.stored k' t hk').1, fun j hj => hext _ _ ((h.stored k' t hk').2 j hj)⟩
    · change w.2 q = some y at hq
      rcases lazySearch_new (LAccept k) (lpts k) n s.table w hw q y hq with hold | ⟨j, hj, hqj, hyj⟩
      · rcases h.origin q y hold with ⟨k', t, hk', hrest⟩ | hf
        · have hne : k' ≠ k := by
            rintro rfl
            rw [hd] at hk'
            cases hk'
          exact Or.inl ⟨k', t, by
            change Function.update s.done k (some w.1) k' = some t
            rw [Function.update_of_ne hne]
            exact hk', hrest⟩
        · exact Or.inr hf
      · exact Or.inl ⟨k, w.1, by
          change Function.update s.done k (some w.1) k = some w.1
          rw [Function.update_self], j, hj, hqj, hyj⟩
    · obtain ⟨hq, t, hk', ht⟩ := h.tested q y k' hf
      have hne : k' ≠ k := by
        rintro rfl
        rw [hd] at hk'
        cases hk'
      exact ⟨hq, t, by
        change Function.update s.done k (some w.1) k' = some t
        rw [Function.update_of_ne hne]
        exact hk', ht⟩

/-- `answer` keeps the invariant, when the key it tests against (if any) is the target of the probe and its
transcript is the stored one. -/
theorem lorigin_answer {n : ℕ} {q : Query} {ko : Option (LKey × Transcript)} {s : LState}
    (h : LOrigin n s)
    (hko : ∀ kt, ko = some kt → s.done kt.1 = some kt.2 ∧
      ∃ (c : BitVec 64) (M' : BitVec 128), q = Spec.odigQuery kt.1.1 kt.1.2.1 c M') :
    ∀ z ∈ support (answer q ko s), LOrigin n z.2 := by
  intro z hz
  rcases answer_support hz with ⟨-, hz2⟩ | ⟨hq, hz2⟩
  · rw [hz2]
    exact ⟨h.stored, h.origin, h.tested, h.kept⟩
  · have hmono : ∀ q' y', s.table q' = some y' → s.table.cacheQuery q z.1 q' = some y' := by
      intro q' y' hq'
      have hne : q' ≠ q := by
        rintro rfl
        rw [hq] at hq'
        cases hq'
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hq'
    rw [hz2]
    refine ⟨fun k t hk => ⟨(h.stored k t hk).1, fun j hj => hmono _ _ ((h.stored k t hk).2 j hj)⟩,
      fun q' y' hq' => ?_, fun q' y' k hf => ?_, fun q' y' ko' hf => ?_⟩
    · change s.table.cacheQuery q z.1 q' = some y' at hq'
      by_cases heq : q' = q
      · subst heq
        rw [QueryCache.cacheQuery_self, Option.some_inj] at hq'
        subst hq'
        exact Or.inr ⟨ko.map Prod.fst, List.mem_cons_self⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hq'
        rcases h.origin q' y' hq' with hs | ⟨ko', hf⟩
        · exact Or.inl hs
        · exact Or.inr ⟨ko', List.mem_cons_of_mem _ hf⟩
    · change (q', y', some k) ∈ (q, z.1, ko.map Prod.fst) :: s.fresh at hf
      change _ ∧ ∃ t, s.done k = some t ∧
        ((s.hit || ko.elim false fun kt => hits kt.2 z.1) = false → hits t y' = false)
      rcases List.mem_cons.mp hf with heq | hf
      · obtain ⟨rfl, rfl, hko'⟩ := Prod.mk.inj heq |>.imp id fun h => Prod.mk.inj h
        cases ko with
        | none => cases hko'
        | some kt =>
          have hk : k = kt.1 := (Option.some.inj hko').symm ▸ rfl
          subst hk
          obtain ⟨hdone, hform⟩ := hko kt rfl
          refine ⟨hform, kt.2, hdone, fun hflag => ?_⟩
          have : (s.hit || hits kt.2 z.1) = false := hflag
          exact (Bool.or_eq_false_iff.mp this).2
      · obtain ⟨hform, t, hk, ht⟩ := h.tested q' y' k hf
        exact ⟨hform, t, hk, fun hflag => ht (Bool.or_eq_false_iff.mp hflag).1⟩
    · change (q', y', ko') ∈ (q, z.1, ko.map Prod.fst) :: s.fresh at hf
      change s.table.cacheQuery q z.1 q' = some y'
      rcases List.mem_cons.mp hf with heq | hf
      · obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj heq |>.imp id fun h => Prod.mk.inj h
        exact QueryCache.cacheQuery_self _ _ _
      · exact hmono _ _ (h.kept q' y' ko' hf)

/-- Every operation of the component keeps the invariant. -/
theorem lorigin_op (n : ℕ) (op : LOp) (d : LState) (h : LOrigin n d) :
    ∀ z ∈ support ((layer n op).run d), LOrigin n z.2 := by
  cases op with
  | request k => exact lorigin_ensure h
  | probe q M =>
    intro z hz
    rw [layer_probe] at hz
    unfold probeStep at hz
    cases ht : target q M with
    | none =>
      rw [ht] at hz
      exact lorigin_answer h (fun kt hkt => by cases hkt) z hz
    | some k =>
      rw [ht] at hz
      simp only [mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      refine lorigin_answer (lorigin_ensure h w hw) (fun kt hkt => ?_) z hz
      obtain rfl := Option.some.inj hkt
      exact ⟨(ensure_spec w hw).1, target_some ht⟩

/-! ### Reading the invariant -/

/-- **A logged fresh answer with a key failed its test** (no flag): the search of the key is stored, and if it
succeeded, the pinned bits of the answer differ from those of its accepted answer. -/
theorem LOrigin.tested_ne {n : ℕ} {s : LState} (h : LOrigin n s) (hflag : s.hit = false) {q : Query}
    {y : BitVec 256} {k : LKey} (hf : (q, y, some k) ∈ s.fresh) :
    ∃ t, s.done k = some t ∧ ∀ a, t.2 = some a → Spec.T128 y ≠ Spec.T128 a := by
  obtain ⟨-, t, hk, ht⟩ := h.tested q y k hf
  refine ⟨t, hk, fun a ha heq => ?_⟩
  have hh := ht hflag
  rw [hits, ha] at hh
  simp [heq] at hh

/-! ### The whole run: the invariant -/

section RunInvariant

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- A property of the layer-digest state that every operation keeps is kept by every step of the game. -/
theorem layer_step (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (I : LState → Prop)
    (hI : ∀ op d, I d → ∀ z ∈ support ((layer n op).run d), I z.2) (q : ι ⊕ LOp) (st : S × LState)
    (h : I st.2) : ∀ x ∈ support (((hb.parallelStateT (layer n)) q).run st), I x.2.2 := by
  obtain ⟨s, d⟩ := st
  intro x hx
  rcases q with b | op
  · rw [par_inl, support_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    exact h
  · rw [par_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hI op d h w hw

/-- **Every final state of the game satisfies the invariant**, for every handler `hb` of the rest of the game
and every program. -/
theorem origin_run (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + LayerSpec) α) (s : S) :
    ∀ z ∈ support ((simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init)), LOrigin n z.2.2 :=
  TapeOrigin.run_invariant (hb.parallelStateT (layer n)) (fun st : S × LState => LOrigin n st.2)
    (layer_step n hb (LOrigin n) (lorigin_op n)) p (s, LState.init) (lorigin_init n)

end RunInvariant

end ShrincsGolfCandidate.BigRung.Sec.LayerDigest

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.lazySearch_shape
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.lazySearch_holds
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.lazySearch_new
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.answer_rate
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.probeStep_rate
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.layer_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.lorigin_ensure
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.lorigin_answer
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.LOrigin.tested_ne
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerDigest.origin_run
