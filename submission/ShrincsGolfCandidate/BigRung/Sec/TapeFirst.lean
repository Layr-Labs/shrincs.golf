/-
GAME stream, hop H3 (`big/HOPS.md`, section 2, and finding 4 of section 4): the first signing request of ONE
message against the contract's lazy oracle. The signer's whole retry search is replaced by a programmed outcome;
the two requests are identical until the WIDE flag.

For a message `m`, a cutoff `n ≤ 2^56` and a randomizer `R`, the search asks the MDIG inputs
`pts m R c = mdigQuery c R m`, `c = 0, 1, …`, and stops at the first accepted answer or after `n` tries.

* `first`: draw `R`, run the search against the lazy oracle (`TapeSearch.lazySearch`), continue.
* `programmed`: draw `R`, draw the outcome of a search on fresh answers (`TapeSearch.freshSearch`), OVERWRITE the
  cache at the points tried with it (`TapeSearch.install`), continue.
* `Wide m cache R`: some entry of the cache is an MDIG input with this randomizer and this message, whatever its
  counter.
* `first_eq_programmed_of_not_wide`: for a randomizer that is not `Wide`, the two requests are the same
  computation.
* `prob_wide_le`: a uniform randomizer is `Wide` with probability at most `priorCount m prior * 2^-128`, where
  `priorCount` counts the earlier queries that are MDIG inputs of `m` (one earlier call carries one randomizer).
* `first_le_programmed`, `programmed_le_first`: identical until the flag, both directions, for every
  continuation and every event, with the rate of the flag as an additive term.
* `first_eq_programmed_unflagged`, `first_le_programmed_or_wide`: the same with the flag in the event (equality
  on the runs whose randomizer is not `Wide`; "event" against "event or flag"); `first_le_programmed_of_flag`:
  the step form for a game that carries the flag in its state.
* `programmed_row`: in `programmed` the accepted answer may be a row drawn before the randomizer and the search
  (the form that hop H4 front-loads).
* `total_count`, `total_count_mdig`: over any finite set of messages the prior counts add up to at most the
  number of earlier queries (of MDIG class): each earlier call is charged for at most one message.

The `_at` forms ask only that the cached MDIG inputs of `m` be in `prior` (calls of other classes and of other
messages need not be logged).

Two things this file does NOT say.
* The randomizer is drawn here directly as a uniform 128-bit value. In the game it is the 128 low bits of a
  private oracle answer (the RAND call, which hop H2 makes uniform and independent); that link is not made here.
* The narrow flag "the accepted point was asked before" is NOT sufficient for this overwriting hop. `programmed`
  draws a fresh answer for every point it tries and overwrites the cache there, whereas `first` reads a cached
  point. An earlier call at a point that the search then rejects (same randomizer and message, a counter below
  the accepted one) separates the two requests although the accepted point is new. The flag has to be `Wide`
  (any counter); its rate is still `2^-128` per earlier call, because one call carries one randomizer.
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeSearch
import ShrincsGolfCandidate.BigRung.Spec.Parse

namespace ShrincsGolfCandidate.BigRung.Sec.TapeFirst

open ShrincsGolf OracleComp OracleSpec ENNReal
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch

set_option backward.isDefEq.respectTransparency false

/-! ### The points of one search -/

/-- The MDIG input of try `c` of the search of message `m` with randomizer `R`. -/
def pts (m : Message) (R : BitVec 128) (c : ℕ) : Query := Spec.mdigQuery (BitVec.ofNat 56 c) R m

/-- The tries below a cutoff `n ≤ 2^56` are pairwise different oracle inputs (the counter field has 56 bits;
`Spec.mdigQuery_injective` is the parser round trip). -/
theorem pts_injOn (m : Message) (R : BitVec 128) {n : ℕ} (hn : n ≤ 2 ^ 56) :
    Set.InjOn (pts m R) (Set.Iio n) := by
  intro i hi j hj h
  have hi' : i < 2 ^ 56 := lt_of_lt_of_le hi hn
  have hj' : j < 2 ^ 56 := lt_of_lt_of_le hj hn
  have hc := congrArg BitVec.toNat (Spec.mdigQuery_injective h).1
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hc

/-! ### Earlier calls relevant to a message -/

/-- An oracle input is relevant to the message `m` when it is an MDIG input of `m`, whatever its counter and
its randomizer. -/
def relevant (m : Message) (q : Query) : Prop := ∃ c R, Spec.mdigQuery c R m = q

/-- Every point of a search of `m` is relevant to `m`. -/
theorem pts_relevant (m : Message) (R : BitVec 128) (c : ℕ) : relevant m (pts m R c) := ⟨_, _, rfl⟩

/-- A query is relevant to at most one message. -/
theorem relevant_unique {m m' : Message} {q : Query} (h : relevant m q) (h' : relevant m' q) : m = m' := by
  obtain ⟨c, R, rfl⟩ := h
  obtain ⟨c', R', h'⟩ := h'
  exact (Spec.mdigQuery_injective h').2.2.symm

/-- A relevant query is of MDIG class. -/
theorem relevant_class {m : Message} {q : Query} (h : relevant m q) : Spec.classOf q = some .mdig := by
  obtain ⟨c, R, rfl⟩ := h
  exact Spec.classOf_mdig c R m

/-- Relevance is read off the MDIG parser. -/
theorem relevant_iff_parse (m : Message) (q : Query) :
    relevant m q ↔ (Spec.parseMdig q).map (fun f => f.2.2) = some m := by
  constructor
  · rintro ⟨c, R, rfl⟩
    rw [Spec.parseMdig_encode]
    rfl
  · intro h
    obtain ⟨f, hf, hm⟩ := Option.map_eq_some_iff.mp h
    exact ⟨f.1, f.2.1, by rw [← hm]; exact (Spec.parseMdig_sound hf).symm⟩

/-- Relevance is decided by the MDIG parser. -/
instance relevantDecidable (m : Message) : DecidablePred (relevant m) := fun q =>
  decidable_of_iff _ (relevant_iff_parse m q).symm

/-- The number of earlier queries that are relevant to `m`, repetitions included. -/
def priorCount (m : Message) (prior : List Query) : ℕ :=
  (prior.filter fun q => decide (relevant m q)).length

theorem priorCount_nil (m : Message) : priorCount m [] = 0 := rfl

theorem priorCount_cons (m : Message) (q : Query) (qs : List Query) :
    priorCount m (q :: qs) = (if relevant m q then 1 else 0) + priorCount m qs := by
  by_cases h : relevant m q <;> simp [priorCount, h, Nat.add_comm]

/-- A repeated MDIG input of the message counts twice; an MDIG input of another message and a RAND input of
the message do not count. -/
example : priorCount 7
    [Spec.mdigQuery 3 5 7, Spec.mdigQuery 0 0 8, Spec.mdigQuery 3 5 7, Spec.randQuery 1 7] = 2 := by
  decide

/-! ### The WIDE flag and its rate -/

/-- The WIDE flag of a first request of `m` with randomizer `R`: some entry of the cache is an MDIG input with
this randomizer and this message, whatever its counter. -/
def Wide (m : Message) (cache : QueryCache HashSpec) (R : BitVec 128) : Prop :=
  ∃ c : BitVec 56, cache (Spec.mdigQuery c R m) ≠ none

/-- The flag as a decidable predicate, for a game that stores it as a Boolean. Classical on purpose: the flag
is never evaluated, and with the instance that enumerates the `2^56` counters a definitional-equality check on
`decide (Wide m cache R)` can run into that enumeration (maximum recursion depth). -/
noncomputable instance wideDecidable (m : Message) (cache : QueryCache HashSpec) :
    DecidablePred (Wide m cache) :=
  fun _ => Classical.propDecidable _

/-- A given query is an MDIG input of `m` with a uniform randomizer `R` (and some counter) with probability at
most `2^-128`: one call carries at most one randomizer. -/
theorem prob_carries_le (m : Message) (q : Query) :
    Pr[fun R => ∃ c, Spec.mdigQuery c R m = q | $ᵗ BitVec 128] ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  by_cases h : ∃ R₀ c₀, Spec.mdigQuery c₀ R₀ m = q
  · obtain ⟨R₀, c₀, rfl⟩ := h
    have hone : Pr[= R₀ | $ᵗ BitVec 128] = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
      rw [probOutput_uniformSample, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hone, ← probEvent_eq_eq_probOutput]
    exact probEvent_mono fun R _ ⟨c, hc⟩ => (Spec.mdigQuery_injective hc).2.1
  · have hz : ∀ R, ¬ ∃ c, Spec.mdigQuery c R m = q := fun R ⟨c, hc⟩ => h ⟨R, c, hc⟩
    simp [hz]

/-- Some query of a list is an MDIG input of `m` with a uniform randomizer `R` with probability at most
`priorCount * 2^-128`: only the queries relevant to `m` count. -/
theorem prob_carried_le (m : Message) (prior : List Query) :
    Pr[fun R => ∃ q ∈ prior, ∃ c, Spec.mdigQuery c R m = q | $ᵗ BitVec 128] ≤
      (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  induction prior with
  | nil => simp
  | cons q qs ih =>
    by_cases h : relevant m q
    · rw [priorCount_cons, if_pos h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact (probEvent_or_le _ _ _).trans (add_le_add (prob_carries_le m q) ih)
    · have hn : ∀ R, ¬ ∃ c, Spec.mdigQuery c R m = q := fun R ⟨c, hc⟩ => h ⟨c, R, hc⟩
      rw [priorCount_cons, if_neg h, zero_add]
      simpa only [List.mem_cons, exists_eq_or_imp, hn, false_or] using ih

/-- **Rate of the WIDE flag.** If every cached MDIG input of `m` is in `prior`, a uniform randomizer is `Wide`
with probability at most `priorCount m prior * 2^-128`. -/
theorem prob_wide_le_at (m : Message) (cache : QueryCache HashSpec) (prior : List Query)
    (logged : ∀ c R, cache (Spec.mdigQuery c R m) ≠ none → Spec.mdigQuery c R m ∈ prior) :
    Pr[fun R => Wide m cache R | $ᵗ BitVec 128] ≤
      (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  le_trans (probEvent_mono fun R _ ⟨c, hc⟩ => ⟨_, logged c R hc, c, rfl⟩) (prob_carried_le m prior)

/-- **Rate of the WIDE flag.** If every cached query is in `prior`, a uniform randomizer is `Wide` with
probability at most `priorCount m prior * 2^-128`. -/
theorem prob_wide_le (m : Message) (cache : QueryCache HashSpec) (prior : List Query)
    (logged : ∀ q, cache q ≠ none → q ∈ prior) :
    Pr[fun R => Wide m cache R | $ᵗ BitVec 128] ≤
      (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  prob_wide_le_at m cache prior fun _ _ h => logged _ h

/-! ### The first request and the programmed request -/

section Request

variable (accept : BitVec 256 → Prop) [DecidablePred accept] {α : Type}

/-- The first request, from the randomizer `R` on: the search against the lazy oracle from `cache`, then the
continuation on the randomizer, the transcript and the cache after the search. -/
def firstAt (m : Message) (n : ℕ) (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (R : BitVec 128) : ProbComp α :=
  (lazySearch accept (pts m R) n).run cache >>= fun z => k R z.1 z.2

/-- The programmed request, from the randomizer `R` on: the outcome of a search on fresh answers, then the
continuation on the randomizer, the transcript and `cache` overwritten with the transcript at the points
tried. -/
def programmedAt (m : Message) (n : ℕ) (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (R : BitVec 128) : ProbComp α :=
  freshSearch accept n >>= fun t => k R t (install (pts m R) t cache)

/-- The first request of `m`: a uniform randomizer, then `firstAt`. -/
def first (m : Message) (n : ℕ) (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) : ProbComp α :=
  ($ᵗ BitVec 128) >>= firstAt accept m n cache k

/-- The programmed request of `m`: a uniform randomizer, then `programmedAt`. -/
def programmed (m : Message) (n : ℕ) (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) : ProbComp α :=
  ($ᵗ BitVec 128) >>= programmedAt accept m n cache k

/-- In the first request too, the cache handed to the continuation is `cache` with the transcript installed,
whatever was cached before (a cached point is rewritten with the answer it holds). -/
theorem firstAt_install (m : Message) (n : ℕ) (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (R : BitVec 128) :
    firstAt accept m n cache k R =
      firstAt accept m n cache (fun R t _ => k R t (install (pts m R) t cache)) R := by
  rw [firstAt, firstAt, lazySearch_cache, bind_map_left, bind_map_left]

/-- If no point `pts m R c`, `c < n`, of the search is cached and `n ≤ 2^56`, the first request and the
programmed request from `R` on are the same computation. -/
theorem first_eq_programmed_of_fresh (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56)
    (cache : QueryCache HashSpec) (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α)
    (R : BitVec 128) (hfresh : ∀ c < n, cache (pts m R c) = none) :
    firstAt accept m n cache k R = programmedAt accept m n cache k R := by
  rw [firstAt, programmedAt, lazySearch_eq_fresh accept (pts m R) n cache (pts_injOn m R hn) hfresh,
    bind_map_left]

/-- **Identical unless WIDE.** For a randomizer `R` that is not `Wide` (no cached MDIG input carries `R` and
`m`), and a cutoff `n ≤ 2^56`, the first request and the programmed request from `R` on are the same
computation. -/
theorem first_eq_programmed_of_not_wide (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56)
    (cache : QueryCache HashSpec) (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α)
    (R : BitVec 128) (h : ¬ Wide m cache R) :
    firstAt accept m n cache k R = programmedAt accept m n cache k R :=
  first_eq_programmed_of_fresh accept m hn cache k R fun c _ => by
    by_contra hc
    exact h ⟨BitVec.ofNat 56 c, hc⟩

/-- **Identical until the flag, as an equality.** With the randomizer kept in the result, the first request and
the programmed request give the same probability to every event that excludes the WIDE flag. -/
theorem first_eq_programmed_unflagged (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56)
    (cache : QueryCache HashSpec) (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α)
    (event : BitVec 128 → α → Prop) :
    Pr[fun z => ¬ Wide m cache z.1 ∧ event z.1 z.2 |
        first accept m n cache fun R t c => (fun a => (R, a)) <$> k R t c] =
      Pr[fun z => ¬ Wide m cache z.1 ∧ event z.1 z.2 |
        programmed accept m n cache fun R t c => (fun a => (R, a)) <$> k R t c] := by
  refine probEvent_bind_congr' _ _ fun R => ?_
  by_cases h : Wide m cache R
  · have hzero : ∀ t c, Pr[fun z : BitVec 128 × α => ¬ Wide m cache z.1 ∧ event z.1 z.2 |
        (fun a => (R, a)) <$> k R t c] = 0 := by
      intro t c
      rw [probEvent_map]
      exact probEvent_eq_zero fun a _ ha => ha.1 h
    rw [firstAt, programmedAt, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
    simp only [hzero, mul_zero, tsum_zero]
  · rw [first_eq_programmed_of_not_wide accept m hn cache _ R h]

/-- Monotonicity of a bind in its continuation, with an event on each side. -/
private theorem bind_le_bind {γ β₁ β₂ : Type} (mx : ProbComp γ) (f : γ → ProbComp β₁)
    (g : γ → ProbComp β₂) (p : β₁ → Prop) (q : β₂ → Prop)
    (h : ∀ x ∈ support mx, Pr[p | f x] ≤ Pr[q | g x]) : Pr[p | mx >>= f] ≤ Pr[q | mx >>= g] := by
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

/-- **Identical until the flag, as a step of a game that carries the flag.** Let `k` continue the first request
and `k'` the programmed request. If, for every randomizer that is not `Wide` and every transcript of the fresh
search, `k'` satisfies `event'` at least as often as `k` satisfies `event` (both from the cache with the
transcript installed), and for every `Wide` randomizer `k'` satisfies `event'` surely, then the programmed
request satisfies `event'` at least as often as the first request satisfies `event`. Intended use: `event'` is
"`event` or the flag is set", and `k'` sets a sticky flag when the randomizer is `Wide`. -/
theorem first_le_programmed_of_flag {β : Type} (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56)
    (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α)
    (k' : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp β)
    (event : α → Prop) (event' : β → Prop)
    (hgood : ∀ R, ¬ Wide m cache R → ∀ t ∈ support (freshSearch accept n),
      Pr[event | k R t (install (pts m R) t cache)] ≤ Pr[event' | k' R t (install (pts m R) t cache)])
    (hbad : ∀ R, Wide m cache R → ∀ t ∈ support (freshSearch accept n),
      Pr[event' | k' R t (install (pts m R) t cache)] = 1) :
    Pr[event | first accept m n cache k] ≤ Pr[event' | programmed accept m n cache k'] := by
  refine bind_le_bind _ _ _ _ _ fun R _ => ?_
  by_cases h : Wide m cache R
  · have hone : Pr[event' | programmedAt accept m n cache k' R] = 1 := by
      rw [programmedAt, probEvent_bind_of_const _ (hbad R h), probFailure_eq_zero, tsub_zero, one_mul]
    rw [hone]
    exact probEvent_le_one
  · rw [first_eq_programmed_of_not_wide accept m hn cache k R h]
    exact bind_le_bind _ _ _ _ _ (hgood R h)

/-- **Identical until the flag, first half.** With the randomizer kept in the result, every event has at most
the probability in the first request that "the event or the WIDE flag" has in the programmed request. -/
theorem first_le_programmed_or_wide (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56)
    (cache : QueryCache HashSpec) (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α)
    (event : BitVec 128 → α → Prop) :
    Pr[fun z => event z.1 z.2 |
        first accept m n cache fun R t c => (fun a => (R, a)) <$> k R t c] ≤
      Pr[fun z => event z.1 z.2 ∨ Wide m cache z.1 |
        programmed accept m n cache fun R t c => (fun a => (R, a)) <$> k R t c] := by
  refine first_le_programmed_of_flag accept m hn cache _ _ _ _ (fun R _ t _ => ?_) (fun R h t _ => ?_)
  · exact probEvent_mono fun z _ hz => Or.inl hz
  · rw [probEvent_map]
    have hall : ((fun z : BitVec 128 × α => event z.1 z.2 ∨ Wide m cache z.1) ∘ fun a => (R, a)) =
        fun _ => True := funext fun a => eq_true (Or.inr h)
    rw [hall, probEvent_True_eq_sub, probFailure_eq_zero, tsub_zero]

/-- Two continuations of one draw that agree outside a flag differ by at most the probability of the flag. -/
private theorem le_add_flag {β : Type} (mx : ProbComp β) (flag : β → Prop) (f g : β → ProbComp α)
    (h : ∀ x, ¬ flag x → f x = g x) (event : α → Prop) :
    Pr[event | mx >>= f] ≤ Pr[event | mx >>= g] + Pr[flag | mx] := by
  classical
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : flag x
  · rw [if_pos hx]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_add_self
  · rw [if_neg hx, add_zero, h x hx]

/-- **First request ≤ programmed request + flag.** If every cached MDIG input of `m` is in `prior` and
`n ≤ 2^56`, then for every continuation `k` and every event, the first request satisfies the event with
probability at most that of the programmed request plus `priorCount m prior * 2^-128`. -/
theorem first_le_programmed_at (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56) (cache : QueryCache HashSpec)
    (prior : List Query)
    (logged : ∀ c R, cache (Spec.mdigQuery c R m) ≠ none → Spec.mdigQuery c R m ∈ prior)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (event : α → Prop) :
    Pr[event | first accept m n cache k] ≤
      Pr[event | programmed accept m n cache k] +
        (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  le_trans
    (le_add_flag _ (Wide m cache) _ _ (first_eq_programmed_of_not_wide accept m hn cache k) event)
    (add_le_add le_rfl (prob_wide_le_at m cache prior logged))

/-- **Programmed request ≤ first request + flag**: the reverse inequality, with the same additive term. -/
theorem programmed_le_first_at (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56) (cache : QueryCache HashSpec)
    (prior : List Query)
    (logged : ∀ c R, cache (Spec.mdigQuery c R m) ≠ none → Spec.mdigQuery c R m ∈ prior)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (event : α → Prop) :
    Pr[event | programmed accept m n cache k] ≤
      Pr[event | first accept m n cache k] +
        (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  le_trans
    (le_add_flag _ (Wide m cache) _ _
      (fun R h => (first_eq_programmed_of_not_wide accept m hn cache k R h).symm) event)
    (add_le_add le_rfl (prob_wide_le_at m cache prior logged))

/-- **First request ≤ programmed request + flag.** If every cached query is in `prior` and `n ≤ 2^56`, then for
every continuation `k` and every event, the first request satisfies the event with probability at most that of
the programmed request plus `priorCount m prior * 2^-128`. -/
theorem first_le_programmed (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56) (cache : QueryCache HashSpec)
    (prior : List Query) (logged : ∀ q, cache q ≠ none → q ∈ prior)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (event : α → Prop) :
    Pr[event | first accept m n cache k] ≤
      Pr[event | programmed accept m n cache k] +
        (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  first_le_programmed_at accept m hn cache prior (fun _ _ h => logged _ h) k event

/-- **Programmed request ≤ first request + flag**: the reverse inequality, with the same additive term. -/
theorem programmed_le_first (m : Message) {n : ℕ} (hn : n ≤ 2 ^ 56) (cache : QueryCache HashSpec)
    (prior : List Query) (logged : ∀ q, cache q ≠ none → q ∈ prior)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (event : α → Prop) :
    Pr[event | programmed accept m n cache k] ≤
      Pr[event | first accept m n cache k] +
        (priorCount m prior : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
  programmed_le_first_at accept m hn cache prior (fun _ _ h => logged _ h) k event

/-- The hypotheses can hold: from the empty cache nothing is flagged, so with the cutoff `2^25` the first request
is bounded by the programmed request for every continuation and every event. -/
example (m : Message) (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) (event : α → Prop) :
    Pr[event | first accept m (2 ^ 25) ∅ k] ≤ Pr[event | programmed accept m (2 ^ 25) ∅ k] := by
  simpa [priorCount_nil] using
    first_le_programmed accept m (by norm_num) ∅ [] (fun _ h => absurd rfl h) k event

/-! ### The accepted answer as a row drawn first -/

/-- The programmed request with the accepted answer taken from a row: a uniform accepting answer is drawn
BEFORE the randomizer and the search, and put in place of the accepted answer of the search outcome (a search
that reaches the cutoff leaves the row unused). -/
def programmedRow [SampleableType {a // accept a}] (m : Message) (n : ℕ) (cache : QueryCache HashSpec)
    (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) : ProbComp α := do
  let a ← $ᵗ {a // accept a}
  let R ← $ᵗ BitVec 128
  let t ← freshSearch accept n
  k R (withRow a.1 t) (install (pts m R) (withRow a.1 t) cache)

/-- **The tape form.** The programmed request whose accepted answer is a row drawn first has the law of the
programmed request. -/
theorem programmed_row [SampleableType {a // accept a}] (m : Message) (n : ℕ)
    (cache : QueryCache HashSpec) (k : BitVec 128 → Transcript → QueryCache HashSpec → ProbComp α) :
    𝒮[programmedRow accept m n cache k] = 𝒮[programmed accept m n cache k] := by
  unfold programmedRow programmed programmedAt
  rw [evalSPMF_bind_bind_swap]
  exact evalSPMF_bind_congr' _ fun R =>
    search_fresh_bind accept n fun t => k R t (install (pts m R) t cache)

end Request

/-! ### Each earlier call is charged for at most one message -/

/-- Programming the search of `m` leaves every cache entry relevant to another message as it was. -/
theorem install_of_relevant_ne {m m' : Message} (hne : m' ≠ m) {q : Query} (hq : relevant m' q)
    (R : BitVec 128) (t : Transcript) (cache : QueryCache HashSpec) :
    install (pts m R) t cache q = cache q :=
  install_of_ne _ _ _ _ fun c _ hc => hne (relevant_unique hq (hc ▸ pts_relevant m R c))

/-- Over any finite set of messages, the prior counts add up to at most the number of queries of MDIG class. -/
theorem total_count_mdig (messages : Finset Message) (qs : List Query) :
    ∑ m ∈ messages, priorCount m qs ≤
      (qs.filter fun q => decide (Spec.classOf q = some .mdig)).length := by
  induction qs with
  | nil => simp [priorCount_nil]
  | cons q qs ih =>
    have one : (messages.filter fun m => relevant m q).card ≤
        if Spec.classOf q = some .mdig then 1 else 0 := by
      by_cases hq : Spec.classOf q = some .mdig
      · rw [if_pos hq]
        apply Finset.card_le_one.mpr
        intro m hm m' hm'
        exact relevant_unique (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm').2
      · rw [if_neg hq, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _ hm
        exact hq (relevant_class hm)
    have hlen : ((q :: qs).filter fun q => decide (Spec.classOf q = some .mdig)).length =
        (if Spec.classOf q = some .mdig then 1 else 0) +
          (qs.filter fun q => decide (Spec.classOf q = some .mdig)).length := by
      by_cases hq : Spec.classOf q = some .mdig <;> simp [hq, Nat.add_comm]
    simp only [priorCount_cons, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hlen]
    exact Nat.add_le_add one ih

/-- **Total count.** Over any finite set of messages, the prior counts add up to at most the number of
queries: each earlier call is charged for at most one message. -/
theorem total_count (messages : Finset Message) (qs : List Query) :
    ∑ m ∈ messages, priorCount m qs ≤ qs.length :=
  (total_count_mdig messages qs).trans (List.length_filter_le _ _)

end ShrincsGolfCandidate.BigRung.Sec.TapeFirst

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.pts_injOn
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.relevant_unique
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.prob_wide_le_at
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.prob_wide_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.firstAt_install
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.first_eq_programmed_of_not_wide
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.first_eq_programmed_unflagged
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.first_le_programmed_of_flag
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.first_le_programmed_or_wide
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.first_le_programmed_at
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.programmed_le_first_at
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.first_le_programmed
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.programmed_le_first
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.programmed_row
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.install_of_relevant_ne
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.total_count_mdig
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeFirst.total_count
