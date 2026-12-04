/-
GAME stream, hop H3 (`big/HOPS.md`, section 2): one retry search and its programmed outcome.

A search tries the oracle answers at the points `pts 0, pts 1, …` and stops at the first accepted one or at the
cutoff. Its transcript is the list of the rejected answers in order and the accepted answer (`none` at the
cutoff).

* `freshSearch accept n`: the search on fresh uniform answers.
* `freshSearch_shape`: what its transcripts look like.
* `uniform_replace`, `search_fresh`: the accepted answer of a search on fresh answers is uniform on the accepting
  set and independent of the counter and of the rejected answers. Stated in tape-row form: replacing the accepted
  answer by a row drawn before the search does not change the law of the transcript.
* `lazySearch accept pts n`: the same loop against the contract's lazy oracle `HashSpec.randomOracle`; it is the
  oracle program `searchProgram accept pts n` run by `simulateQ` (`simulateQ_searchProgram`).
* `install pts t cache`: the cache with a transcript written at the points tried, overwriting.
* `lazySearch_eq_fresh`: on points that are pairwise different and not in the cache, the lazy search is the fresh
  search, and the cache afterwards is the old cache with the transcript installed. An equality of computations.
* `lazySearch_cache`: whatever the points and the cache, the cache after the lazy search is the old cache with
  the transcript installed.

The sampler on the accepting set is any `SampleableType {a // accept a}` instance; such an instance exists only
if some answer is accepted. `uniform_replace_ofFintype` and `search_fresh_ofFintype` are the instantiations at
`SampleableType.ofFintype`.

No scheme enters this file: `accept` and `pts` are parameters. It imports the contract's oracle (and through it
VCVio and Mathlib) only.
-/
import ShrincsGolf.Oracle

namespace ShrincsGolfCandidate.BigRung.Sec.TapeSearch

open ShrincsGolf OracleComp OracleSpec ENNReal

set_option backward.isDefEq.respectTransparency false

/-! ### Transcripts -/

/-- The transcript of one search: the rejected answers in the order of the tries, and the accepted answer
(`none` when the cutoff is reached). -/
abbrev Transcript := List (BitVec 256) × Option (BitVec 256)

/-- One more rejected answer in front of a transcript. -/
def reject (y : BitVec 256) (t : Transcript) : Transcript := (y :: t.1, t.2)

/-- The transcript with its accepted answer, if any, replaced by `a`. -/
def withRow (a : BitVec 256) (t : Transcript) : Transcript := (t.1, t.2.map fun _ => a)

/-- The answers of a transcript in the order of the tries: the rejected ones, then the accepted one. -/
def answers (t : Transcript) : List (BitVec 256) := t.1 ++ t.2.toList

/-- A transcript without accepted answer is left as it is by `withRow`. -/
theorem withRow_of_none (a : BitVec 256) {t : Transcript} (h : t.2 = none) : withRow a t = t := by
  obtain ⟨ys, o⟩ := t
  subst h
  rfl

/-- Replacing the accepted answer does not change the number of answers. -/
theorem answers_withRow_length (a : BitVec 256) (t : Transcript) :
    (answers (withRow a t)).length = (answers t).length := by
  obtain ⟨ys, o⟩ := t
  cases o <;> simp [answers, withRow]

/-- What a transcript of a search with cutoff `n` looks like. -/
structure Shape (accept : BitVec 256 → Prop) (n : ℕ) (t : Transcript) : Prop where
  /-- Every answer in the list was rejected. -/
  rejected : ∀ y ∈ t.1, ¬ accept y
  /-- The accepted answer is accepted. -/
  accepted : ∀ a, t.2 = some a → accept a
  /-- An accepted answer comes before the cutoff. -/
  length_lt : t.2 ≠ none → t.1.length < n
  /-- Without an accepted answer, all `n` tries were rejected. -/
  length_eq : t.2 = none → t.1.length = n

/-- A transcript of shape `n` holds at most `n` answers: no point beyond try `n - 1` is tried. -/
theorem Shape.answers_length_le {accept : BitVec 256 → Prop} {n : ℕ} {t : Transcript}
    (h : Shape accept n t) : (answers t).length ≤ n := by
  obtain ⟨ys, o⟩ := t
  cases o with
  | none => simpa [answers] using (h.length_eq rfl).le
  | some a => simpa [answers] using h.length_lt (by simp)

/-- A transcript keeps its shape when its accepted answer is replaced by an accepting answer. -/
theorem Shape.withRow {accept : BitVec 256 → Prop} {n : ℕ} {t : Transcript} (h : Shape accept n t)
    {a : BitVec 256} (ha : accept a) : Shape accept n (withRow a t) := by
  obtain ⟨ys, o⟩ := t
  cases o with
  | none => exact h
  | some b =>
    refine ⟨h.rejected, ?_, fun _ => h.length_lt (by simp), fun hn => ?_⟩
    · intro c hc
      have hca : a = c := by simpa [TapeSearch.withRow] using hc
      exact hca ▸ ha
    · simp [TapeSearch.withRow] at hn

section Fresh

variable (accept : BitVec 256 → Prop) [DecidablePred accept]

/-! ### The search on fresh answers -/

/-- Up to `n` tries on fresh uniform answers, stopping at the first accepted one. -/
def freshSearch : ℕ → ProbComp Transcript
  | 0 => pure ([], none)
  | n + 1 => ($ᵗ BitVec 256) >>= fun y =>
      if accept y then pure ([], some y) else reject y <$> freshSearch n

theorem freshSearch_zero : freshSearch accept 0 = pure ([], none) := rfl

theorem freshSearch_succ (n : ℕ) :
    freshSearch accept (n + 1) = ($ᵗ BitVec 256) >>= fun y =>
      if accept y then pure ([], some y) else reject y <$> freshSearch accept n := rfl

/-- One try: the answer is the accepted answer, or the only rejected one. -/
example : freshSearch accept 1 =
    ($ᵗ BitVec 256) >>= fun y => if accept y then pure ([], some y) else pure ([y], none) := by
  simp only [freshSearch_succ, freshSearch_zero, map_pure, reject]

/-- **Shape.** Every transcript of `freshSearch accept n` has only rejected answers in its list and an
accepted answer that is accepted; the list has fewer than `n` entries when there is an accepted answer and
exactly `n` when there is none. -/
theorem freshSearch_shape (n : ℕ) : ∀ t ∈ support (freshSearch accept n), Shape accept n t := by
  induction n with
  | zero =>
    intro t ht
    rw [freshSearch_zero, support_pure, Set.mem_singleton_iff] at ht
    subst ht
    exact ⟨by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro t ht
    rw [freshSearch_succ, mem_support_bind_iff] at ht
    obtain ⟨y, -, ht⟩ := ht
    by_cases hy : accept y
    · rw [if_pos hy, support_pure, Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨by simp, by simpa using hy, by simp, by simp⟩
    · rw [if_neg hy, support_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      obtain ⟨h1, h2, h3, h4⟩ := ih t' ht'
      refine ⟨?_, h2, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · exact h1 z hz
      · intro h
        exact Nat.succ_lt_succ (h3 h)
      · intro h
        exact congrArg Nat.succ (h4 h)

/-! ### The accepted answer is a uniform accepting answer -/

section Row

variable [SampleableType {a // accept a}]

/-- A uniform answer, with an accepted one replaced by an independent uniform accepting answer, is a uniform
answer. -/
theorem uniform_replace :
    𝒮[do let a ← $ᵗ {a // accept a}; let y ← $ᵗ BitVec 256; pure (if accept y then a.1 else y)] =
      𝒮[$ᵗ BitVec 256] := by
  classical
  apply evalSPMF_ext
  intro z
  have hN0 : (Fintype.card {a // accept a} : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := {a // accept a}))
  have hNt : (Fintype.card {a // accept a} : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [probOutput_bind_eq_sum_fintype]
  simp only [probOutput_uniformSample]
  by_cases hz : accept z
  · -- an accepted `z` comes from the row `z` and any accepted `y`
    have inner : ∀ a : {a // accept a},
        Pr[= z | ($ᵗ BitVec 256) >>= fun y =>
          (pure (if accept y then a.1 else y) : ProbComp (BitVec 256))] =
        if a = ⟨z, hz⟩ then
          (Fintype.card {a // accept a} : ℝ≥0∞) * (Fintype.card (BitVec 256) : ℝ≥0∞)⁻¹ else 0 := by
      intro a
      rw [bind_pure_comp, probOutput_map, probEvent_uniformSample, div_eq_mul_inv]
      by_cases ha : a = ⟨z, hz⟩
      · have hall : (Finset.univ.filter fun y : BitVec 256 => (if accept y then a.1 else y) = z) =
            Finset.univ.filter accept := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          subst ha
          by_cases hy : accept y
          · simp only [hy, if_true]
          · simp only [hy, if_false, iff_false]
            rintro rfl
            exact hy hz
        rw [if_pos ha, Fintype.card_subtype, hall]
      · rw [if_neg ha]
        have hempty : (Finset.univ.filter fun y : BitVec 256 => (if accept y then a.1 else y) = z) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro y _ hy
          by_cases hacc : accept y
          · rw [if_pos hacc] at hy
            exact ha (Subtype.ext hy)
          · rw [if_neg hacc] at hy
            exact hacc (hy ▸ hz)
        rw [hempty]
        simp
    simp only [inner, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (⟨z, hz⟩ : {a // accept a}), if_pos (Finset.mem_univ _),
      ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
  · -- a rejected `z` comes from `y = z` and any row
    have inner : ∀ a : {a // accept a},
        Pr[= z | ($ᵗ BitVec 256) >>= fun y =>
          (pure (if accept y then a.1 else y) : ProbComp (BitVec 256))] =
        (Fintype.card (BitVec 256) : ℝ≥0∞)⁻¹ := by
      intro a
      rw [bind_pure_comp, probOutput_map, probEvent_uniformSample, div_eq_mul_inv]
      have hone : (Finset.univ.filter fun y : BitVec 256 => (if accept y then a.1 else y) = z) = {z} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hy : accept y
        · simp only [hy, if_true]
          constructor
          · intro h
            exact absurd (h ▸ a.2) hz
          · rintro rfl
            exact absurd hy hz
        · simp [hy]
      rw [hone]
      simp
    simp only [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNt, one_mul]

/-- `uniform_replace` in front of any continuation. -/
theorem uniform_replace_bind {β : Type} (F : BitVec 256 → ProbComp β) :
    𝒮[do let a ← $ᵗ {a // accept a}; let y ← $ᵗ BitVec 256; F (if accept y then a.1 else y)] =
      𝒮[($ᵗ BitVec 256) >>= F] := by
  have h := congrArg (fun d => d >>= fun z => 𝒮[F z]) (uniform_replace accept)
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using h

/-- A draw that is not used can be dropped. -/
private theorem drop_draw {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    𝒮[mx >>= fun _ => my] = 𝒮[my] := by
  apply evalSPMF_ext
  intro y
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-- **The accepted answer as a tape row.** Draw a uniform accepting answer `a`, then run the search on fresh
answers and put `a` in place of its accepted answer (nothing changes when the cutoff is reached): the transcript
has the law of the search itself. So the accepted answer is uniform on the accepting set and independent of the
counter and of the rejected answers, and may be drawn before the search. -/
theorem search_fresh (n : ℕ) :
    𝒮[do let a ← $ᵗ {a // accept a}; let t ← freshSearch accept n; pure (withRow a.1 t)] =
      𝒮[freshSearch accept n] := by
  induction n with
  | zero =>
    simp only [freshSearch_zero, pure_bind]
    exact drop_draw ($ᵗ {a // accept a}) (pure ([], none))
  | succ n ih =>
    let F : BitVec 256 → ProbComp Transcript := fun z =>
      if accept z then pure ([], some z) else reject z <$> freshSearch accept n
    have key : ∀ y : BitVec 256,
        𝒮[($ᵗ {a // accept a}) >>= fun a => F y >>= fun t => (pure (withRow a.1 t) : ProbComp Transcript)] =
        𝒮[($ᵗ {a // accept a}) >>= fun a => F (if accept y then a.1 else y)] := by
      intro y
      by_cases hy : accept y
      · -- first try accepted: the row is the accepted answer on both sides
        refine congrArg _ (bind_congr fun a => ?_)
        simp only [F, hy, if_true, pure_bind, if_pos a.2]
        rfl
      · -- first try rejected: the induction hypothesis for the remaining tries
        have hmap : (($ᵗ {a // accept a}) >>= fun a =>
              (reject y <$> freshSearch accept n) >>= fun t => (pure (withRow a.1 t) : ProbComp Transcript)) =
            reject y <$> (($ᵗ {a // accept a}) >>= fun a =>
              freshSearch accept n >>= fun t => (pure (withRow a.1 t) : ProbComp Transcript)) := by
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
          rfl
        simp only [F, hy, if_false]
        rw [drop_draw, hmap, evalSPMF_map, ih, ← evalSPMF_map]
    calc 𝒮[($ᵗ {a // accept a}) >>= fun a =>
            freshSearch accept (n + 1) >>= fun t => (pure (withRow a.1 t) : ProbComp Transcript)]
        = 𝒮[($ᵗ BitVec 256) >>= fun y => ($ᵗ {a // accept a}) >>= fun a =>
            F y >>= fun t => (pure (withRow a.1 t) : ProbComp Transcript)] := by
          rw [freshSearch_succ]
          simp only [bind_assoc]
          exact evalSPMF_bind_bind_swap _ _ _
      _ = 𝒮[($ᵗ BitVec 256) >>= fun y => ($ᵗ {a // accept a}) >>= fun a =>
            F (if accept y then a.1 else y)] := evalSPMF_bind_congr' _ key
      _ = 𝒮[($ᵗ {a // accept a}) >>= fun a => ($ᵗ BitVec 256) >>= fun y =>
            F (if accept y then a.1 else y)] := evalSPMF_bind_bind_swap _ _ _
      _ = 𝒮[($ᵗ BitVec 256) >>= F] := uniform_replace_bind accept F
      _ = 𝒮[freshSearch accept (n + 1)] := by rw [freshSearch_succ]

/-- `search_fresh` with `withRow` unfolded. -/
example (n : ℕ) :
    𝒮[do let a ← $ᵗ {a // accept a}; let t ← freshSearch accept n; pure (t.1, t.2.map fun _ => a.1)] =
      𝒮[freshSearch accept n] :=
  search_fresh accept n

/-- `search_fresh` in front of any continuation. -/
theorem search_fresh_bind {β : Type} (n : ℕ) (K : Transcript → ProbComp β) :
    𝒮[do let a ← $ᵗ {a // accept a}; let t ← freshSearch accept n; K (withRow a.1 t)] =
      𝒮[freshSearch accept n >>= K] := by
  have h := congrArg (fun d => d >>= fun t => 𝒮[K t]) (search_fresh accept n)
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using h

end Row

/-- `uniform_replace` when some answer is accepted, for the sampler `SampleableType.ofFintype` on the accepting
set. -/
theorem uniform_replace_ofFintype [Nonempty {a // accept a}] :
    letI : SampleableType {a // accept a} := SampleableType.ofFintype _
    𝒮[do let a ← $ᵗ {a // accept a}; let y ← $ᵗ BitVec 256; pure (if accept y then a.1 else y)] =
      𝒮[$ᵗ BitVec 256] :=
  letI : SampleableType {a // accept a} := SampleableType.ofFintype _
  uniform_replace accept

/-- `search_fresh` when some answer is accepted, for the sampler `SampleableType.ofFintype` on the accepting
set. -/
theorem search_fresh_ofFintype [Nonempty {a // accept a}] (n : ℕ) :
    letI : SampleableType {a // accept a} := SampleableType.ofFintype _
    𝒮[do let a ← $ᵗ {a // accept a}; let t ← freshSearch accept n; pure (withRow a.1 t)] =
      𝒮[freshSearch accept n] :=
  letI : SampleableType {a // accept a} := SampleableType.ofFintype _
  search_fresh accept n

end Fresh

/-! ### Writing a transcript into the cache -/

/-- Write the answers `ys` at the points `pts 0, pts 1, …`, in this order, overwriting. -/
def writeAt (pts : ℕ → Query) : List (BitVec 256) → QueryCache HashSpec → QueryCache HashSpec
  | [], cache => cache
  | y :: ys, cache => writeAt (fun c => pts (c + 1)) ys (cache.cacheQuery (pts 0) y)

/-- The cache with the transcript written at the points tried: rejected answer `i` at `pts i`, the accepted
answer at `pts (number of rejected answers)`, overwriting what was there. -/
def install (pts : ℕ → Query) (t : Transcript) (cache : QueryCache HashSpec) : QueryCache HashSpec :=
  writeAt pts (answers t) cache

theorem install_nil_none (pts : ℕ → Query) (cache : QueryCache HashSpec) :
    install pts ([], none) cache = cache := rfl

theorem install_nil_some (pts : ℕ → Query) (a : BitVec 256) (cache : QueryCache HashSpec) :
    install pts ([], some a) cache = cache.cacheQuery (pts 0) a := rfl

theorem install_reject (pts : ℕ → Query) (y : BitVec 256) (t : Transcript) (cache : QueryCache HashSpec) :
    install pts (reject y t) cache = install (fun c => pts (c + 1)) t (cache.cacheQuery (pts 0) y) := rfl

/-- Two rejected answers and an accepted one: three writes, at `pts 0`, `pts 1`, `pts 2`. -/
example (pts : ℕ → Query) (y₀ y₁ a : BitVec 256) (cache : QueryCache HashSpec) :
    install pts ([y₀, y₁], some a) cache =
      ((cache.cacheQuery (pts 0) y₀).cacheQuery (pts 1) y₁).cacheQuery (pts 2) a := rfl

/-- A failed search with two tries: two writes, at `pts 0`, `pts 1`. -/
example (pts : ℕ → Query) (y₀ y₁ : BitVec 256) (cache : QueryCache HashSpec) :
    install pts ([y₀, y₁], none) cache = (cache.cacheQuery (pts 0) y₀).cacheQuery (pts 1) y₁ := rfl

/-- Writing changes nothing away from the points written. -/
theorem writeAt_of_ne (pts : ℕ → Query) (ys : List (BitVec 256)) (cache : QueryCache HashSpec) (q : Query)
    (h : ∀ i < ys.length, pts i ≠ q) : writeAt pts ys cache q = cache q := by
  induction ys generalizing pts cache with
  | nil => rfl
  | cons y ys ih =>
    rw [writeAt, ih (fun c => pts (c + 1)) _ fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]
    exact QueryCache.cacheQuery_of_ne _ _ (h 0 (Nat.succ_pos _)).symm

/-- On pairwise different points, the entry at point `i` is answer `i`. -/
theorem writeAt_apply (pts : ℕ → Query) (ys : List (BitVec 256)) (cache : QueryCache HashSpec)
    (hinj : Set.InjOn pts (Set.Iio ys.length)) (i : ℕ) (hi : i < ys.length) :
    writeAt pts ys cache (pts i) = some ys[i] := by
  induction ys generalizing pts cache i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons y ys ih =>
    have hinj' : Set.InjOn (fun c => pts (c + 1)) (Set.Iio ys.length) := by
      intro a ha b hb hab
      exact Nat.succ_injective (hinj (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) hab)
    cases i with
    | zero =>
      rw [writeAt, writeAt_of_ne]
      · exact QueryCache.cacheQuery_self _ _ _
      · intro j hj hjq
        exact absurd (hinj (Nat.succ_lt_succ hj) (Nat.succ_pos _) hjq) (Nat.succ_ne_zero j)
    | succ i =>
      exact ih (fun c => pts (c + 1)) _ hinj' i (Nat.lt_of_succ_lt_succ hi)

/-- Installing a transcript changes nothing away from the points tried. -/
theorem install_of_ne (pts : ℕ → Query) (t : Transcript) (cache : QueryCache HashSpec) (q : Query)
    (h : ∀ i < (answers t).length, pts i ≠ q) : install pts t cache q = cache q :=
  writeAt_of_ne pts _ cache q h

/-- On pairwise different points, rejected answer `i` is the entry at `pts i`. -/
theorem install_rejected (pts : ℕ → Query) (t : Transcript) (cache : QueryCache HashSpec)
    (hinj : Set.InjOn pts (Set.Iio (answers t).length)) (i : ℕ) (hi : i < t.1.length) :
    install pts t cache (pts i) = some t.1[i] := by
  have hi' : i < (answers t).length := by
    rw [answers, List.length_append]
    exact Nat.lt_add_right _ hi
  rw [install, writeAt_apply pts _ cache hinj i hi']
  exact congrArg some (List.getElem_append_left hi)

/-- On pairwise different points, the accepted answer is the entry at `pts (number of rejected answers)`. -/
theorem install_accepted (pts : ℕ → Query) (t : Transcript) (cache : QueryCache HashSpec)
    (hinj : Set.InjOn pts (Set.Iio (answers t).length)) (a : BitVec 256) (ha : t.2 = some a) :
    install pts t cache (pts t.1.length) = some a := by
  obtain ⟨ys, o⟩ := t
  subst ha
  have hi' : ys.length < (answers (ys, some a)).length := by simp [answers]
  rw [install, writeAt_apply pts _ cache hinj ys.length hi']
  simp [answers]

/-! ### The search against the lazy oracle -/

section Lazy

variable (accept : BitVec 256 → Prop) [DecidablePred accept]

/-- The same loop against the contract's lazy oracle: ask `pts 0` and stop if the answer is accepted; otherwise
go on with the points `pts 1, pts 2, …` for the tries that are left. The state is the oracle's cache. -/
def lazySearch (pts : ℕ → Query) : ℕ → StateT (QueryCache HashSpec) ProbComp Transcript
  | 0 => pure ([], none)
  | n + 1 => HashSpec.randomOracle (pts 0) >>= fun y =>
      if accept y then pure ([], some y) else reject y <$> lazySearch (fun c => pts (c + 1)) n

theorem lazySearch_zero (pts : ℕ → Query) : lazySearch accept pts 0 = pure ([], none) := rfl

theorem lazySearch_succ (pts : ℕ → Query) (n : ℕ) :
    lazySearch accept pts (n + 1) = HashSpec.randomOracle (pts 0) >>= fun y =>
      if accept y then pure ([], some y) else reject y <$> lazySearch accept (fun c => pts (c + 1)) n := rfl

/-- The loop as a program over the hash oracle: the calls `pts 0, pts 1, …` until an accepted answer or `n`
tries. -/
def searchProgram (pts : ℕ → Query) : ℕ → OracleComp HashSpec Transcript
  | 0 => pure ([], none)
  | n + 1 => (liftM (HashSpec.query (pts 0)) : OracleComp HashSpec _) >>= fun y =>
      if accept y then pure ([], some y) else reject y <$> searchProgram (fun c => pts (c + 1)) n

/-- `lazySearch` is the program `searchProgram` with every call answered by the contract's lazy oracle. -/
theorem simulateQ_searchProgram (pts : ℕ → Query) (n : ℕ) :
    simulateQ HashSpec.randomOracle (searchProgram accept pts n) = lazySearch accept pts n := by
  induction n generalizing pts with
  | zero => rfl
  | succ n ih =>
    rw [searchProgram, lazySearch_succ, simulateQ_bind, simulateQ_spec_query]
    refine bind_congr fun y => ?_
    by_cases hy : accept y
    · simp only [hy, if_true, simulateQ_pure]
    · simp only [hy, if_false, simulateQ_map, ih]

/-- Run as the contract runs a program (`withRandomOracle`: lazy oracle, empty cache, final cache dropped), the
search program is `lazySearch` from the empty cache. -/
theorem withRandomOracle_searchProgram (pts : ℕ → Query) (n : ℕ) :
    withRandomOracle (searchProgram accept pts n) = (lazySearch accept pts n).run' ∅ := by
  rw [withRandomOracle, simulateQ_searchProgram]

/-- **The lazy search is the fresh search.** If the points `pts c`, `c < n`, are pairwise different and none of
them is in `cache`, then the search against the lazy oracle from `cache` is the search on fresh answers, and the
cache afterwards is `cache` with the transcript installed. -/
theorem lazySearch_eq_fresh (pts : ℕ → Query) (n : ℕ) (cache : QueryCache HashSpec)
    (hinj : Set.InjOn pts (Set.Iio n)) (hfresh : ∀ c < n, cache (pts c) = none) :
    (lazySearch accept pts n).run cache =
      (fun t => (t, install pts t cache)) <$> freshSearch accept n := by
  induction n generalizing pts cache with
  | zero =>
    rw [lazySearch_zero, freshSearch_zero, StateT.run_pure, map_pure, install_nil_none]
  | succ n ih =>
    have h0 : cache (pts 0) = none := hfresh 0 (Nat.succ_pos n)
    have hinj' : Set.InjOn (fun c => pts (c + 1)) (Set.Iio n) := by
      intro a ha b hb hab
      exact Nat.succ_injective (hinj (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) hab)
    have hfresh' : ∀ y : BitVec 256, ∀ c < n, (cache.cacheQuery (pts 0) y) (pts (c + 1)) = none := by
      intro y c hc
      rw [QueryCache.cacheQuery_of_ne]
      · exact hfresh (c + 1) (Nat.succ_lt_succ hc)
      · intro h
        exact absurd (hinj (Nat.succ_lt_succ hc) (Nat.succ_pos n) h) (Nat.succ_ne_zero c)
    rw [lazySearch_succ, StateT.run_bind, randomOracle.run_eq, freshSearch_succ, map_bind]
    simp only [h0, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    by_cases hy : accept y
    · simp only [hy, if_true, StateT.run_pure, map_pure, install_nil_some]
    · simp only [hy, if_false, StateT.run_map, Functor.map_map]
      rw [ih (fun c => pts (c + 1)) (cache.cacheQuery (pts 0) y) hinj' (hfresh' y), Functor.map_map]
      rfl

/-- Writing at a point the answer it already holds changes nothing. -/
private theorem cacheQuery_of_some {cache : QueryCache HashSpec} {q : Query} {v : BitVec 256}
    (h : cache q = some v) : cache.cacheQuery q v = cache := by
  funext t
  by_cases ht : t = q
  · subst ht
    rw [QueryCache.cacheQuery_self]
    exact h.symm
  · exact QueryCache.cacheQuery_of_ne _ _ ht

/-- The step of `lazySearch_cache` after a rejected answer. -/
private theorem reject_step {X : ProbComp (Transcript × QueryCache HashSpec)}
    {cache cache' : QueryCache HashSpec} {pts pts' : ℕ → Query} {y : BitVec 256}
    (hX : X = (fun t => (t, install pts' t cache')) <$> ((fun z => z.1) <$> X))
    (hi : ∀ t, install pts (reject y t) cache = install pts' t cache') :
    (fun z : Transcript × QueryCache HashSpec => (reject y z.1, z.2)) <$> X =
      (fun t => (t, install pts t cache)) <$> ((fun z => z.1) <$>
        ((fun z : Transcript × QueryCache HashSpec => (reject y z.1, z.2)) <$> X)) := by
  conv_lhs => rw [hX]
  simp only [Functor.map_map, hi]

/-- **The cache after the lazy search.** Whatever the points and the cache (no freshness, no injectivity), the
cache after the search against the lazy oracle is the cache before with the transcript installed: a point that
was cached is rewritten with the answer it holds. -/
theorem lazySearch_cache (pts : ℕ → Query) (n : ℕ) (cache : QueryCache HashSpec) :
    (lazySearch accept pts n).run cache =
      (fun t => (t, install pts t cache)) <$> (lazySearch accept pts n).run' cache := by
  induction n generalizing pts cache with
  | zero =>
    rw [StateT.run'_eq, lazySearch_zero, StateT.run_pure, map_pure, map_pure, install_nil_none]
  | succ n ih =>
    have hX : ∀ s : QueryCache HashSpec, (lazySearch accept (fun c => pts (c + 1)) n).run s =
        (fun t => (t, install (fun c => pts (c + 1)) t s)) <$>
          ((fun z => z.1) <$> (lazySearch accept (fun c => pts (c + 1)) n).run s) := by
      intro s
      rw [← StateT.run'_eq]
      exact ih _ s
    rw [StateT.run'_eq, lazySearch_succ, StateT.run_bind, randomOracle.run_eq]
    cases hc : cache (pts 0) with
    | none =>
      simp only [bind_assoc, pure_bind, map_bind]
      refine bind_congr fun y => ?_
      by_cases hy : accept y
      · simp only [hy, if_true, StateT.run_pure, map_pure, install_nil_some]
      · simp only [hy, if_false, StateT.run_map]
        exact reject_step (hX _) fun t => install_reject pts y t cache
    | some v =>
      simp only [pure_bind]
      by_cases hv : accept v
      · simp only [hv, if_true, StateT.run_pure, map_pure, install_nil_some, cacheQuery_of_some hc]
      · simp only [hv, if_false, StateT.run_map]
        exact reject_step (hX _) fun t => by rw [install_reject, cacheQuery_of_some hc]

end Lazy

end ShrincsGolfCandidate.BigRung.Sec.TapeSearch

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.freshSearch_shape
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.uniform_replace
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.uniform_replace_ofFintype
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.search_fresh
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.search_fresh_bind
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.search_fresh_ofFintype
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.install_of_ne
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.install_rejected
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.install_accepted
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.lazySearch_eq_fresh
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.lazySearch_cache
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSearch.simulateQ_searchProgram
