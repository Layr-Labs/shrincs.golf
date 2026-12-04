/-
GAME-T stream (tape side of the security game), hops H3 and H4 of `big/HOPS.md`: the message-digest side of the
game as ONE component with its own state, for the whole run.

The rest of the game talks to the component through two operations (`Op`, `DigestSpec`):

* `probe q`: a hash call routed to the digest oracle (a call of the adversary or of the final verification);
* `request m`: the signer's digest search of the message `m`; the answer is the randomizer and the transcript of
  the search (the rejected answers in order and the accepted digest, `none` at the cutoff).

Two implementations, each on its own state, to be composed with any handler of the other queries by
`QueryImpl.parallelStateT` (`parallel_inl`, `parallel_inr`):

* `real n` (experiment E3, after hop H2): a lazy oracle on its own table. `request m` reads the private RAND
  answer of `m` (a uniform 256-bit value the first time, stored), takes `R = T128` of it, and runs the retry search
  of cutoff `n` on the table at the inputs `mdigQuery c R m` (`TapeSearch.lazySearch` at `TapeFirst.pts m R`).
  A repeated request re-runs the search on the stored table.
* `digest n` (experiment E4 from the empty tape, E5 from a tape of rows): the FIRST request of `m` draws a
  uniform `R` and the outcome of a search on fresh answers, puts the next row of the tape in place of the accepted
  answer (`useRow`: a row is consumed only by an outcome with an accepted answer; from the empty tape the outcome is
  kept), OVERWRITES the table with the whole transcript (`TapeSearch.install`), stores the outcome and raises the
  WIDE flag `advance` if some entry `mdigQuery c' R m`, any counter, was already in the table. A REPEATED request
  returns the stored outcome (a failed search fails again) and draws nothing. A probe is the lazy oracle on the
  table; every probe is logged (`probes`), and a fresh answer to a probe of MDIG class is logged (`fresh`).

Also here: `Row` (an admissible digest) with its uniform sampler, `sample n` (a tape of `n` independent uniform
rows), `lazySearch_replay` (a search on a table that holds a transcript replays it) and `t128_uniform` (the
randomizer of a uniform RAND answer is uniform).

The cutoff `n` is a parameter (the scheme's is `Spec.DIGEST_CUTOFF`): nothing here evaluates a search.

What is NOT in this file: any comparison of the two implementations (`Sec/TapeHop`), the tape drawn first
(`Sec/TapePresample`), the rates (`Sec/AdvanceLedger`, `Sec/DigestRates`).
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeFirst
import ShrincsGolfCandidate.BigRung.Sec.Cover.Price
import ShrincsGolfCandidate.BigRung.Sec.BlindRates

namespace ShrincsGolfCandidate.BigRung.Sec.TapeDigest

open ShrincsGolf OracleComp OracleSpec ENNReal
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### Rows and tapes -/

/-- A row of the signing tape: an admissible digest. -/
abbrev Row : Type := Cover.AdmissibleDigest

/-- The all-zero digest is admissible (gate field `0`, every rank `0`): there are rows. -/
theorem admissible_zero : Spec.Admissible 0 := by decide

instance : Nonempty Row := ⟨⟨0, admissible_zero⟩⟩

/-- Uniform rows. -/
noncomputable instance rowSampleable : SampleableType Row := SampleableType.ofFintype Row

/-- A tape of `n` independent uniform rows. -/
noncomputable def sample : ℕ → ProbComp (List Row)
  | 0 => pure []
  | n + 1 => ($ᵗ Row) >>= fun row => sample n >>= fun rest => pure (row :: rest)

theorem sample_zero : sample 0 = pure [] := rfl

theorem sample_succ (n : ℕ) :
    sample (n + 1) = ($ᵗ Row) >>= fun row => sample n >>= fun rest => pure (row :: rest) := rfl

/-- A sampled tape has `n` rows. -/
theorem sample_length (n : ℕ) : ∀ t ∈ support (sample n), t.length = n := by
  induction n with
  | zero =>
    intro t ht
    rw [sample_zero, support_pure, Set.mem_singleton_iff] at ht
    rw [ht, List.length_nil]
  | succ n ih =>
    intro t ht
    rw [sample_succ, mem_support_bind_iff] at ht
    obtain ⟨row, -, ht⟩ := ht
    rw [mem_support_bind_iff] at ht
    obtain ⟨rest, hrest, ht⟩ := ht
    rw [support_pure, Set.mem_singleton_iff] at ht
    rw [ht, List.length_cons, ih rest hrest]

/-! ### The interface -/

/-- The operations of the digest component. -/
inductive Op where
  /-- A hash call routed to the digest oracle. -/
  | probe (q : Query)
  /-- The signer's digest search of a message. -/
  | request (m : Message)

/-- The outcome of a digest search: the randomizer and the transcript (the rejected answers in the order of the
tries, and the accepted digest, `none` when the cutoff is reached). The accepted counter is the number of
rejected answers. -/
abbrev Outcome : Type := BitVec 128 × Transcript

/-- What each operation returns. -/
def DigestSpec : OracleSpec Op
  | .probe _ => BitVec 256
  | .request _ => Outcome

/-! ### The programmed component -/

/-- The state of the digest component. -/
structure DState where
  /-- The table of the digest oracle: the answers given to probes and the programmed transcripts. -/
  table : QueryCache HashSpec
  /-- The stored outcome of every message requested so far. -/
  out : Message → Option Outcome
  /-- The rows of the tape not yet consumed. -/
  tape : List Row
  /-- The WIDE flag (event (B4a)): at a first request, an entry with the new randomizer and the message,
  whatever its counter, was already in the table. -/
  advance : Bool
  /-- The probes, most recent first, repetitions included. -/
  probes : List Query
  /-- The fresh answers given to probes of MDIG class, with their inputs, most recent first. -/
  fresh : List (Query × BitVec 256)
  /-- The messages requested, in the order of their first requests, most recent first. -/
  firsts : List Message
  /-- The accepted digests of the first requests whose search succeeded, most recent first. -/
  used : List (BitVec 256)

/-- Nothing asked, nothing requested, the whole tape ahead. -/
def init (tape : List Row) : DState := ⟨∅, fun _ => none, tape, false, [], [], [], []⟩

/-- The state with another tape. -/
def DState.withTape (s : DState) (tape : List Row) : DState := { s with tape := tape }

@[simp] theorem withTape_tape (s : DState) (tape : List Row) : (s.withTape tape).tape = tape := rfl

@[simp] theorem withTape_withTape (s : DState) (tape tape' : List Row) :
    (s.withTape tape).withTape tape' = s.withTape tape' := rfl

theorem withTape_self (s : DState) : s.withTape s.tape = s := rfl

theorem init_withTape (tape tape' : List Row) : (init tape).withTape tape' = init tape' := rfl

/-- A probe: the lazy oracle on the table. The probe is logged; a fresh answer to a probe of MDIG class is
logged with its input. -/
def probeStep (q : Query) (s : DState) : ProbComp (BitVec 256 × DState) :=
  match s.table q with
  | some y => pure (y, { s with probes := q :: s.probes })
  | none => ($ᵗ BitVec 256) >>= fun y => pure (y, { s with
      table := s.table.cacheQuery q y
      probes := q :: s.probes
      fresh := if Spec.classOf q = some .mdig then (q, y) :: s.fresh else s.fresh })

/-- The accepted answer of a search outcome replaced by the next row of the tape. A row is consumed only by an
outcome with an accepted answer; an outcome without one, and any outcome when the tape is empty, is kept. -/
def useRow : Transcript → List Row → Transcript × List Row
  | (ys, some _), row :: rest => ((ys, some row.1), rest)
  | t, tape => (t, tape)

@[simp] theorem useRow_nil (t : Transcript) : useRow t [] = (t, []) := by
  obtain ⟨ys, o⟩ := t
  cases o <;> rfl

@[simp] theorem useRow_none (ys : List (BitVec 256)) (tape : List Row) :
    useRow (ys, none) tape = ((ys, none), tape) := by
  cases tape <;> rfl

@[simp] theorem useRow_some_cons (ys : List (BitVec 256)) (a : BitVec 256) (row : Row) (rest : List Row) :
    useRow (ys, some a) (row :: rest) = ((ys, some row.1), rest) := rfl

/-- With a row ahead, the transcript after `useRow` is `TapeSearch.withRow` of the row. -/
theorem useRow_cons_fst (t : Transcript) (row : Row) (rest : List Row) :
    (useRow t (row :: rest)).1 = withRow row.1 t := by
  obtain ⟨ys, o⟩ := t
  cases o <;> rfl

/-- With a row ahead, the row is consumed exactly when there is an accepted answer. -/
theorem useRow_cons_snd (t : Transcript) (row : Row) (rest : List Row) :
    (useRow t (row :: rest)).2 = if t.2.isSome then rest else row :: rest := by
  obtain ⟨ys, o⟩ := t
  cases o <;> rfl

/-- `useRow` keeps the shape of a transcript (a row is admissible). -/
theorem useRow_shape {n : ℕ} {t : Transcript} (h : Shape Spec.Admissible n t) (tape : List Row) :
    Shape Spec.Admissible n (useRow t tape).1 := by
  cases tape with
  | nil => rwa [useRow_nil]
  | cons row rest =>
    rw [useRow_cons_fst]
    exact h.withRow row.2

/-- The state after the first request of `m` got the randomizer `R` and the transcript `t`, with `tape` left:
the transcript is written over the table at the inputs tried, the outcome is stored, the WIDE flag is raised if
an entry with `R` and `m` was in the table before. -/
noncomputable def program (m : Message) (R : BitVec 128) (t : Transcript) (tape : List Row)
    (s : DState) : DState :=
  { s with
    table := install (pts m R) t s.table
    out := Function.update s.out m (some (R, t))
    tape := tape
    advance := s.advance || decide (Wide m s.table R)
    firsts := m :: s.firsts
    used := t.2.toList ++ s.used }

/-- A request. A message with a stored outcome gets it again. Otherwise: a uniform randomizer, the outcome of a
search of cutoff `n` on fresh answers, the next row in place of its accepted answer, and `program`. -/
noncomputable def requestStep (n : ℕ) (m : Message) (s : DState) : ProbComp (Outcome × DState) :=
  match s.out m with
  | some o => pure (o, s)
  | none => ($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ =>
      pure ((R, (useRow t₀ s.tape).1), program m R (useRow t₀ s.tape).1 (useRow t₀ s.tape).2 s)

/-- **The programmed digest component** (cutoff `n`). -/
noncomputable def digest (n : ℕ) : QueryImpl DigestSpec (StateT DState ProbComp)
  | .probe q => fun s => probeStep q s
  | .request m => fun s => requestStep n m s

theorem digest_probe (n : ℕ) (q : Query) (s : DState) :
    (digest n (.probe q)).run s = probeStep q s := rfl

theorem digest_request (n : ℕ) (m : Message) (s : DState) :
    (digest n (.request m)).run s = requestStep n m s := rfl

theorem probeStep_some {q : Query} {s : DState} {y : BitVec 256} (h : s.table q = some y) :
    probeStep q s = pure (y, { s with probes := q :: s.probes }) := by
  simp only [probeStep, h]

theorem probeStep_none {q : Query} {s : DState} (h : s.table q = none) :
    probeStep q s = ($ᵗ BitVec 256) >>= fun y => pure (y, { s with
      table := s.table.cacheQuery q y
      probes := q :: s.probes
      fresh := if Spec.classOf q = some .mdig then (q, y) :: s.fresh else s.fresh }) := by
  simp only [probeStep, h]

theorem requestStep_some {n : ℕ} {m : Message} {s : DState} {o : Outcome} (h : s.out m = some o) :
    requestStep n m s = pure (o, s) := by
  simp only [requestStep, h]

theorem requestStep_none {n : ℕ} {m : Message} {s : DState} (h : s.out m = none) :
    requestStep n m s = ($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ =>
      pure ((R, (useRow t₀ s.tape).1), program m R (useRow t₀ s.tape).1 (useRow t₀ s.tape).2 s) := by
  simp only [requestStep, h]

/-- A probe does not read the tape. -/
theorem probeStep_withTape (q : Query) (s : DState) (tape : List Row) :
    probeStep q (s.withTape tape) =
      (fun z : BitVec 256 × DState => (z.1, z.2.withTape tape)) <$> probeStep q s := by
  cases h : s.table q with
  | some y =>
    have h' : (s.withTape tape).table q = some y := h
    rw [probeStep_some h, probeStep_some h', map_pure]
    rfl
  | none =>
    have h' : (s.withTape tape).table q = none := h
    rw [probeStep_none h, probeStep_none h', map_bind]
    refine bind_congr fun y => ?_
    rw [map_pure]
    rfl

/-- What a probe can return and do to the state. -/
theorem probeStep_support {q : Query} {s : DState} {z : BitVec 256 × DState}
    (hz : z ∈ support (probeStep q s)) :
    (s.table q = some z.1 ∧ z.2 = { s with probes := q :: s.probes }) ∨
      (s.table q = none ∧ z.2 = { s with
        table := s.table.cacheQuery q z.1
        probes := q :: s.probes
        fresh := if Spec.classOf q = some .mdig then (q, z.1) :: s.fresh else s.fresh }) := by
  cases hq : s.table q with
  | some y =>
    rw [probeStep_some hq, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    rw [probeStep_none hq, mem_support_bind_iff] at hz
    obtain ⟨y, -, hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inr ⟨rfl, rfl⟩

/-- What a request can return and do to the state: the stored outcome and nothing; or, for a message without
a stored outcome, a randomizer, a transcript of a search on fresh answers after `useRow`, and `program`. -/
theorem requestStep_support {n : ℕ} {m : Message} {s : DState} {z : Outcome × DState}
    (hz : z ∈ support (requestStep n m s)) :
    (s.out m = some z.1 ∧ z.2 = s) ∨
      (s.out m = none ∧ ∃ t₀ ∈ support (freshSearch Spec.Admissible n),
        z.1.2 = (useRow t₀ s.tape).1 ∧
          z.2 = program m z.1.1 (useRow t₀ s.tape).1 (useRow t₀ s.tape).2 s) := by
  cases hm : s.out m with
  | some o =>
    rw [requestStep_some hm, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    rw [requestStep_none hm] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨R, -, t₀, ht₀, rfl⟩ := hz
    exact Or.inr ⟨rfl, t₀, ht₀, rfl, rfl⟩

/-! ### The real component -/

/-- The state of the real component: the private RAND answers and the table of the digest oracle. -/
structure RState where
  /-- The private RAND answer of every message requested so far. -/
  rand : Message → Option (BitVec 256)
  /-- The table of the digest oracle. -/
  table : QueryCache HashSpec

/-- Nothing asked, nothing requested. -/
def RState.init : RState := ⟨fun _ => none, ∅⟩

/-- A probe in the real component: the lazy oracle on the table. -/
def realProbe (q : Query) (s : RState) : ProbComp (BitVec 256 × RState) :=
  (fun z : BitVec 256 × QueryCache HashSpec => (z.1, ({ s with table := z.2 } : RState))) <$>
    (HashSpec.randomOracle q).run s.table

/-- The private RAND answer of `m`: the stored one, or a uniform 256-bit value. -/
def realRand (m : Message) (s : RState) : ProbComp (BitVec 256) :=
  match s.rand m with
  | some r => pure r
  | none => ($ᵗ BitVec 256)

/-- A request in the real component: the private RAND answer `r` of `m` (stored), the randomizer `T128 r`, and
the retry search of cutoff `n` against the lazy oracle on the table. -/
def realRequest (n : ℕ) (m : Message) (s : RState) : ProbComp (Outcome × RState) :=
  realRand m s >>= fun r =>
    (fun z : Transcript × QueryCache HashSpec =>
        ((Spec.T128 r, z.1), (⟨Function.update s.rand m (some r), z.2⟩ : RState))) <$>
      (lazySearch Spec.Admissible (pts m (Spec.T128 r)) n).run s.table

/-- **The real digest component** (cutoff `n`). -/
def real (n : ℕ) : QueryImpl DigestSpec (StateT RState ProbComp)
  | .probe q => fun s => realProbe q s
  | .request m => fun s => realRequest n m s

theorem real_probe (n : ℕ) (q : Query) (s : RState) : (real n (.probe q)).run s = realProbe q s := rfl

theorem real_request (n : ℕ) (m : Message) (s : RState) :
    (real n (.request m)).run s = realRequest n m s := rfl

/-! ### Composition with the rest of the game -/

section Parallel

variable {ι : Type} {Base : OracleSpec ι} {S D : Type}

/-- A query of the rest of the game runs on the first component of the state. -/
theorem parallel_inl (hb : QueryImpl Base (StateT S ProbComp)) (hd : QueryImpl DigestSpec (StateT D ProbComp))
    (b : ι) (s : S) (d : D) :
    ((hb.parallelStateT hd) (.inl b)).run (s, d) =
      (fun z : Base.Range b × S => (z.1, (z.2, d))) <$> (hb b).run s := rfl

/-- A digest operation runs on the second component of the state. -/
theorem parallel_inr (hb : QueryImpl Base (StateT S ProbComp)) (hd : QueryImpl DigestSpec (StateT D ProbComp))
    (op : Op) (s : S) (d : D) :
    ((hb.parallelStateT hd) (.inr op)).run (s, d) =
      (fun z : DigestSpec.Range op × D => (z.1, (s, z.2))) <$> (hd op).run d := rfl

end Parallel

/-! ### Replay of a stored transcript -/

/-- **Replay.** If the answers of a transcript `t` of shape `n` are stored at the inputs tried, the search of
cutoff `n` against the lazy oracle returns `t` and leaves the table as it is: a repeated request repeats its
outcome, counter and failure included. -/
theorem lazySearch_replay (accept : BitVec 256 → Prop) [DecidablePred accept] (pts : ℕ → Query) (n : ℕ)
    (cache : QueryCache HashSpec) (t : Transcript) (hshape : Shape accept n t)
    (hstored : ∀ i (hi : i < (answers t).length), cache (pts i) = some (answers t)[i]) :
    (lazySearch accept pts n).run cache = pure (t, cache) := by
  induction n generalizing pts t with
  | zero =>
    obtain ⟨ys, o⟩ := t
    have ho : o = none := by
      by_contra h
      exact absurd (hshape.length_lt h) (Nat.not_lt_zero _)
    subst ho
    have hys : ys = [] := List.length_eq_zero_iff.mp (hshape.length_eq rfl)
    subst hys
    rw [lazySearch_zero, StateT.run_pure]
  | succ n ih =>
    obtain ⟨ys, o⟩ := t
    rw [lazySearch_succ, StateT.run_bind, randomOracle.run_eq]
    cases ys with
    | nil =>
      cases o with
      | none => exact absurd (hshape.length_eq rfl) (by simp)
      | some a =>
        have h0 : cache (pts 0) = some a := by
          simpa [answers] using hstored 0 (by simp [answers])
        have ha : accept a := hshape.accepted a rfl
        simp only [h0, pure_bind, if_pos ha, StateT.run_pure]
    | cons y ys =>
      have h0 : cache (pts 0) = some y := by
        simpa [answers] using hstored 0 (by simp [answers])
      have hy : ¬ accept y := hshape.rejected y List.mem_cons_self
      have hshape' : Shape accept n (ys, o) :=
        ⟨fun z hz => hshape.rejected z (List.mem_cons_of_mem _ hz), hshape.accepted,
          fun h => Nat.lt_of_succ_lt_succ (hshape.length_lt h),
          fun h => Nat.succ_injective (hshape.length_eq h)⟩
      have hstored' : ∀ i (hi : i < (answers (ys, o)).length),
          cache (pts (i + 1)) = some (answers (ys, o))[i] := by
        intro i hi
        have h := hstored (i + 1) (by simpa [answers] using Nat.succ_lt_succ hi)
        simpa [answers] using h
      simp only [h0, pure_bind, if_neg hy, StateT.run_map]
      rw [ih (fun c => pts (c + 1)) (ys, o) hshape' hstored', map_pure]
      rfl

/-! ### The randomizer of a uniform RAND answer -/

/-- The 128 kept bits of a uniform 256-bit answer are a uniform 128-bit value. -/
theorem t128_uniform : 𝒮[Spec.T128 <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ BitVec 128] := by
  apply evalSPMF_ext
  intro x
  rw [probOutput_map]
  refine (BlindRates.prob_extract 128 128 x).trans ?_
  rw [probOutput_uniformSample, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]

/-- `t128_uniform` in front of any continuation. -/
theorem t128_uniform_bind {β : Type} (F : BitVec 128 → ProbComp β) :
    𝒮[($ᵗ BitVec 256) >>= fun r => F (Spec.T128 r)] = 𝒮[($ᵗ BitVec 128) >>= F] := by
  have h := congrArg (fun d => d >>= fun R => 𝒮[F R]) t128_uniform
  simpa only [evalSPMF_bind, evalSPMF_map, bind_map_left] using h

end ShrincsGolfCandidate.BigRung.Sec.TapeDigest

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.sample_length
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.useRow_shape
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.probeStep_withTape
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.probeStep_support
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.requestStep_support
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.lazySearch_replay
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.t128_uniform
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeDigest.t128_uniform_bind
