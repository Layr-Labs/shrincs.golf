/-
GAME-T stream, hop H3 of `big/HOPS.md` for the WHOLE run (and the verifier's conditions C1, C2 of
`notes/VERIFY-HOPS.md`): the real digest component against the programmed one.

Two games with the same rest (any handler `hb` of the other queries, any state, any adaptive program `p` over
`Base + DigestSpec`):

* the real game `hb.parallelStateT (real n)`: every request reads the private RAND answer of its message and
  runs the retry search against the lazy oracle;
* the programmed game `hb.parallelStateT (digest n)` from the EMPTY tape: the first request of a message draws
  the randomizer and the outcome of a search on fresh answers and writes the whole transcript over the table; a
  repeated request (of a succeeded or of a failed search) returns the stored outcome.

They are identical until the WIDE flag `advance` of the programmed game:

* `Rel n r s`: the two digest states show the game the same thing (same table; the randomizer of every requested
  message is `T128` of its RAND answer; every stored transcript has the shape of a search of cutoff `n` and is
  held by the table at the inputs tried; the tape is empty);
* `lifts_op`: one operation from related states (`SecBase.CoupledKernel.Lifts`);
* **`real_le_digest`**: every event of the result and of the state of the rest has at most the probability in
  the real game that "the event or `advance`" has in the programmed game (`real_le_digest_of_rel` from any
  related states, `real_lifts` the relational form).

The cutoff must satisfy `n ≤ 2^56` (the counter field of the MDIG input); the scheme's is `Spec.DIGEST_CUTOFF`
(`digest_cutoff_le`).

What is NOT here: the probability of `advance` (`Sec/AdvanceLedger`); the tape (`Sec/TapePresample`); the
identification of the real game with the lazy split oracle of hop H2 (`Sec/TapeSplit`).
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeDigest
import ShrincsGolfCandidate.BigRung.SecBase.CoupledKernel

namespace ShrincsGolfCandidate.BigRung.Sec.TapeHop

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest
open ShrincsGolfCandidate.BigRung.SecBase.CoupledKernel (Lifts)
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- The scheme's digest cutoff fits the counter field of the MDIG input. -/
theorem digest_cutoff_le : Spec.DIGEST_CUTOFF ≤ 2 ^ 56 := by decide

/-! ### Related states -/

/-- The real digest state `r` and the programmed digest state `s` show the game the same thing. -/
structure Rel (n : ℕ) (r : RState) (s : DState) : Prop where
  /-- The same table. -/
  table : r.table = s.table
  /-- The randomizer of a requested message is `T128` of its private RAND answer; a message that was not
  requested has neither. -/
  rand : ∀ m, (r.rand m).map Spec.T128 = (s.out m).map Prod.fst
  /-- A stored transcript has the shape of a search of cutoff `n`, and the table holds it at the inputs
  tried. -/
  stored : ∀ m R t, s.out m = some (R, t) → Shape Spec.Admissible n t ∧
    ∀ i (hi : i < (answers t).length), s.table (pts m R i) = some (answers t)[i]
  /-- The programmed game draws its accepted answers itself: no row ahead. -/
  tape : s.tape = []

/-- The initial states are related. -/
theorem rel_init (n : ℕ) : Rel n RState.init (init []) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ h => (by cases h), rfl⟩

/-- A fresh answer stored at a point that was not in the table keeps the states related. -/
theorem Rel.store {n : ℕ} {r : RState} {s : DState} (h : Rel n r s) {q : Query} (hq : s.table q = none)
    (y : BitVec 256) (probes : List Query) (fresh : List (Query × BitVec 256)) :
    Rel n { r with table := r.table.cacheQuery q y }
      { s with table := s.table.cacheQuery q y, probes := probes, fresh := fresh } := by
  refine ⟨?_, h.rand, fun m R t hm => ⟨(h.stored m R t hm).1, fun i hi => ?_⟩, h.tape⟩
  · change r.table.cacheQuery q y = s.table.cacheQuery q y
    rw [h.table]
  · have hi' := (h.stored m R t hm).2 i hi
    change s.table.cacheQuery q y (pts m R i) = _
    rw [QueryCache.cacheQuery_of_ne]
    · exact hi'
    · intro heq
      rw [heq, hq] at hi'
      cases hi'

/-- Logging a probe keeps the states related. -/
theorem Rel.log {n : ℕ} {r : RState} {s : DState} (h : Rel n r s) (probes : List Query) :
    Rel n r { s with probes := probes } :=
  ⟨h.table, h.rand, h.stored, h.tape⟩

/-- Programming the first request of `m` keeps the states related: the real state stores the RAND answer `x`
and holds the transcript, the programmed state stores the outcome `(T128 x, t)`. -/
theorem Rel.program {n : ℕ} (hn : n ≤ 2 ^ 56) {r : RState} {s : DState} (h : Rel n r s) {m : Message}
    (x : BitVec 256) {t : Transcript} (ht : Shape Spec.Admissible n t) :
    Rel n ⟨Function.update r.rand m (some x), install (pts m (Spec.T128 x)) t s.table⟩
      (program m (Spec.T128 x) t [] s) := by
  refine ⟨rfl, fun m' => ?_, fun m' R' t' hm' => ?_, rfl⟩
  · change (Function.update r.rand m (some x) m').map Spec.T128 =
      (Function.update s.out m (some (Spec.T128 x, t)) m').map Prod.fst
    by_cases hmm : m' = m
    · subst hmm
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne hmm, Function.update_of_ne hmm]
      exact h.rand m'
  · change Function.update s.out m (some (Spec.T128 x, t)) m' = some (R', t') at hm'
    change _ ∧ ∀ i (hi : i < (answers t').length),
      install (pts m (Spec.T128 x)) t s.table (pts m' R' i) = some (answers t')[i]
    by_cases hmm : m' = m
    · subst hmm
      rw [Function.update_self, Option.some_inj] at hm'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm'
      refine ⟨ht, fun i hi => ?_⟩
      exact writeAt_apply _ _ _ (pts_injOn m' _ (ht.answers_length_le.trans hn)) i hi
    · rw [Function.update_of_ne hmm] at hm'
      refine ⟨(h.stored m' R' t' hm').1, fun i hi => ?_⟩
      rw [install_of_relevant_ne hmm (pts_relevant m' R' i)]
      exact (h.stored m' R' t' hm').2 i hi

/-! ### One operation -/

/-- The bad event of the programmed digest state: the WIDE flag. -/
def Flagged (s : DState) : Prop := s.advance = true

/-- Equal results on related states. -/
theorem lifts_pure {α S' T' : Type} (rel : S' → T' → Prop) (bad : T' → Prop) (v : α) {s : S'} {t : T'}
    (h : rel s t) : Lifts rel bad (pure (v, s)) (pure (v, t)) :=
  SecBase.CoupledKernel.pure_good rel bad v s _ fun y hy _ => by
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, h⟩

/-- A probe from related states. -/
theorem lifts_probe {n : ℕ} (q : Query) {r : RState} {s : DState} (h : Rel n r s) :
    Lifts (Rel n) Flagged (realProbe q r) (probeStep q s) := by
  cases hq : s.table q with
  | some y =>
    have hL : realProbe q r = pure (y, r) := by
      unfold realProbe
      rw [randomOracle.run_eq, h.table]
      simp only [hq, map_pure]
      rw [← h.table]
    rw [hL, probeStep_some hq]
    exact lifts_pure _ _ y (h.log _)
  | none =>
    have hL : realProbe q r =
        (fun y : BitVec 256 => (y, ({ r with table := s.table.cacheQuery q y } : RState))) <$>
          ($ᵗ BitVec 256) := by
      unfold realProbe
      rw [randomOracle.run_eq, h.table]
      simp only [hq, bind_pure_comp, Functor.map_map]
    have hR : probeStep q s =
        (fun y : BitVec 256 => (y, ({ s with
          table := s.table.cacheQuery q y
          probes := q :: s.probes
          fresh := if Spec.classOf q = some .mdig then (q, y) :: s.fresh else s.fresh } : DState))) <$>
          ($ᵗ BitVec 256) := by
      rw [probeStep_none hq, bind_pure_comp]
    rw [hL, hR]
    refine SecBase.CoupledKernel.mapped (Rel n) Flagged _ _ _ fun y _ => ⟨rfl, ?_⟩
    have hs := h.store hq y (q :: s.probes)
      (if Spec.classOf q = some .mdig then (q, y) :: s.fresh else s.fresh)
    rwa [h.table] at hs

/-- A repeated request from related states: the real search replays the stored outcome. -/
theorem lifts_repeat {n : ℕ} (m : Message) {r : RState} {s : DState} (h : Rel n r s) {o : Outcome}
    (hm : s.out m = some o) : Lifts (Rel n) Flagged (realRequest n m r) (requestStep n m s) := by
  obtain ⟨R, t⟩ := o
  have hx : (r.rand m).map Spec.T128 = some R := by rw [h.rand m, hm]; rfl
  obtain ⟨x, hrx, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hshape, hstored⟩ := h.stored m _ t hm
  have hreal : realRequest n m r = pure ((Spec.T128 x, t), r) := by
    unfold realRequest realRand
    simp only [hrx, pure_bind]
    rw [h.table, lazySearch_replay Spec.Admissible _ n s.table t hshape hstored, map_pure]
    have hu : Function.update r.rand m (some x) = r.rand := by rw [← hrx, Function.update_eq_self]
    rw [hu, ← h.table]
  rw [hreal, requestStep_some hm]
  exact lifts_pure _ _ _ h

/-- A first request from related states: identical unless the randomizer is WIDE, and then the flag is up. -/
theorem lifts_first {n : ℕ} (hn : n ≤ 2 ^ 56) (m : Message) {r : RState} {s : DState} (h : Rel n r s)
    (hm : s.out m = none) : Lifts (Rel n) Flagged (realRequest n m r) (requestStep n m s) := by
  have hrand : r.rand m = none := by
    have hr := h.rand m
    rw [hm] at hr
    exact Option.map_eq_none_iff.mp hr
  intro f g hf hg comp
  have hreal : realRequest n m r = ($ᵗ BitVec 256) >>= fun x =>
      (fun z : Transcript × QueryCache HashSpec =>
          ((Spec.T128 x, z.1), (⟨Function.update r.rand m (some x), z.2⟩ : RState))) <$>
        (lazySearch Spec.Admissible (pts m (Spec.T128 x)) n).run s.table := by
    unfold realRequest realRand
    rw [hrand, h.table]
  let G : BitVec 128 → ProbComp (Outcome × DState) := fun R =>
    freshSearch Spec.Admissible n >>= fun t₀ => pure ((R, t₀), program m R t₀ [] s)
  have hdig : requestStep n m s = ($ᵗ BitVec 128) >>= G := by
    rw [requestStep_none hm, h.tape]
    simp only [useRow_nil, G]
  have hswap : expectedValue (($ᵗ BitVec 128) >>= G) g =
      expectedValue (($ᵗ BitVec 256) >>= fun x => G (Spec.T128 x)) g :=
    (expectedValue_congr (evalSPMF_ext_iff.mp (t128_uniform_bind G)) g).symm
  rw [hreal, hdig, hswap, expectedValue_bind, expectedValue_bind]
  apply expectedValue_mono
  intro x
  by_cases hW : Wide m s.table (Spec.T128 x)
  · have hone : expectedValue (G (Spec.T128 x)) g = 1 := by
      rw [← expectedValue_const (mx := G (Spec.T128 x)) probFailure_eq_zero 1]
      apply expectedValue_congr_of_support
      intro z hz
      simp only [G, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t₀, -, rfl⟩ := hz
      refine hg _ ?_
      change (s.advance || decide (Wide m s.table (Spec.T128 x))) = true
      rw [decide_eq_true hW, Bool.or_true]
    rw [hone]
    exact expectedValue_le_of_le _ hf
  · have hfresh : ∀ c < n, s.table (pts m (Spec.T128 x) c) = none := fun c _ => by
      by_contra hc
      exact hW ⟨BitVec.ofNat 56 c, hc⟩
    rw [lazySearch_eq_fresh Spec.Admissible (pts m (Spec.T128 x)) n s.table (pts_injOn m _ hn) hfresh]
    simp only [G, Functor.map_map, expectedValue_map, expectedValue_bind, expectedValue_pure]
    apply expectedValue_mono_of_support
    intro t ht
    exact comp _ _ _ (h.program hn x (freshSearch_shape Spec.Admissible n t ht))

/-- **One operation.** From related states, an operation of the real component and the same operation of the
programmed component are identical until the flag. -/
theorem lifts_op {n : ℕ} (hn : n ≤ 2 ^ 56) (op : Op) {r : RState} {s : DState} (h : Rel n r s) :
    Lifts (Rel n) Flagged ((real n op).run r) ((digest n op).run s) := by
  cases op with
  | probe q => exact lifts_probe q h
  | request m =>
    rw [real_request, digest_request]
    cases hm : s.out m with
    | some o => exact lifts_repeat m h hm
    | none => exact lifts_first hn m h hm

/-! ### The flag is sticky -/

/-- A probe does not touch the flag. -/
theorem probeStep_advance (q : Query) (s : DState) :
    ∀ z ∈ support (probeStep q s), z.2.advance = s.advance := by
  intro z hz
  cases hq : s.table q with
  | some y =>
    rw [probeStep_some hq, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | none =>
    rw [probeStep_none hq, mem_support_bind_iff] at hz
    obtain ⟨y, -, hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]

/-- A request never lowers the flag. -/
theorem requestStep_advance (n : ℕ) (m : Message) (s : DState) (hs : s.advance = true) :
    ∀ z ∈ support (requestStep n m s), z.2.advance = true := by
  intro z hz
  cases hm : s.out m with
  | some o =>
    rw [requestStep_some hm, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | none =>
    rw [requestStep_none hm] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨R, -, t₀, -, rfl⟩ := hz
    change (s.advance || _) = true
    rw [hs, Bool.true_or]

/-- No operation of the programmed component lowers the flag. -/
theorem digest_advance (n : ℕ) (op : Op) (s : DState) (hs : s.advance = true) :
    ∀ z ∈ support ((digest n op).run s), z.2.advance = true := by
  cases op with
  | probe q =>
    intro z hz
    rw [probeStep_advance q s z hz]
    exact hs
  | request m => exact requestStep_advance n m s hs

/-! ### The whole run -/

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- The relation between the states of the two games: the same state of the rest, related digest states. -/
def rel (n : ℕ) (x : S × RState) (y : S × DState) : Prop := x.1 = y.1 ∧ Rel n x.2 y.2

/-- The bad event of the programmed game: the WIDE flag. -/
def bad (y : S × DState) : Prop := y.2.advance = true

/-- Every program is allowed. -/
theorem only_true {κ : Type} {spec : OracleSpec κ} {α : Type} (p : OracleComp spec α) :
    Only (fun _ => True) p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih => exact ⟨trivial, ih⟩

/-- A digest operation inside the product, from related states. -/
theorem lifts_embed {β : Type} (n : ℕ) (s : S) {mx : ProbComp (β × RState)} {my : ProbComp (β × DState)}
    (h : Lifts (Rel n) Flagged mx my) :
    Lifts (rel (S := S) n) bad ((fun z : β × RState => (z.1, (s, z.2))) <$> mx)
      ((fun z : β × DState => (z.1, (s, z.2))) <$> my) := by
  intro f g hf hg comp
  rw [expectedValue_map, expectedValue_map]
  exact h _ _ (fun x => hf _) (fun x hx => hg _ hx) fun a r d hrd => comp a (s, r) (s, d) ⟨rfl, hrd⟩

/-- **The whole run, relational form.** From related states, the real game and the programmed game are
identical until the flag, for every handler `hb` of the rest and every program. -/
theorem real_lifts {n : ℕ} (hn : n ≤ 2 ^ 56) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (x : S × RState) (y : S × DState) (h : rel n x y) :
    Lifts (rel n) bad ((simulateQ (hb.parallelStateT (real n)) p).run x)
      ((simulateQ (hb.parallelStateT (digest n)) p).run y) := by
  refine SecBase.CoupledKernel.program _ _ (fun _ => True) (rel n) bad p (only_true p) x y h ?_ ?_
  · -- sticky
    rintro (b | op) ⟨s, d⟩ hd z hz
    · rw [parallel_inl, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact hd
    · rw [parallel_inr, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact digest_advance n op d hd w hw
  · -- one step
    rintro (b | op) - ⟨s, r⟩ ⟨s', d⟩ ⟨hs, hrd⟩
    · change s = s' at hs
      subst hs
      rw [parallel_inl, parallel_inl]
      exact SecBase.CoupledKernel.mapped (rel n) bad _ _ _ fun z _ => ⟨rfl, rfl, hrd⟩
    · change s = s' at hs
      subst hs
      rw [parallel_inr, parallel_inr]
      exact lifts_embed n s (lifts_op hn op hrd)

/-- **Hop H3 for the whole run, from related states.** -/
theorem real_le_digest_of_rel {n : ℕ} (hn : n ≤ 2 ^ 56) (hb : QueryImpl Base (StateT S ProbComp))
    {α : Type} (p : OracleComp (Base + DigestSpec) α) (s : S) {r : RState} {d : DState} (h : Rel n r d)
    (e : α × S → Prop) :
    Pr[fun z => e (z.1, z.2.1) | (simulateQ (hb.parallelStateT (real n)) p).run (s, r)] ≤
      Pr[fun z => e (z.1, z.2.1) ∨ z.2.2.advance = true |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, d)] :=
  SecBase.CoupledKernel.event (rel n) bad (real_lifts hn hb p (s, r) (s, d) ⟨rfl, h⟩)
    (fun z : α × S × RState => e (z.1, z.2.1))
    (fun z : α × S × DState => e (z.1, z.2.1) ∨ z.2.2.advance = true)
    (fun _ hx => Or.inr hx) fun a x y hxy he => Or.inl (by
      have h1 : x.1 = y.1 := hxy.1
      rw [← h1]
      exact he)

/-- **Hop H3 for the whole run.** For every handler `hb` of the rest of the game, every program over
`Base + DigestSpec` and every event `e` of the result and of the final state of the rest: the probability of
`e` in the real game (private RAND answers, retry searches against the lazy oracle) is at most the probability
of "`e` or the WIDE flag `advance`" in the programmed game from the empty tape (first requests programmed with
the whole transcript, repeated requests replayed). -/
theorem real_le_digest {n : ℕ} (hn : n ≤ 2 ^ 56) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (e : α × S → Prop) :
    Pr[fun z => e (z.1, z.2.1) | (simulateQ (hb.parallelStateT (real n)) p).run (s, RState.init)] ≤
      Pr[fun z => e (z.1, z.2.1) ∨ z.2.2.advance = true |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init [])] :=
  real_le_digest_of_rel hn hb p s (rel_init n) e

/-- The hypotheses can hold: at the scheme's cutoff, for a program that requests one message twice and probes
in between, the real game is bounded by the programmed game. -/
example (hb : QueryImpl Base (StateT S ProbComp)) (s : S) (m : Message) (q : Query)
    (e : (Outcome × BitVec 256 × Outcome) × S → Prop) :
    let p : OracleComp (Base + DigestSpec) (Outcome × BitVec 256 × Outcome) := do
      let o ← (liftM ((Base + DigestSpec).query (.inr (.request m))) : OracleComp (Base + DigestSpec) Outcome)
      let y ← (liftM ((Base + DigestSpec).query (.inr (.probe q))) : OracleComp (Base + DigestSpec) (BitVec 256))
      let o' ← (liftM ((Base + DigestSpec).query (.inr (.request m))) : OracleComp (Base + DigestSpec) Outcome)
      pure (o, y, o')
    Pr[fun z => e (z.1, z.2.1) |
        (simulateQ (hb.parallelStateT (real Spec.DIGEST_CUTOFF)) p).run (s, RState.init)] ≤
      Pr[fun z => e (z.1, z.2.1) ∨ z.2.2.advance = true |
        (simulateQ (hb.parallelStateT (digest Spec.DIGEST_CUTOFF)) p).run (s, init [])] :=
  real_le_digest digest_cutoff_le hb _ s e

end Run

end ShrincsGolfCandidate.BigRung.Sec.TapeHop

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.rel_init
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.Rel.program
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.lifts_probe
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.lifts_repeat
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.lifts_first
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.lifts_op
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.digest_advance
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.real_lifts
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.real_le_digest_of_rel
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeHop.real_le_digest
