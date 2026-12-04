/-
GAME-T stream, hops H3 / H7 of `big/HOPS.md`, event (B4a): the WIDE flag `advance` of the programmed digest
component is charged `2^-128` per probe of MDIG class, over the whole run, for ANY tape.

The flag is raised at the first request of a message `m` when the fresh randomizer `R` meets an entry
`mdigQuery c' R m` of the table (any counter). Such an entry was put there by an earlier probe on `m` (the
table also holds programmed transcripts, but those belong to messages already requested). One probe carries
one randomizer, so given the past the flag is raised with probability at most
`(number of earlier probes on m) * 2^-128`, and each probe is counted for one message only, when that message
is first requested, never again.

* Generic part (any stateful handler, any program): `flag_le_sumRisk` (a flag of the state that each step
  raises with conditional probability at most `cost` is raised during the run with probability at most the
  expected sum of the costs: the reference's `QueryRisk.union` for a flag kept IN the state) and `expected_log`
  (the expected sum of a rate over a log kept in the state is the expected sum of the charges of the steps:
  the reference's `PublicTrace.law` for a log kept in the state).
* The ledger: `pending s`, the logged probes on messages not yet requested; `Covers s`, every table entry at
  an MDIG input of a message not yet requested is a pending probe (`covers_init`, `covers_probe`,
  `covers_request`); `advance_rate`, the conditional rate of the flag at a request;
  `pending_program` / `pending_balance`, a first request settles exactly the pending probes on its message.
* **`advance_charged`**: for every handler `hb` of the rest of the game, every program and every tape,
  `Pr[advance] ≤ E[sum of advanceRate over the logged probes]`, with `advanceRate q = 2^-128` if `q` is of MDIG
  class and `0` otherwise; `advance_charged_count` with `2^-128` per logged probe.

The tape is arbitrary and fixed: the randomizer is drawn at the request, whatever the rows are. So the bound
holds inside `E_tape Pr[… | game on the tape]` (`Sec/TapePresample`).
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeDigest
import ShrincsGolfCandidate.BigRung.SecBase.PublicTrace

namespace ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest
open ShrincsGolfCandidate.BigRung.SecBase.QueryRisk (sumRisk)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### Generic: a flag and a log kept in the state -/

section Generic

variable {κ : Type} {spec : OracleSpec κ} {σ : Type} (impl : QueryImpl spec (StateT σ ProbComp))

theorem sumRisk_pure (cost : spec.Domain → σ → ℝ≥0∞) {α : Type} (a : α) (st : σ) :
    sumRisk impl cost (pure a : OracleComp spec α) st = 0 := rfl

theorem sumRisk_query_bind (cost : spec.Domain → σ → ℝ≥0∞) {α : Type} (q : spec.Domain)
    (k : spec.Range q → OracleComp spec α) (st : σ) :
    sumRisk impl cost ((liftM (spec.query q) : OracleComp spec _) >>= k) st =
      cost q st + expectedValue ((impl q).run st) (fun x => sumRisk impl cost (k x.1) x.2) := rfl

/-- **A flag kept in the state.** Let `flag` be a property of the state and `valid` an invariant of the steps.
If from every valid unflagged state a step raises the flag with probability at most `cost`, then a run from a
valid unflagged state ends flagged with probability at most the expected sum of the costs of its steps
(`sumRisk`). -/
theorem flag_le_sumRisk (flag : σ → Prop) (cost : spec.Domain → σ → ℝ≥0∞) (valid : σ → Prop)
    (next : ∀ q st, valid st → ∀ x ∈ support ((impl q).run st), valid x.2)
    (rate : ∀ q st, valid st → ¬ flag st → Pr[fun x => flag x.2 | (impl q).run st] ≤ cost q st)
    {α : Type} (p : OracleComp spec α) (st : σ) (hv : valid st) (h0 : ¬ flag st) :
    Pr[fun x => flag x.2 | (simulateQ impl p).run st] ≤ sumRisk impl cost p st := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, sumRisk_pure]
    exact le_of_eq (probEvent_eq_zero fun x hx hf => by
      rw [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact h0 hf)
  | query_bind q k ih =>
    rw [sumRisk_query_bind, run_simulateQ_query_bind, probEvent_bind_eq_expectedValue]
    refine le_trans ?_ (add_le_add (rate q st hv h0) le_rfl)
    rw [← expectedValue_ite_one, ← expectedValue_add]
    apply expectedValue_mono_of_support
    intro x hx
    by_cases hf : flag x.2
    · rw [if_pos hf]
      exact probEvent_le_one.trans le_self_add
    · rw [if_neg hf, zero_add]
      exact ih x.1 x.2 (next q st hv x hx) hf

/-- **A log kept in the state.** If every step puts in front of the log exactly the query that `pick` selects
(nothing for the other steps), the expected sum of a rate `f` over the final log is the expected sum of the
charges of the steps plus the sum over the initial log. -/
theorem expected_log (log : σ → List Query) (pick : spec.Domain → Option Query)
    (hlog : ∀ q st, ∀ x ∈ support ((impl q).run st),
      log x.2 = SecBase.PublicTrace.extend pick q (log st))
    (f : Query → ℝ≥0∞) {α : Type} (p : OracleComp spec α) (st : σ) :
    expectedValue ((simulateQ impl p).run st) (fun z => ((log z.2).map f).sum) =
      sumRisk impl (SecBase.PublicTrace.charge pick f) p st + ((log st).map f).sum := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => rw [simulateQ_pure, StateT.run_pure, expectedValue_pure, sumRisk_pure, zero_add]
  | query_bind q k ih =>
    have count : ∀ l : List Query, ((SecBase.PublicTrace.extend pick q l).map f).sum =
        SecBase.PublicTrace.charge pick f q st + (l.map f).sum := by
      intro l
      unfold SecBase.PublicTrace.extend SecBase.PublicTrace.charge
      cases pick q <;> simp
    rw [run_simulateQ_query_bind, expectedValue_bind, sumRisk_query_bind]
    have hstep : expectedValue ((impl q).run st)
          (fun x => expectedValue ((simulateQ impl (k x.1)).run x.2)
            (fun z => ((log z.2).map f).sum)) =
        expectedValue ((impl q).run st)
          (fun x => sumRisk impl (SecBase.PublicTrace.charge pick f) (k x.1) x.2 +
            (SecBase.PublicTrace.charge pick f q st + ((log st).map f).sum)) := by
      apply expectedValue_congr_of_support
      intro x hx
      rw [ih x.1 x.2, hlog q st x hx, count]
    rw [hstep, expectedValue_add, expectedValue_const probFailure_eq_zero]
    ac_rfl

end Generic

/-! ### The rate and the ledger -/

/-- What a probe is charged for the WIDE flag: `2^-128` if it is of MDIG class, nothing otherwise. -/
noncomputable def advanceRate (q : Query) : ℝ≥0∞ :=
  if Spec.classOf q = some .mdig then Skeleton.unit else 0

theorem advanceRate_le (q : Query) : advanceRate q ≤ Skeleton.unit := by
  unfold advanceRate
  split
  · exact le_rfl
  · exact zero_le

/-- A probe can still be charged: it is an MDIG input of a message that has no stored outcome. -/
def unsettled (out : Message → Option Outcome) (q : Query) : Bool :=
  match Spec.parseMdig q with
  | some f => (out f.2.2).isNone
  | none => false

/-- A probe that can still be charged is of MDIG class. -/
theorem unsettled_class {out : Message → Option Outcome} {q : Query} (h : unsettled out q = true) :
    Spec.classOf q = some .mdig := by
  unfold unsettled at h
  cases hp : Spec.parseMdig q with
  | none => simp [hp] at h
  | some f =>
    rw [Spec.parseMdig_sound hp]
    exact Spec.classOf_mdig _ _ _

/-- An MDIG input of `m` can still be charged exactly when `m` has no stored outcome. -/
theorem unsettled_mdig (out : Message → Option Outcome) (c : BitVec 56) (R : BitVec 128) (m : Message) :
    unsettled out (Spec.mdigQuery c R m) = (out m).isNone := by
  unfold unsettled
  rw [Spec.parseMdig_encode]

/-- Storing an outcome for `m` settles exactly the probes relevant to `m`. -/
theorem unsettled_update (out : Message → Option Outcome) (m : Message) (o : Outcome) (q : Query) :
    unsettled (Function.update out m (some o)) q = (unsettled out q && !decide (relevant m q)) := by
  unfold unsettled
  cases hp : Spec.parseMdig q with
  | none => simp
  | some f =>
    have hrel : relevant m q ↔ f.2.2 = m := by
      rw [relevant_iff_parse, hp]
      simp
    by_cases hf : f.2.2 = m
    · simp [hf, hrel]
    · simp [hf, hrel]

/-- **The ledger**: the logged probes on messages not yet requested, most recent first, repetitions
included. -/
def pending (s : DState) : List Query := s.probes.filter (unsettled s.out)

/-- A first request of `m` removes from the ledger exactly the probes relevant to `m`. -/
theorem pending_program (m : Message) (R : BitVec 128) (t : Transcript) (tp : List Row) (s : DState) :
    pending (program m R t tp s) = (pending s).filter fun q => !decide (relevant m q) := by
  unfold pending
  change s.probes.filter (unsettled (Function.update s.out m (some (R, t)))) = _
  rw [List.filter_filter]
  refine List.filter_congr fun q _ => ?_
  rw [unsettled_update, Bool.and_comm]

/-- What a first request of `m` removes from a ledger is what it is charged for: `priorCount m`. -/
theorem pending_balance (m : Message) (l : List Query) :
    (l.filter fun q => !decide (relevant m q)).length + priorCount m l = l.length := by
  unfold priorCount
  rw [Nat.add_comm]
  exact (List.length_eq_length_filter_add fun q => decide (relevant m q)).symm

/-- **The ledger covers the table**: every table entry at an MDIG input of a message that has no stored outcome
is a probe of the ledger. -/
def Covers (s : DState) : Prop :=
  ∀ (m : Message) (c : BitVec 56) (R : BitVec 128), s.out m = none →
    s.table (Spec.mdigQuery c R m) ≠ none → Spec.mdigQuery c R m ∈ pending s

theorem covers_init (tape : List Row) : Covers (init tape) := fun _ _ _ _ h => absurd rfl h

/-- A probe keeps the ledger covering the table. -/
theorem covers_probe {q : Query} {s : DState} (h : Covers s) :
    ∀ z ∈ support (probeStep q s), Covers z.2 := by
  intro z hz m c R hm hc
  have hmem : ∀ x, x ∈ pending s → x ∈ (q :: s.probes).filter (unsettled s.out) := fun x hx =>
    List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩
  rcases probeStep_support hz with ⟨-, hz2⟩ | ⟨-, hz2⟩
  · rw [hz2] at hm hc ⊢
    exact hmem _ (h m c R hm hc)
  · rw [hz2] at hm hc ⊢
    change s.out m = none at hm
    change s.table.cacheQuery q z.1 (Spec.mdigQuery c R m) ≠ none at hc
    change _ ∈ (q :: s.probes).filter (unsettled s.out)
    by_cases heq : Spec.mdigQuery c R m = q
    · refine List.mem_filter.mpr ⟨heq ▸ List.mem_cons_self, ?_⟩
      rw [unsettled_mdig, hm]
      rfl
    · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hc
      exact hmem _ (h m c R hm hc)

/-- A request keeps the ledger covering the table: a first request of `m` writes at MDIG inputs of `m` only and
settles the probes relevant to `m` only. -/
theorem covers_request {n : ℕ} {m : Message} {s : DState} (h : Covers s) :
    ∀ z ∈ support (requestStep n m s), Covers z.2 := by
  intro z hz m' c R hm' hc
  rcases requestStep_support hz with ⟨-, hz2⟩ | ⟨-, t₀, -, -, hz2⟩
  · rw [hz2] at hm' hc ⊢
    exact h m' c R hm' hc
  · rw [hz2] at hm' hc ⊢
    rw [pending_program]
    change Function.update s.out m (some _) m' = none at hm'
    change install (pts m z.1.1) _ s.table (Spec.mdigQuery c R m') ≠ none at hc
    have hne : m' ≠ m := by
      rintro rfl
      rw [Function.update_self] at hm'
      cases hm'
    rw [Function.update_of_ne hne] at hm'
    rw [install_of_relevant_ne hne ⟨c, R, rfl⟩] at hc
    refine List.mem_filter.mpr ⟨h m' c R hm' hc, ?_⟩
    have hrel : ¬ relevant m (Spec.mdigQuery c R m') := fun hr => hne (relevant_unique ⟨c, R, rfl⟩ hr)
    simp [hrel]

/-- **The conditional rate of the flag at a request.** From a state whose ledger covers the table and whose
flag is down, a request raises the flag with probability at most `priorCount m (pending s) * 2^-128` if `m` has
no stored outcome, and never otherwise. -/
theorem advance_rate (n : ℕ) (m : Message) {s : DState} (h : Covers s) (h0 : s.advance = false) :
    Pr[fun z => z.2.advance = true | requestStep n m s] ≤
      (if s.out m = none then (priorCount m (pending s) : ℝ≥0∞) else 0) * Skeleton.unit := by
  classical
  by_cases hm : s.out m = none
  · rw [requestStep_none hm, if_pos hm, probEvent_bind_eq_expectedValue]
    have hW := prob_wide_le_at m s.table (pending s) fun c R hc => h m c R hm hc
    rw [← expectedValue_ite_one] at hW
    refine le_trans (expectedValue_mono _ fun R => ?_) hW
    by_cases hWR : Wide m s.table R
    · rw [if_pos hWR]
      exact probEvent_le_one
    · rw [if_neg hWR]
      refine le_of_eq (probEvent_eq_zero fun z hz hflag => ?_)
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t₀, -, rfl⟩ := hz
      change (s.advance || decide (Wide m s.table R)) = true at hflag
      rw [h0, decide_eq_false hWR] at hflag
      cases hflag
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hm
    rw [requestStep_some ho, if_neg hm, zero_mul]
    exact le_of_eq (probEvent_eq_zero fun z hz hflag => by
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rw [h0] at hflag
      cases hflag)

/-! ### The whole run -/

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- The query that a step of the game logs as a probe of the digest component. -/
def probeOf : ι ⊕ Op → Option Query
  | .inr (.probe q) => some q
  | _ => none

/-- The conditional cost of a step for the WIDE flag: `priorCount * 2^-128` at a first request. -/
noncomputable def advCost : ι ⊕ Op → S × DState → ℝ≥0∞
  | .inr (.request m), st =>
      (if st.2.out m = none then (priorCount m (pending st.2) : ℝ≥0∞) else 0) * Skeleton.unit
  | _, _ => 0

/-- Every step logs exactly its probe. -/
theorem probes_log (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (q : ι ⊕ Op) (st : S × DState) :
    ∀ x ∈ support (((hb.parallelStateT (digest n)) q).run st),
      x.2.2.probes = SecBase.PublicTrace.extend (spec := Base + DigestSpec) probeOf q st.2.probes := by
  obtain ⟨s, d⟩ := st
  intro x hx
  rcases q with b | (q' | m)
  · rw [parallel_inl, support_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rfl
  · rw [parallel_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rcases probeStep_support hw with ⟨-, hw2⟩ | ⟨-, hw2⟩ <;>
    · exact congrArg DState.probes hw2
  · rw [parallel_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rcases requestStep_support hw with ⟨-, hw2⟩ | ⟨-, t₀, -, -, hw2⟩ <;>
    · change w.2.probes = d.probes
      rw [hw2] <;> rfl

/-- Every step keeps the ledger covering the table. -/
theorem covers_next (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (q : ι ⊕ Op) (st : S × DState)
    (hv : Covers st.2) :
    ∀ x ∈ support (((hb.parallelStateT (digest n)) q).run st), Covers x.2.2 := by
  obtain ⟨s, d⟩ := st
  intro x hx
  rcases q with b | (q' | m)
  · rw [parallel_inl, support_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    exact hv
  · rw [parallel_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact covers_probe hv w hw
  · rw [parallel_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact covers_request hv w hw

/-- The conditional rate of the flag at every step. -/
theorem advance_rate_run (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (q : ι ⊕ Op)
    (st : S × DState) (hv : Covers st.2) (h0 : ¬ st.2.advance = true) :
    Pr[fun x => x.2.2.advance = true | ((hb.parallelStateT (digest n)) q).run st] ≤ advCost q st := by
  obtain ⟨s, d⟩ := st
  have hd : d.advance = false := by simpa using h0
  rcases q with b | (q' | m)
  · rw [parallel_inl, probEvent_map]
    exact le_of_eq (probEvent_eq_zero fun w _ hf => h0 hf)
  · rw [parallel_inr, probEvent_map]
    refine le_of_eq (probEvent_eq_zero fun w hw hf => h0 ?_)
    change w.2.advance = true at hf
    rcases probeStep_support hw with ⟨-, hw2⟩ | ⟨-, hw2⟩ <;>
    · rw [hw2] at hf
      exact hf
  · rw [parallel_inr, probEvent_map]
    exact advance_rate n m hv hd

/-- **The credit step.** The conditional cost of a step, plus the expected ledger after it, is at most what the
step's probe pays plus the ledger before it. -/
theorem advance_credit (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (q : ι ⊕ Op)
    (st : S × DState) :
    advCost q st + expectedValue (((hb.parallelStateT (digest n)) q).run st)
        (fun x => ((pending x.2.2).length : ℝ≥0∞) * Skeleton.unit) ≤
      SecBase.PublicTrace.charge (spec := Base + DigestSpec) probeOf advanceRate q st +
        ((pending st.2).length : ℝ≥0∞) * Skeleton.unit := by
  obtain ⟨s, d⟩ := st
  rcases q with b | (q' | m)
  · refine add_le_add le_rfl (expectedValue_le_of_support fun x hx => ?_)
    rw [parallel_inl, support_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    exact le_rfl
  · change (0 : ℝ≥0∞) + _ ≤ advanceRate q' + _
    rw [zero_add]
    refine expectedValue_le_of_support fun x hx => ?_
    rw [parallel_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hp : pending w.2 = (q' :: d.probes).filter (unsettled d.out) := by
      rcases probeStep_support hw with ⟨-, hw2⟩ | ⟨-, hw2⟩ <;>
      · exact congrArg pending hw2
    change ((pending w.2).length : ℝ≥0∞) * Skeleton.unit ≤ _
    rw [hp]
    by_cases hu : unsettled d.out q' = true
    · rw [List.filter_cons_of_pos hu, List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm]
      refine add_le_add (le_of_eq ?_) le_rfl
      unfold advanceRate
      rw [if_pos (unsettled_class hu)]
    · rw [List.filter_cons_of_neg hu]
      exact le_add_self
  · change (if d.out m = none then (priorCount m (pending d) : ℝ≥0∞) else 0) * Skeleton.unit + _ ≤
      (0 : ℝ≥0∞) + _
    rw [zero_add]
    by_cases hm : d.out m = none
    · rw [if_pos hm]
      have hbal : (priorCount m (pending d) : ℝ≥0∞) * Skeleton.unit +
          (((pending d).filter fun q => !decide (relevant m q)).length : ℝ≥0∞) * Skeleton.unit =
          ((pending d).length : ℝ≥0∞) * Skeleton.unit := by
        rw [← add_mul, ← Nat.cast_add, Nat.add_comm, pending_balance]
      rw [← hbal]
      refine add_le_add le_rfl (expectedValue_le_of_support fun x hx => ?_)
      rw [parallel_inr, support_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rcases requestStep_support hw with ⟨hs, -⟩ | ⟨-, t₀, -, -, hw2⟩
      · rw [hm] at hs
        cases hs
      · change ((pending w.2).length : ℝ≥0∞) * Skeleton.unit ≤ _
        rw [hw2, pending_program]
    · rw [if_neg hm, zero_mul, zero_add]
      refine expectedValue_le_of_support fun x hx => ?_
      rw [parallel_inr, support_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rcases requestStep_support hw with ⟨-, hw2⟩ | ⟨hs, -⟩
      · change ((pending w.2).length : ℝ≥0∞) * Skeleton.unit ≤ _
        rw [hw2]
      · exact absurd hs hm

/-- **The WIDE flag is charged `2^-128` per probe of MDIG class.** For every handler `hb` of the rest of the
game, every program over `Base + DigestSpec`, every state `s` of the rest and every tape: in the programmed game
on that tape, the flag `advance` is raised with probability at most the expected sum of `advanceRate` over the
probes logged by the digest component. -/
theorem advance_charged (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (tape : List Row) :
    Pr[fun z => z.2.2.advance = true |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape))
        (fun z => (z.2.2.probes.map advanceRate).sum) := by
  have h1 := flag_le_sumRisk (hb.parallelStateT (digest n)) (fun st : S × DState => st.2.advance = true)
    advCost (fun st => Covers st.2) (covers_next n hb) (advance_rate_run n hb) p (s, init tape)
    (covers_init tape) (by simp [init])
  have h2 := SecBase.QueryRisk.amortize (hb.parallelStateT (digest n)) advCost p (s, init tape)
    (SecBase.PublicTrace.charge (spec := Base + DigestSpec) probeOf advanceRate)
    (fun st : S × DState => ((pending st.2).length : ℝ≥0∞) * Skeleton.unit) (advance_credit n hb)
  have h3 := expected_log (hb.parallelStateT (digest n)) (fun st : S × DState => st.2.probes)
    (probeOf (ι := ι)) (probes_log n hb) advanceRate p (s, init tape)
  have hzero : ((pending (init tape)).length : ℝ≥0∞) * Skeleton.unit = 0 := by
    simp [pending, init]
  have hnil : (((init tape).probes).map advanceRate).sum = 0 := by simp [init]
  rw [h3]
  change _ ≤ _ + (((init tape).probes).map advanceRate).sum
  rw [hnil, add_zero]
  refine h1.trans (h2.trans_eq ?_)
  change _ + ((pending (init tape)).length : ℝ≥0∞) * Skeleton.unit = _
  rw [hzero, add_zero]

/-- The same with `2^-128` for every logged probe. -/
theorem advance_charged_count (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (tape : List Row) :
    Pr[fun z => z.2.2.advance = true |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape))
        (fun z => (z.2.2.probes.length : ℝ≥0∞) * Skeleton.unit) := by
  refine (advance_charged n hb p s tape).trans (expectedValue_mono _ fun z => ?_)
  induction z.2.2.probes with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm]
    exact add_le_add ih (advanceRate_le q)

end Run

end ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger

#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.flag_le_sumRisk
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.expected_log
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.pending_program
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.pending_balance
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.covers_probe
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.covers_request
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.advance_rate
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.advance_credit
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.advance_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger.advance_charged_count
