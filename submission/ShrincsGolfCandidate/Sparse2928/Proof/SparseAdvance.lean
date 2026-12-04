/- Adapted from the public V3 SecAdvance proof (807e59fc). The sparse scheme uses
   its physical digest frame and its full 256-bit acceptance predicate. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigestReplay
import ShrincsGolfCandidate.V3.SecCodec
import ShrincsGolfCandidate.V3.BlindCore

namespace ShrincsGolfCandidate.V3.SparseAdvance

open ShrincsGolf Requests SecCodec Spec BgsCode OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem pack_loNode (x : BitVec 256) : Spec.packNode16 (loNode x) = x.extractLsb' 0 128 := encodeNode_loNode x

theorem uniform_loNode (target : Node) :
    Pr[fun x : BitVec 256 => loNode x = target | ($ᵗ BitVec 256)] = BlindCore.risk := by
  have he (x : BitVec 256) :
      loNode x = target ↔ x.extractLsb' 0 128 = Spec.packNode16 target := by
    rw [← pack_loNode]
    exact ⟨congrArg _, fun h => by
      simpa only [Spec.unpackNode16_packNode16] using congrArg Spec.unpackNode16 h⟩
  simp only [he]
  exact BlindCore.uniform_low_answer _

def wireDigest (c : Nat) (r : Node) (m : Message) : Query :=
  _root_.Sparse2928.digestQ c (Spec.packNode16 r) m

def Addresses (m : Message) (q : Query) : Prop :=
  ∃ ctr r, wireDigest ctr r m = q

def Matches (m : Message) (r : Node) (q : Query) : Prop :=
  ∃ ctr, wireDigest ctr r m = q

theorem matches_message {m m' : Message} {r r' : Node} {q : Query}
    (h : Matches m r q) (h' : Matches m' r' q) : m = m' := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have w:=qBlock1_words (by simpa only [wireDigest,_root_.Sparse2928.digestQ] using hc'.symm)
  exact message_eq_of_words w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2.1

noncomputable abbrev advanceRate := Sparse2928.UpperSecurity.advanceRate

theorem advance_guess (q : Query) (msg : Message) :
    Pr[fun x : BitVec 256 => Matches msg (loNode x) q | ($ᵗ BitVec 256)] ≤ advanceRate q := by
  simpa only [Matches,wireDigest,pack_loNode,Sparse2928.UpperSecurity.AdvanceHit] using
    Sparse2928.UpperSecurity.advance_guess q msg

theorem advance_trace (qs : List Query) (msg : Message) :
    Pr[fun x : BitVec 256 => ∃ q ∈ qs, Matches msg (loNode x) q | ($ᵗ BitVec 256)] ≤
      (qs.map advanceRate).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (probEvent_or_le _ _ _).trans (add_le_add (advance_guess q msg) ih)

abbrev Counter := Fin (2 ^ 25)

/-- A tape row contains a full PRF reply and independent H_MSG answers. -/
abbrev Row := BitVec 256 × (Counter → BitVec 256)

def draw : ProbComp Row := do
  let r ← $ᵗ BitVec 256
  let ds ← $ᵗ (Counter → BitVec 256)
  pure (r, ds)

def sample : Nat → ProbComp (List Row)
  | 0 => pure []
  | n + 1 => do
    let row ← draw
    let tail ← sample n
    return row :: tail

theorem sample_length {n : Nat} {t : List Row} (h : t ∈ support (sample n)) :
    t.length = n := by
  induction n generalizing t with
  | zero => simpa [sample] using h
  | succ n ih =>
    simp only [sample, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨r, _, tail, ht, rfl⟩ := h
    simp only [List.length_cons, ih ht]

theorem draw_randomizer : 𝒮[Prod.fst <$> draw] = 𝒮[$ᵗ BitVec 256] := by
  simp only [draw, map_bind, map_pure]
  apply evalSPMF_ext
  intro x
  rw [probOutput_bind_eq_tsum]
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  simp only [← probOutput_bind_eq_tsum, bind_pure]


noncomputable def stop (r : Row) : Option Nat :=
  findCtrAux (fun ctr => (Sparse2928.SampleTape.decode (r.2 (Fin.ofNat _ ctr))).isSome) (2 ^ 25) 0

def digestQuery (m : Message) (r : Row) (c : Counter) : Query :=
  wireDigest c.val (loNode r.1) m

def Active (r : Row) (c : Counter) : Prop :=
  ∀ n, stop r = some n → c.val ≤ n

theorem digestQuery_injective (m : Message) (r : Row) :
    Function.Injective (digestQuery m r) := by
  intro a b eq
  exact _root_.Sparse2928.digest_inj (Spec.packNode16 (loNode r.1)) m eq

noncomputable def programmedAnswer (m : Message) (r : Row) (q : Query) : Option (BitVec 256) := by
  classical
  exact if he : ∃ c, Active r c ∧ digestQuery m r c = q then some (r.2 (Classical.choose he)) else none

theorem programmedAnswer_at (m : Message) (r : Row) (c : Counter) (hc : Active r c) :
    programmedAnswer m r (digestQuery m r c) = some (r.2 c) := by
  classical
  have he : ∃ j, Active r j ∧ digestQuery m r j = digestQuery m r c := ⟨c, hc, rfl⟩
  rw [programmedAnswer, dif_pos he, digestQuery_injective m r (Classical.choose_spec he).2]

theorem programmedAnswer_address {m : Message} {r : Row} {q : Query} {x : BitVec 256}
    (h : programmedAnswer m r q = some x) : Matches m (loNode r.1) q := by
  unfold programmedAnswer at h
  split at h
  next hex => exact ⟨(Classical.choose hex).val, (Classical.choose_spec hex).2⟩
  next => cases h

attribute [local irreducible] programmedAnswer stop digestQuery

structure State where
  cache : QueryCache HashSpec
  signed : Message → Option Row

def initial : State := ⟨∅, fun _ => none⟩

noncomputable def install (s : State) (m : Message) (r : Row) : State where
  cache := fun q => (programmedAnswer m r q).or (s.cache q)
  signed := Function.update s.signed m (some r)

theorem install_cache (s : State) (m : Message) (r : Row) (q : Query) :
    (install s m r).cache q = (programmedAnswer m r q).or (s.cache q) := rfl

noncomputable def signFrom (s : State) (m : Message) (t : List Row) : ProbComp (Row × State × List Row) :=
  match s.signed m with
  | some r => pure (r, s, t)
  | none =>
    match t with
    | [] => (fun r => (r, install s m r, [])) <$> draw
    | r :: ts => pure (r, install s m r, ts)

def advance (s : State) (m : Message) (r : Row) : Prop :=
  ∃ q, Matches m (loNode r.1) q ∧ (s.cache q).isSome

def Coherent (s : State) : Prop :=
  ∀ m r, s.signed m = some r →
    ∀ c, Active r c → s.cache (digestQuery m r c) = some (r.2 c)

theorem initial_coherent : Coherent initial := by simp [Coherent, initial]

theorem install_coherent {s : State} (h : Coherent s) (m : Message) (r : Row) :
    Coherent (install s m r) := by
  intro n t he c hc
  by_cases hn : n = m
  · subst n
    have ht : r = t := by
      change Function.update s.signed m (some r) m = some t at he
      simpa only [Function.update_self, Option.some.injEq] using he
    subst t
    rw [install_cache, programmedAnswer_at m r c hc]
    rfl
  · have hs : s.signed n = some t := by
      simpa only [install, Function.update_of_ne hn] using he
    have miss : programmedAnswer m r (digestQuery n t c) = none := by
      cases hq : programmedAnswer m r (digestQuery n t c) with
      | none => rfl
      | some x =>
        have hit := programmedAnswer_address hq
        have hh : Matches n (loNode t.1) (digestQuery n t c) := ⟨c.val, by unfold digestQuery; rfl⟩
        exact (hn (matches_message hh hit)).elim
    rw [install_cache, miss, Option.none_or]
    exact h n t hs c hc

def raw (q : Query) (s : State) : ProbComp (BitVec 256 × State) :=
  (fun z => (z.1, {s with cache := z.2})) <$> (HashSpec.randomOracle q).run s.cache

def Extends (before after : State) : Prop :=
  ∀ q y, before.cache q = some y → after.cache q = some y

theorem Extends.refl (s : State) : Extends s s :=
  fun _ _ h => h

theorem Extends.trans {a b c : State} (ab : Extends a b) (bc : Extends b c) : Extends a c :=
  fun q y h => bc q y (ab q y h)

theorem install_extends (s : State) (m : Message) (r : Row) (clear : ¬ advance s m r) :
    Extends s (install s m r) := by
  intro q y old
  rw [install_cache]
  cases hq : programmedAnswer m r q with
  | none => exact old
  | some x =>
    exact (clear ⟨q, programmedAnswer_address hq, by simp [old]⟩).elim

theorem raw_extends (s : State) (q : Query) (out : BitVec 256 × State)
    (run : out ∈ support (raw q s)) : Extends s out.2 ∧ out.2.cache q = some out.1 := by
  rw [raw, support_map] at run
  obtain ⟨⟨value, cache⟩, h, rfl⟩ := run
  rw [randomOracle.run_eq] at h
  cases hc : s.cache q with
  | some previous =>
    simp only [hc, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Extends.refl s, hc⟩
  | none =>
    simp only [hc, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h
    refine ⟨?_, QueryCache.cacheQuery_self _ _ _⟩
    intro r y old
    have ne : r ≠ q := by
      rintro rfl
      rw [hc] at old
      cases old
    exact (QueryCache.cacheQuery_of_ne _ _ ne).trans old

theorem first_signing_advance (s : State) (m : Message) (qs : List Query)
    (prior : ∀ q r, Matches m r q → (s.cache q).isSome → q ∈ qs) :
    Pr[advance s m | draw] ≤ (qs.map advanceRate).sum := by
  have sub : ∀ r ∈ support draw, advance s m r → ∃ q ∈ qs, Matches m (loNode r.1) q := by
    rintro r _ ⟨q, hm, cached⟩
    exact ⟨q, prior q _ hm cached, hm⟩
  refine (probEvent_mono sub).trans ?_
  change Pr[(fun x : BitVec 256 => ∃ q ∈ qs, Matches m (loNode x) q) ∘ Prod.fst | draw] ≤ _
  rw [← probEvent_map, ← probEvent_evalSPMF, draw_randomizer, probEvent_evalSPMF]
  exact advance_trace qs m

/-! The advance monitor settles pending calls by message. All H_MSG counters
    for a message use the same randomizer guess, and a message is settled once. -/

private noncomputable def pending (m : Message) (qs : List Query) : List Query := by
  classical
  exact qs.filter fun q => decide (Addresses m q)

private noncomputable def settle (m : Message) (qs : List Query) : List Query := by
  classical
  exact qs.filter fun q => !decide (Addresses m q)

private def Covers (s : SparseAdvance.State) (qs : List Query) : Prop :=
  ∀ m, s.signed m = none → ∀ q r, Matches m r q → (s.cache q).isSome → q ∈ qs

private theorem covers_initial : Covers SparseAdvance.initial [] := by
  simp [Covers, SparseAdvance.initial]

private theorem pending_covers {s : SparseAdvance.State} {qs : List Query} (h : Covers s qs)
    (m : Message) (fresh : s.signed m = none) (q : Query) (r : Node)
    (hit : Matches m r q) (cached : (s.cache q).isSome) : q ∈ pending m qs := by
  obtain ⟨ctr, he⟩ := hit
  simp only [pending, List.mem_filter, decide_eq_true_eq]
  exact ⟨h m fresh q r ⟨ctr, he⟩ cached, ⟨ctr, r, he⟩⟩

private theorem ledger_partition {α : Type} [AddCommMonoid α] (cost : Query → α)
    (m : Message) (qs : List Query) :
    ((pending m qs).map cost).sum + ((settle m qs).map cost).sum = (qs.map cost).sum := by
  classical
  induction qs with
  | nil => simp [pending, settle]
  | cons q qs ih =>
    by_cases h : Addresses m q
    · simp only [pending, settle, List.filter_cons, h, decide_true, Bool.not_true, if_true,
        List.map_cons, List.sum_cons, Bool.false_eq_true, if_false] at ih ⊢
      rw [add_assoc, ih]
    · simp only [pending, settle, List.filter_cons, h, decide_false, Bool.not_false, if_true,
        List.map_cons, List.sum_cons, Bool.false_eq_true, if_false] at ih ⊢
      rw [← add_left_comm, ih]

private theorem install_covers {s : SparseAdvance.State} {qs : List Query} (h : Covers s qs)
    (m : Message) (row : Row) : Covers (SparseAdvance.install s m row) (settle m qs) := by
  intro n fresh q r hit cached
  have hn : n ≠ m := by
    rintro rfl
    simp only [SparseAdvance.install, Function.update_self, reduceCtorEq] at fresh
  have hf : s.signed n = none := by
    simpa only [SparseAdvance.install, Function.update_of_ne hn] using fresh
  have none : programmedAnswer m row q = none := by
    cases hq : programmedAnswer m row q with
    | none => rfl
    | some x => exact (hn (matches_message hit (programmedAnswer_address hq))).elim
  rw [install_cache, none, Option.none_or] at cached
  simp only [settle, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨h n hf q r hit cached, ?_⟩
  rintro ⟨ctr, r', he⟩
  exact hn (matches_message hit (show Matches m r' q from ⟨ctr, he⟩))

private theorem raw_covers {s : SparseAdvance.State} {qs : List Query} (h : Covers s qs) (q : Query)
    (out : BitVec 256 × SparseAdvance.State) (run : out ∈ support (SparseAdvance.raw q s)) :
    Covers out.2 (q :: qs) := by
  rw [SparseAdvance.raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact fun m hm p r hp cached => List.mem_cons_of_mem q (h m hm p r hp cached)
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl, rfl⟩ := hc
    intro m hm p r hp cached
    by_cases eq : p = q
    · exact List.mem_cons.mpr (Or.inl eq)
    · apply List.mem_cons_of_mem q (h m hm p r hp ?_)
      change (s.cache.cacheQuery q y p).isSome = true at cached
      rwa [QueryCache.cacheQuery_of_ne _ _ eq] at cached

open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.V3.BlindCore

abbrev TapeSpec := World + (Message →ₒ Row)

def ordinary : QueryImpl World (StateT State ProbComp)
  | .inl n => fun s => (fun x => (x, s)) <$> query (spec := unifSpec) n
  | .inr q => fun s => raw q s

/-- The signer can request a row; the public side only sees ordinary replies. -/
noncomputable def programmed : QueryImpl TapeSpec (StateT State ProbComp)
  | .inl q => ordinary q
  | .inr m => fun s => (fun z => (z.1, z.2.1)) <$> signFrom s m []

noncomputable def digestRun {α : Type} (p : OracleComp TapeSpec α) : State → List Row → ProbComp (α × State) :=
  OracleComp.construct (fun a s _ => pure (a, s)) (fun q _ rec s t =>
    match q with
    | .inl q => (ordinary q).run s >>= fun z => rec z.1 z.2 t
    | .inr m => signFrom s m t >>= fun z => rec z.1 z.2.1 z.2.2) p

/-- Presampling a tape and discarding its unused suffix has the same law as
    drawing on each first signing request, including after tape exhaustion. -/
theorem digest_presample {α : Type} (p : OracleComp TapeSpec α) (s : State) (n : Nat) :
    𝒮[sample n >>= fun t => digestRun p s t] = 𝒮[(simulateQ programmed p).run s] := by
  induction p using OracleComp.inductionOn generalizing s n with
  | pure a =>
    change 𝒮[sample n >>= fun _ => pure (a, s)] = 𝒮[(pure (a, s) : ProbComp _)]
    apply evalSPMF_ext
    intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind]
    cases q with
    | inl q =>
      change 𝒮[sample n >>= fun t => (ordinary q).run s >>= fun z => digestRun (k z.1) z.2 t] =
        𝒮[(ordinary q).run s >>= fun z => (simulateQ programmed (k z.1)).run z.2]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun z => ih z.1 z.2 n
    | inr m =>
      change 𝒮[sample n >>= fun t => signFrom s m t >>= fun z => digestRun (k z.1) z.2.1 z.2.2] =
        𝒮[((fun z => (z.1, z.2.1)) <$> signFrom s m []) >>= fun z => (simulateQ programmed (k z.1)).run z.2]
      cases hs : s.signed m with
      | some r =>
        simpa only [signFrom, hs, pure_bind, map_pure] using ih r s n
      | none =>
        simp only [signFrom, hs, Functor.map_map, bind_map_left]
        cases n with
        | zero =>
          simp only [sample, pure_bind, bind_map_left]
          exact evalSPMF_bind_congr' _ fun r => by
            simpa only [sample, pure_bind] using ih r (install s m r) 0
        | succ n =>
          simp only [sample, bind_assoc, pure_bind]
          exact evalSPMF_bind_congr' _ fun r => ih r (install s m r) n

/-- Track a deterministic observation alongside the digest oracle, using the
    same effects and tape consumption as the untracked interpreter. -/
noncomputable def trackedHandler {σ : Type}
    (record : (q : TapeSpec.Domain) → TapeSpec.Range q → State → σ → σ) :
    QueryImpl TapeSpec (StateT (State × σ × List Row) ProbComp) :=
  fun q st =>
    let result : ProbComp (TapeSpec.Range q × State × List Row) := match q with
      | .inl w => (fun x => (x.1, x.2, st.2.2)) <$> (ordinary w).run st.1
      | .inr m => signFrom st.1 m st.2.2
    (fun x => (x.1, x.2.1, record q x.1 st.1 st.2.1, x.2.2)) <$> result

theorem tracked_presample {α σ : Type}
    (record : (q : TapeSpec.Domain) → TapeSpec.Range q → State → σ → σ)
    (p : OracleComp TapeSpec α) (s : State) (ghost : σ) (n : Nat) :
    let run (t : List Row) := (fun z : α × (State × σ × List Row) => (z.1, z.2.1, z.2.2.1)) <$>
      (simulateQ (trackedHandler record) p).run (s, ghost, t)
    𝒮[sample n >>= run] = 𝒮[run []] := by
  dsimp only
  induction p using OracleComp.inductionOn generalizing s ghost n with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    apply evalSPMF_ext
    intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | query_bind q k ih =>
    have exec (t : List Row) :
        (simulateQ (trackedHandler record) ((liftM (TapeSpec.query q) : OracleComp TapeSpec _) >>= k)).run
            (s, ghost, t) =
          ((trackedHandler record q).run (s, ghost, t) >>= fun z =>
            (simulateQ (trackedHandler record) (k z.1)).run z.2) := by
      rw [run_simulateQ_query_bind]
    simp only [exec, map_bind]
    simp only [trackedHandler, StateT.run]
    cases q with
    | inl w =>
      simp only [Functor.map_map, bind_map_left]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun x => ih x.1 x.2 (record (.inl w) x.1 s ghost) n
    | inr m =>
      simp only [bind_map_left, signFrom]
      cases hs : s.signed m with
      | some r =>
        simp only [pure_bind]
        exact ih r s (record (.inr m) r s ghost) n
      | none =>
        cases n with
        | zero => rfl
        | succ n =>
          simp only [sample, bind_assoc, pure_bind, bind_map_left]
          exact evalSPMF_bind_congr' _ fun r => ih r (install s m r) (record (.inr m) r s ghost) n


private theorem mean_indicator {α : Type} (p : ProbComp α) (e : α → Prop) [DecidablePred e] :
    expectedValue p (fun x => if e x then 1 else 0) = Pr[e | p] := by
  classical
  rw [expectedValue, probEvent_eq_tsum_ite]
  apply tsum_congr
  intro x
  by_cases hx : e x <;> simp [hx]

private def probes : TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

private def AdvanceMark (s : SparseAdvance.State) :
    (q : TapeSpec.Domain) → TapeSpec.Range q → Prop
  | .inr m, r => s.signed m = none ∧ SparseAdvance.advance s m r
  | _, _ => False

private noncomputable def ledger (s : SparseAdvance.State) (qs : List Query) :
    TapeSpec.Domain → List Query
  | .inl (.inr q) => q :: qs
  | .inr m => if s.signed m = none then settle m qs else qs
  | _ => qs

private noncomputable def advanceCost (s : SparseAdvance.State) (qs : List Query) :
    TapeSpec.Domain → ENNReal
  | .inr m => if s.signed m = none then ((pending m qs).map advanceRate).sum else 0
  | _ => 0

private theorem advance_balance (s : SparseAdvance.State) (qs : List Query) (q : TapeSpec.Domain) :
    advanceCost s qs q + ((ledger s qs q).map advanceRate).sum =
      ((probes q).map advanceRate).sum + (qs.map advanceRate).sum := by
  cases q with
  | inl w => cases w <;> simp [ledger, advanceCost, probes]
  | inr m =>
    by_cases h : s.signed m = none
    · simpa only [ledger, advanceCost, h, if_true, probes, List.map_nil, List.sum_nil, zero_add]
        using ledger_partition advanceRate m qs
    · simp [ledger, advanceCost, probes, h]

private theorem advance_step (s : SparseAdvance.State) (qs : List Query) (inv : Covers s qs)
    (q : TapeSpec.Domain) :
    Pr[fun z => AdvanceMark s q z.1 | (programmed q).run s] ≤ advanceCost s qs q := by
  cases q with
  | inl w => cases w <;> simp [AdvanceMark, advanceCost]
  | inr m =>
    cases h : s.signed m with
    | some row => simp [AdvanceMark, h, advanceCost]
    | none =>
      simp only [AdvanceMark, advanceCost, h, true_and, if_true, programmed,
        SparseAdvance.signFrom, StateT.run, Functor.map_map, probEvent_map, Function.comp_def]
      exact first_signing_advance s m (pending m qs) (pending_covers inv m h)

private theorem advance_covers (s : SparseAdvance.State) (qs : List Query) (inv : Covers s qs)
    (q : TapeSpec.Domain) (out : TapeSpec.Range q × SparseAdvance.State)
    (run : out ∈ support ((programmed q).run s)) : Covers out.2 (ledger s qs q) := by
  cases q with
  | inl w =>
    cases w with
    | inl n =>
      simp only [programmed, ordinary, StateT.run, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact inv
    | inr q => exact raw_covers inv q out run
  | inr m =>
    cases h : s.signed m with
    | some row =>
      simp only [programmed, StateT.run, SparseAdvance.signFrom, h, map_pure, mem_support_pure_iff] at run
      subst out
      simpa only [ledger, h, reduceCtorEq, if_false] using inv
    | none =>
      simp only [programmed, StateT.run, SparseAdvance.signFrom, h, Functor.map_map, support_map] at run
      obtain ⟨r, _, rfl⟩ := run
      simpa only [Function.comp_def, ledger, h, if_true] using install_covers inv m r

structure AdvanceObserved (α : Type) where
  output : α
  state : SparseAdvance.State
  calls : List Query
  hit : Bool

noncomputable def advanceObserved {α : Type} (p : OracleComp TapeSpec α) :
    SparseAdvance.State → ProbComp (AdvanceObserved α) := by
  classical
  exact OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← (programmed q).run s
    (fun z => {z with
      calls := probes q ++ z.calls
      hit := decide (AdvanceMark s q v) || z.hit}) <$> rec v s') p

private theorem advance_charge {α : Type} (p : OracleComp TapeSpec α)
    (s : SparseAdvance.State) (qs : List Query) (inv : Covers s qs) :
    Pr[fun z => z.hit = true | advanceObserved p s] ≤
      expectedValue (advanceObserved p s) (fun z => (z.calls.map advanceRate).sum) + (qs.map advanceRate).sum := by
  classical
  induction p using OracleComp.inductionOn generalizing s qs with
  | pure a => simp [advanceObserved, construct_pure]
  | query_bind q k ih =>
    simp only [advanceObserved, construct_query_bind]
    let next := (programmed q).run s
    let rest (x : TapeSpec.Range q × SparseAdvance.State) := advanceObserved (k x.1) x.2
    let mark (x : TapeSpec.Range q × SparseAdvance.State) (z : AdvanceObserved α) :=
      {z with
        calls := probes q ++ z.calls
        hit := decide (AdvanceMark s q x.1) || z.hit}
    change Pr[fun z => z.hit = true | next >>= fun x => mark x <$> rest x] ≤
      expectedValue (next >>= fun x => mark x <$> rest x) (fun z => (z.calls.map advanceRate).sum) + (qs.map advanceRate).sum
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    simp only [map_eq_pure_bind, expectedValue_bind, expectedValue_pure, mark, List.map_append, List.sum_append,
      expectedValue_add, expectedValue_const, add_assoc]
    rw [add_left_comm, ← advance_balance s qs q, ← add_assoc, add_right_comm]
    let unpaid := ((ledger s qs q).map advanceRate).sum
    calc
      _ ≤ expectedValue next (fun x =>
          expectedValue (rest x) (fun z => (z.calls.map advanceRate).sum) + unpaid +
            if AdvanceMark s q x.1 then 1 else 0) := by
        apply expectedValue_mono_of_support
        intro x hx
        rw [← map_eq_pure_bind, probEvent_map]
        by_cases hit : AdvanceMark s q x.1
        · simp only [hit, if_true]
          exact probEvent_le_one.trans le_add_self
        · simp only [hit, if_false, decide_false, Bool.false_or, add_zero, Function.comp_def]
          exact ih x.1 x.2 (ledger s qs q) (advance_covers s qs inv q x hx)
      _ = _ + unpaid + Pr[fun z => AdvanceMark s q z.1 | next] := by
        simp only [expectedValue_add, expectedValue_const, mean_indicator]
      _ ≤ _ := add_le_add le_rfl (advance_step s qs inv q)

/-- The prior-digest event is paid for by the raw-query transcript. The
    ledger discharges each pending query at the signer's first use of its message. -/
theorem advance_monitor_bound {α : Type} (p : OracleComp TapeSpec α) :
    Pr[fun z => z.hit = true | advanceObserved p SparseAdvance.initial] ≤
      expectedValue (advanceObserved p SparseAdvance.initial) (fun z => (z.calls.map advanceRate).sum) := by
  simpa only [List.map_nil, List.sum_nil, add_zero] using
    advance_charge p SparseAdvance.initial [] covers_initial

private theorem advanceObserved_query {α : Type} (q : TapeSpec.Domain)
    (k : TapeSpec.Range q → OracleComp TapeSpec α) (s : SparseAdvance.State) :
    advanceObserved ((TapeSpec.query q : OracleComp TapeSpec _) >>= k) s =
      ((programmed q).run s >>= fun x =>
        (fun z => {z with
          calls := probes q ++ z.calls
          hit := @decide (AdvanceMark s q x.1) (Classical.propDecidable _) || z.hit}) <$>
        advanceObserved (k x.1) x.2) := by
  simp only [advanceObserved, construct_query_bind]


end ShrincsGolfCandidate.V3.SparseAdvance

#print axioms ShrincsGolfCandidate.V3.SparseAdvance.advance_monitor_bound
#print axioms ShrincsGolfCandidate.V3.SparseAdvance.tracked_presample
