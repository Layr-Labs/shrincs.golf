import ShrincsGolfCandidate.V1.Extraction

namespace ShrincsGolfCandidate.V1.SecAdvance

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 512

/-- A first signing request draws the full PRF reply and full message digest. -/
abbrev Row := BitVec 256 × BitVec 256

def draw : ProbComp Row := do
  let r ← $ᵗ BitVec 256
  let d ← $ᵗ BitVec 256
  return (r, d)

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

structure State where
  cache : QueryCache HashSpec
  signed : Message → Option Row

def initial : State := ⟨∅, fun _ => none⟩

def digestQuery (m : Message) (r : Row) : Query := reqHMsg (loNode r.1) m

theorem digestQuery_ne {m n : Message} (h : m ≠ n) (r t : Row) :
    digestQuery m r ≠ digestQuery n t := by
  intro he
  change reqHMsg (loNode r.1) m = reqHMsg (loNode t.1) n at he
  have hp := @Extraction.hMsg_input_injective (loNode r.1, m) (loNode t.1, n) he
  exact h (congrArg Prod.snd hp)

def install (s : State) (m : Message) (r : Row) : State where
  cache := s.cache.cacheQuery (digestQuery m r) r.2
  signed := Function.update s.signed m (some r)

/-- Reusing a signer row does not consume any of the independent tape. -/
def signFrom (s : State) (m : Message) (t : List Row) : ProbComp (Row × State × List Row) :=
  match s.signed m with
  | some r => pure (r, s, t)
  | none =>
    match t with
    | [] => (fun r => (r, install s m r, [])) <$> draw
    | r :: ts => pure (r, install s m r, ts)

/-- Which prior lookup can disagree with the digest programmed on first signing. -/
def advance (s : State) (m : Message) (r : Row) : Prop :=
  (s.cache (digestQuery m r)).isSome

def sharedRow (s : State) (m : Message) (r : Row) : Row :=
  (r.1, (s.cache (digestQuery m r)).getD r.2)

theorem sharedRow_eq (s : State) (m : Message) (r : Row) (clear : ¬ advance s m r) :
    sharedRow s m r = r := by
  have h : s.cache (digestQuery m r) = none := by
    simpa [advance] using clear
  simp [sharedRow, h]

/-- Once a message has a row, later programming of other messages leaves its
    digest lookup unchanged. -/
def Coherent (s : State) : Prop :=
  ∀ m r, s.signed m = some r → s.cache (digestQuery m r) = some r.2

theorem initial_coherent : Coherent initial := by simp [Coherent, initial]

theorem install_coherent {s : State} (h : Coherent s) (m : Message) (r : Row) :
    Coherent (install s m r) := by
  intro n t he
  by_cases hn : n = m
  · subst n
    have ht : r = t := by
      change Function.update s.signed m (some r) m = some t at he
      rw [Function.update_self, Option.some.injEq] at he
      exact he
    subst t
    change s.cache.cacheQuery (digestQuery m r) r.2 (digestQuery m r) = some r.2
    rw [QueryCache.cacheQuery_self]
  · have hs : s.signed n = some t := by
      simpa only [install, Function.update_of_ne hn] using he
    change s.cache.cacheQuery (digestQuery m r) r.2 (digestQuery n t) = some t.2
    rw [QueryCache.cacheQuery_of_ne _ _ (digestQuery_ne hn t r)]
    exact h n t hs

/-- A public digest lookup reads the programmed value when one is present and
    otherwise obtains a full uniform answer. -/
def raw (q : Query) (s : State) : ProbComp (BitVec 256 × State) :=
  (fun z => (z.1, {s with cache := z.2})) <$> (HashSpec.randomOracle q).run s.cache

theorem raw_coherent {s : State} (h : Coherent s) (q : Query)
    (out : BitVec 256 × State) (run : out ∈ support (raw q s)) : Coherent out.2 := by
  rw [raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact h
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨x, _, rfl, rfl⟩ := hc
    intro m r hr
    have hm := h m r hr
    have hne : digestQuery m r ≠ q := by
      intro he
      rw [he, hq] at hm
      cases hm
    change s.cache.cacheQuery q y (digestQuery m r) = some r.2
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact hm

/-- Later cache states preserve the values returned by earlier public reads
    along a clear digest execution. -/
def Extends (before after : State) : Prop :=
  ∀ q y, before.cache q = some y → after.cache q = some y

theorem Extends.refl (s : State) : Extends s s :=
  fun _ _ h => h

theorem Extends.trans {a b c : State} (ab : Extends a b) (bc : Extends b c) : Extends a c :=
  fun q y h => bc q y (ab q y h)

theorem install_extends (s : State) (m : Message) (r : Row) (clear : ¬ advance s m r) :
    Extends s (install s m r) := by
  intro q y old
  by_cases same : q = digestQuery m r
  · subst q
    exact (clear (by simp [advance, old])).elim
  · exact (QueryCache.cacheQuery_of_ne _ _ same).trans old

theorem signFrom_extends (s : State) (m : Message) (t : List Row)
    (out : Row × State × List Row) (run : out ∈ support (signFrom s m t))
    (clear : ¬ (s.signed m = none ∧ advance s m out.1)) : Extends s out.2.1 := by
  cases signed : s.signed m with
  | some r =>
    simp only [signFrom, signed, mem_support_pure_iff] at run
    subst out
    exact Extends.refl s
  | none =>
    cases t with
    | nil =>
      simp only [signFrom, signed, support_map] at run
      obtain ⟨r, _, rfl⟩ := run
      exact install_extends s m r (fun h => clear ⟨signed, h⟩)
    | cons r rs =>
      simp only [signFrom, signed, mem_support_pure_iff] at run
      subst out
      exact install_extends s m r (fun h => clear ⟨signed, h⟩)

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

/-- The extra draw of a digest can be ignored when the original oracle has
    already cached the query. This gives the actual first-signing row law. -/
theorem shared_draw (s : State) (m : Message) :
    𝒮[sharedRow s m <$> draw] =
      𝒮[($ᵗ BitVec 256) >>= fun r =>
        (fun z => (r, z.1)) <$> (HashSpec.randomOracle (reqHMsg (loNode r) m)).run s.cache] := by
  simp only [draw, map_bind, map_pure, evalSPMF_bind]
  apply congrArg
  funext r
  rw [randomOracle.run_eq]
  cases hc : s.cache (reqHMsg (loNode r) m) with
  | none =>
    simp only [sharedRow, digestQuery, hc, Option.getD_none, map_bind, map_pure, evalSPMF_bind]
  | some d =>
    simp only [sharedRow, digestQuery, hc, Option.getD_some, map_pure]
    rw [← evalSPMF_bind]
    apply evalSPMF_ext
    intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

theorem draw_randomizer : 𝒮[Prod.fst <$> draw] = 𝒮[$ᵗ BitVec 256] := by
  simp only [draw, map_bind, map_pure]
  apply evalSPMF_ext
  intro x
  rw [probOutput_bind_eq_tsum]
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  simp only [← probOutput_bind_eq_tsum, bind_pure]

theorem draw_digest : 𝒮[Prod.snd <$> draw] = 𝒮[$ᵗ BitVec 256] := by
  simp only [draw, map_bind, map_pure, bind_pure]
  apply evalSPMF_ext
  intro x
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]


def Addresses (m : Message) (q : Query) : Prop := ∃ r : Node, reqHMsg r m = q

noncomputable def pending (m : Message) (qs : List Query) : List Query := by
  classical
  exact qs.filter fun q => decide (Addresses m q)

noncomputable def settle (m : Message) (qs : List Query) : List Query := by
  classical
  exact qs.filter fun q => !decide (Addresses m q)

def Covers (s : State) (qs : List Query) : Prop :=
  ∀ m, s.signed m = none → ∀ r, advance s m r → digestQuery m r ∈ qs

theorem covers_initial : Covers initial [] := by simp [Covers, advance, initial]

theorem pending_covers {s : State} {qs : List Query} (h : Covers s qs)
    (m : Message) (fresh : s.signed m = none) (r : Row) (hit : advance s m r) :
    digestQuery m r ∈ pending m qs := by
  simp only [pending, List.mem_filter, decide_eq_true_eq]
  exact ⟨h m fresh r hit, ⟨loNode r.1, rfl⟩⟩

/-- A raw call is debited at most once, when a first signing request settles
    the message encoded in that call. -/
theorem ledger_partition {α : Type} [AddCommMonoid α] (cost : Query → α)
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

theorem install_covers {s : State} {qs : List Query} (h : Covers s qs) (m : Message) (r : Row) :
    Covers (install s m r) (settle m qs) := by
  intro n fresh t hit
  have hn : n ≠ m := by
    rintro rfl
    simp only [install, Function.update_self, reduceCtorEq] at fresh
  have hnew : s.signed n = none := by
    simpa only [install, Function.update_of_ne hn] using fresh
  change (s.cache.cacheQuery (digestQuery m r) r.2 (digestQuery n t)).isSome = true at hit
  rw [QueryCache.cacheQuery_of_ne _ _ (digestQuery_ne hn t r)] at hit
  simp only [settle, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨h n hnew t hit, ?_⟩
  rintro ⟨a, ha⟩
  change reqHMsg a m = reqHMsg (loNode t.1) n at ha
  have hp := @Extraction.hMsg_input_injective (a, m) (loNode t.1, n) ha
  exact hn (congrArg Prod.snd hp).symm

theorem raw_covers {s : State} {qs : List Query} (h : Covers s qs) (q : Query)
    (out : BitVec 256 × State) (run : out ∈ support (raw q s)) : Covers out.2 (q :: qs) := by
  rw [raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact fun m hm r hr => List.mem_cons_of_mem q (h m hm r hr)
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl, rfl⟩ := hc
    intro m hm r hr
    by_cases he : digestQuery m r = q
    · exact List.mem_cons.mpr (Or.inl he)
    · apply List.mem_cons_of_mem q (h m hm r ?_)
      change (s.cache.cacheQuery q y (digestQuery m r)).isSome = true at hr
      rwa [QueryCache.cacheQuery_of_ne _ _ he] at hr


abbrev TapeSpec := World + (Message →ₒ Row)

def ordinary : QueryImpl World (StateT State ProbComp)
  | .inl n => fun s => (fun x => (x, s)) <$> query (spec := unifSpec) n
  | .inr q => fun s => raw q s

/-- The signer can request a row; the public side only sees ordinary replies. -/
def programmed : QueryImpl TapeSpec (StateT State ProbComp)
  | .inl q => ordinary q
  | .inr m => fun s => (fun z => (z.1, z.2.1)) <$> signFrom s m []

def run {α : Type} (p : OracleComp TapeSpec α) : State → List Row → ProbComp (α × State) :=
  OracleComp.construct (fun a s _ => pure (a, s)) (fun q _ rec s t =>
    match q with
    | .inl q => (ordinary q).run s >>= fun z => rec z.1 z.2 t
    | .inr m => signFrom s m t >>= fun z => rec z.1 z.2.1 z.2.2) p

/-- Presampling a tape and discarding its unused suffix has the same law as
    drawing on each first signing request, including after tape exhaustion. -/
theorem presample {α : Type} (p : OracleComp TapeSpec α) (s : State) (n : Nat) :
    𝒮[sample n >>= fun t => run p s t] = 𝒮[(simulateQ programmed p).run s] := by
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
      change 𝒮[sample n >>= fun t => (ordinary q).run s >>= fun z => run (k z.1) z.2 t] =
        𝒮[(ordinary q).run s >>= fun z => (simulateQ programmed (k z.1)).run z.2]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun z => ih z.1 z.2 n
    | inr m =>
      change 𝒮[sample n >>= fun t => signFrom s m t >>= fun z => run (k z.1) z.2.1 z.2.2] =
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
def trackedHandler {σ : Type}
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

end ShrincsGolfCandidate.V1.SecAdvance
