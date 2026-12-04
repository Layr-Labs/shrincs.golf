import ShrincsGolfCandidate.V1.BlindCore
import ShrincsGolfCandidate.V1.Extraction
import ShrincsGolfCandidate.V1.SecTransfer

namespace ShrincsGolfCandidate.V1.SecBlindGame

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BlindCore (Blind Table Record)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- The output site and inputs decoded from an addressed public hash query. -/
structure Frame (D : Type) where
  site : D
  inputs : List (D × BitVec 128)

inductive Inspection (D : Type) where
  | known
  | different
  | guess (site : D) (value : BitVec 128)

def inspect {D : Type} (seen : Record D) : List (D × BitVec 128) → Inspection D
  | [] => .known
  | (d, x) :: rest =>
    match seen d with
    | none => .guess d x
    | some y => if y = x then inspect seen rest else .different

variable {D : Type}

/-- Labels known to the blind interpreter are always their planted values. -/
def Sound (g : Table D) (seen : Record D) : Prop :=
  ∀ d x, seen d = some x → x = g d

def Frame.Matches (f : Frame D) (g : Table D) : Prop :=
  ∀ p ∈ f.inputs, g p.1 = p.2

private theorem inspect_known {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × BitVec 128)} (h : inspect seen xs = .known) :
    ∀ p ∈ xs, seen p.1 = some p.2 ∧ g p.1 = p.2 := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : y = x
      · subst y
        simp only [inspect, hs] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | ht
        · exact ⟨hs, (sound d x hs).symm⟩
        · exact ih h p ht
      · simp [inspect, hs, he] at h

private theorem inspect_different {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × BitVec 128)} (h : inspect seen xs = .different) :
    ¬ ∀ p ∈ xs, g p.1 = p.2 := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : y = x
      · simp only [inspect, hs, if_pos he] at h
        exact fun hall => ih h fun p hp => hall p (List.mem_cons_of_mem _ hp)
      · exact fun hall => he ((sound d y hs).trans (hall _ (List.mem_cons_self ..)))

private theorem inspect_guess {seen : Record D} {xs : List (D × BitVec 128)}
    {d : D} {x : BitVec 128} (h : inspect seen xs = .guess d x) :
    seen d = none ∧ (d, x) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨e, y⟩ := p
    cases hs : seen e with
    | none =>
      simp only [inspect, hs, Inspection.guess.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, List.mem_cons_self ..⟩
    | some z =>
      by_cases he : z = y
      · simp only [inspect, hs, if_pos he] at h
        exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
      · simp [inspect, hs, he] at h

/-- Only residual answers are cached here. A planted answer is assembled from
its disclosed low label and its independent high half. -/
structure State (D : Type) where
  seen : Record D
  cache : QueryCache HashSpec

def initial : State D := ⟨fun _ => none, ∅⟩

noncomputable def reference (decode : Query → Option (Frame D)) (g hi : Table D)
    (residual : Hash) (q : Query) : BitVec 256 := by
  classical
  exact match decode q with
    | none => residual q
    | some f => if f.Matches g then hi f.site ++ g f.site else residual q

structure Coherent (decode : Query → Option (Frame D)) (g : Table D)
    (residual : Hash) (s : State D) : Prop where
  seen : Sound g s.seen
  cache : ∀ q y, s.cache q = some y → y = residual q
  separated : ∀ q y f, s.cache q = some y → decode q = some f →
    ¬ f.Matches g ∧ y.extractLsb' 0 128 ≠ g f.site

theorem initial_coherent (decode : Query → Option (Frame D)) (g : Table D) (residual : Hash) :
    Coherent decode g residual initial := by
  constructor <;> simp [initial, Sound]

variable [DecidableEq D]

def disclose (d : D) : OracleComp (Blind D) (BitVec 128) :=
  (Blind D).query (.inl (.inr (.inl d)))

def raw (q : Query) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inl (.inl (.inr q)))

def readResidual (q : Query) (target : Option D) (s : State D) :
    OracleComp (Blind D) (BitVec 256 × State D) := do
  let y ← match target with
    | none => raw q
    | some d => BlindCore.test q (.inl d)
  return (y, {s with cache := s.cache.cacheQuery q y})

/-- Charge one silent test for an unseen input and one for the residual answer.
The program never receives the result of either test. -/
def request (decode : Query → Option (Frame D)) (hi : Table D) (q : Query) (s : State D) :
    OracleComp (Blind D) (BitVec 256 × State D) :=
  match s.cache q with
  | some y => pure (y, s)
  | none =>
    match decode q with
    | none => readResidual q none s
    | some f =>
      match inspect s.seen f.inputs with
      | .known => do
        let y ← disclose f.site
        return (hi f.site ++ y, {s with seen := Function.update s.seen f.site (some y)})
      | .different => readResidual q (some f.site) s
      | .guess d x => do
        BlindCore.guess d x
        readResidual q (some f.site) s

private theorem coherent_reveal {decode : Query → Option (Frame D)} {g : Table D}
    {residual : Hash} {s : State D} (h : Coherent decode g residual s) (d : D) :
    Coherent decode g residual {s with seen := Function.update s.seen d (some (g d))} := by
  refine ⟨?_, h.cache, h.separated⟩
  intro e x hx
  by_cases he : e = d
  · subst e
    simpa using hx.symm
  · exact h.seen e x (by simpa only [Function.update_of_ne he] using hx)

omit [DecidableEq D] in
private theorem coherent_store {decode : Query → Option (Frame D)} {g : Table D}
    {residual : Hash} {s : State D} (h : Coherent decode g residual s) (q : Query)
    (clear : ∀ f, decode q = some f → ¬ f.Matches g ∧ (residual q).extractLsb' 0 128 ≠ g f.site) :
    Coherent decode g residual {s with cache := s.cache.cacheQuery q (residual q)} := by
  refine ⟨h.seen, ?_, ?_⟩
  · intro r y hr
    change s.cache.cacheQuery q (residual q) r = some y at hr
    by_cases e : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at hr
      exact hr.symm
    · exact h.cache r y (by simpa only [QueryCache.cacheQuery_of_ne _ _ e] using hr)
  · intro r y f hr hf
    change s.cache.cacheQuery q (residual q) r = some y at hr
    by_cases e : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at hr
      subst y
      exact clear f hf
    · exact h.separated r y f (by simpa only [QueryCache.cacheQuery_of_ne _ _ e] using hr) hf

private theorem readResidual_fixed (g : Table D) (residual : Hash) (q : Query)
    (target : Option D) (s : State D) (bad : Bool) :
    ((simulateQ (BlindCore.fixedMonitor g residual) (readResidual q target s)).run (s.seen, bad)) =
      pure ((residual q, {s with cache := s.cache.cacheQuery q (residual q)}), s.seen,
        bad || (target.map (fun d => decide ((residual q).extractLsb' 0 128 = g d))).getD false) := by
  cases target <;>
    simp only [readResidual, raw, BlindCore.test, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, BlindCore.fixedMonitor, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Bool.or_false] <;> rfl

/-- With clear flags, a raw step returns the same full answer as the planted oracle.
A matching output label at an addressed site requires every input to have been seen. -/
theorem request_agrees (decode : Query → Option (Frame D)) (g hi : Table D)
    (residual : Hash) (q : Query) (s : State D) (bad : Bool)
    (valid : Coherent decode g residual s)
    (out : (BitVec 256 × State D) × (Record D × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    bad = false ∧ out.1.1 = reference decode g hi residual q ∧
      out.2.1 = out.1.2.seen ∧ Coherent decode g residual out.1.2 ∧
      ∀ f, decode q = some f → out.1.1.extractLsb' 0 128 = g f.site →
        inspect s.seen f.inputs = .known := by
  classical
  have residualStep (target : Option D)
      (htarget : target = (decode q).map Frame.site)
      (noMatch : ∀ f, decode q = some f → ¬ f.Matches g)
      (b : Bool) (hb : b = false → bad = false)
      (hr : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
        (readResidual q target s)).run (s.seen, b))) :
      bad = false ∧ out.1.1 = reference decode g hi residual q ∧
        out.2.1 = out.1.2.seen ∧ Coherent decode g residual out.1.2 ∧
        ∀ f, decode q = some f → out.1.1.extractLsb' 0 128 = g f.site →
          inspect s.seen f.inputs = .known := by
    rw [readResidual_fixed, mem_support_pure_iff] at hr
    subst out
    have hb' := Bool.or_eq_false_iff.mp clear
    have separated (f : Frame D) (hf : decode q = some f) :
        ¬ f.Matches g ∧ (residual q).extractLsb' 0 128 ≠ g f.site := by
      refine ⟨noMatch f hf, ?_⟩
      simpa only [htarget, hf, Option.map_some, Option.getD_some, decide_eq_false_iff_not] using hb'.2
    refine ⟨hb hb'.1, ?_, rfl, coherent_store valid q separated, ?_⟩
    · unfold reference
      cases hf : decode q with
      | none => rfl
      | some f => simp only [if_neg (noMatch f hf)]
    · intro f hf hit
      exact ((separated f hf).2 hit).elim
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst out
    refine ⟨clear, ?_, rfl, valid, ?_⟩
    · unfold reference
      cases hf : decode q with
      | none => exact valid.cache q y hc
      | some f =>
        simp only [if_neg (valid.separated q y f hc hf).1]
        exact valid.cache q y hc
    · intro f hf hit
      exact ((valid.separated q y f hc hf).2 hit).elim
  | none =>
    cases hf : decode q with
    | none =>
      simp only [request, hc, hf] at run
      simpa only [hf] using residualStep none (by rw [hf]; rfl) (by simp [hf]) bad id run
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        have hm : f.Matches g := fun p hp => (inspect_known valid.seen hs p hp).2
        simp only [request, hc, hf, hs, disclose, simulateQ_bind, simulateQ_spec_query,
          simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, StateT.run] at run
        subst out
        exact ⟨clear, by simp only [reference, hf, if_pos hm], rfl,
          coherent_reveal valid _, by intro f' he _; cases he; exact hs⟩
      | different =>
        simp only [request, hc, hf, hs] at run
        simpa only [hf] using residualStep (some f.site) (by rw [hf]; rfl)
          (by intro f' he; cases hf.symm.trans he; exact inspect_different valid.seen hs) bad id run
      | guess d x =>
        obtain ⟨hd, hin⟩ := inspect_guess hs
        simp only [request, hc, hf, hs, BlindCore.guess, simulateQ_bind,
          simulateQ_spec_query, StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records] at run
        simp only [StateT.run, pure_bind, hd, Option.isNone_none, Bool.true_and] at run
        change out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
          (readResidual q (some f.site) s)).run (s.seen, bad || decide (g d = x))) at run
        have hg := readResidual_fixed g residual q (some f.site) s (bad || decide (g d = x))
        have hbad := run
        rw [hg, mem_support_pure_iff] at hbad
        have hc' : (bad || decide (g d = x)) = false := by
          rw [hbad] at clear
          exact (Bool.or_eq_false_iff.mp clear).1
        simpa only [hf] using residualStep (some f.site) (by rw [hf]; rfl)
          (by
            intro f' he hm
            cases hf.symm.trans he
            exact (of_decide_eq_false (Bool.or_eq_false_iff.mp hc').2) (hm _ hin))
          _ (fun h => (Bool.or_eq_false_iff.mp h).1) run

omit [DecidableEq D] in
private theorem billed_residual (g : Table D) (q : Query) (target : Option D) (s : State D) :
    BlindCore.billed g (readResidual q target s) =
      (fun y => ((y, {s with cache := s.cache.cacheQuery q y}), if target.isSome then 1 else 0)) <$>
        ($ᵗ BitVec 256) := by
  cases target <;>
    simp only [readResidual, raw, BlindCore.test, BlindCore.billed, construct_query_bind, construct_pure,
      BlindCore.observe, map_eq_pure_bind, pure_bind, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, if_false, if_true, Nat.zero_add]
  rfl

/-- Each addressed raw call pays for at most two binding probes. Unframed
    calls and residual cache hits make no binding probe. -/
theorem request_bill (decode : Query → Option (Frame D)) (g hi : Table D)
    (q : Query) (s : State D) (out : (BitVec 256 × State D) × Nat)
    (run : out ∈ support (BlindCore.billed g (request decode hi q s))) :
    out.2 ≤ if (decode q).isSome then 2 else 0 := by
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, BlindCore.billed, construct_pure, mem_support_pure_iff] at run
    subst out
    exact Nat.zero_le _
  | none =>
    cases hf : decode q with
    | none =>
      simp only [request, hc, hf, billed_residual, Option.isSome_none, Bool.false_eq_true, if_false,
        support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact Nat.zero_le _
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        simp only [request, hc, hf, hs, disclose, BlindCore.billed, construct_query_bind, construct_pure,
          mem_support_pure_iff] at run
        subst out
        exact Nat.zero_le _
      | different =>
        simp only [request, hc, hf, hs, billed_residual, Option.isSome_some, if_true, support_map] at run
        obtain ⟨_, _, rfl⟩ := run
        change 1 ≤ 2
        decide
      | guess d x =>
        have hg (p : OracleComp (Blind D) (BitVec 256 × State D)) :
            BlindCore.billed g (BlindCore.guess d x >>= fun _ => p) =
              (fun z => (z.1, z.2 + 1)) <$> BlindCore.billed g p := rfl
        simp only [request, hc, hf, hs, hg, billed_residual, Option.isSome_some, if_true,
          Functor.map_map, support_map] at run
        obtain ⟨_, _, rfl⟩ := run
        exact le_rfl

/-- Abstract disclosure invariant. Only an explicit reveal or a query with
    all its input labels already known can extend the visible record. -/
def Within (allowed : D → Prop) (s : State D) : Prop :=
  ∀ d, s.seen d ≠ none → allowed d

omit [DecidableEq D] in
theorem inspect_seen {seen : Record D} {xs : List (D × BitVec 128)}
    (h : inspect seen xs = .known) : ∀ p ∈ xs, seen p.1 = some p.2 :=
  fun p hp => (inspect_known (g := fun d => (seen d).getD 0)
    (fun d x hx => by simp [hx]) h p hp).1

omit [DecidableEq D] in
private theorem residual_within (allowed : D → Prop) (q : Query) (target : Option D)
    (s : State D) (h : Within allowed s) (out : BitVec 256 × State D)
    (run : out ∈ support (readResidual q target s)) : Within allowed out.2 := by
  cases target <;>
    simp only [readResidual, mem_support_bind_iff, mem_support_pure_iff] at run <;>
    obtain ⟨_, _, rfl⟩ := run <;> exact h

theorem request_within_from_seen (decode : Query → Option (Frame D)) (hi : Table D) (q : Query)
    (s : State D) (allowed : D → Prop) (h : Within allowed s)
    (closed : ∀ f, decode q = some f → (∀ p ∈ f.inputs, s.seen p.1 = some p.2) → allowed f.site)
    (out : BitVec 256 × State D) (run : out ∈ support (request decode hi q s)) : Within allowed out.2 := by
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, mem_support_pure_iff] at run
    subst out
    exact h
  | none =>
    cases hf : decode q with
    | none => exact residual_within allowed q none s h out (by simpa only [request, hc, hf] using run)
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        have label := closed f hf (inspect_seen hs)
        simp only [request, hc, hf, hs, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨y, _, rfl⟩ := run
        intro d hd
        by_cases he : d = f.site
        · exact he ▸ label
        · exact h d (by simpa only [Function.update_of_ne he] using hd)
      | different =>
        exact residual_within allowed q (some f.site) s h out (by simpa only [request, hc, hf, hs] using run)
      | guess d x =>
        simp only [request, hc, hf, hs, mem_support_bind_iff] at run
        obtain ⟨_, _, run⟩ := run
        exact residual_within allowed q (some f.site) s h out run

theorem request_within (decode : Query → Option (Frame D)) (hi : Table D) (q : Query)
    (s : State D) (allowed : D → Prop) (h : Within allowed s)
    (closed : ∀ f, decode q = some f → (∀ p ∈ f.inputs, allowed p.1) → allowed f.site)
    (out : BitVec 256 × State D) (run : out ∈ support (request decode hi q s)) : Within allowed out.2 :=
  request_within_from_seen decode hi q s allowed h
    (fun f hf inputs => closed f hf fun p hp => h p.1 (by rw [inputs p hp]; simp)) out run

/-- A residual response cannot be a second preimage of a planted response at
    the decoded site on a run whose binding flag is clear. -/
theorem request_no_collision (decode : Query → Option (Frame D)) (g hi : Table D)
    (residual : Hash) (q canonical : Query) (s : State D) (bad : Bool)
    (valid : Coherent decode g residual s) (f f' : Frame D)
    (frame : decode q = some f) (honestFrame : decode canonical = some f')
    (site : f.site = f'.site) (honest : f'.Matches g) (unique : f.Matches g → q = canonical)
    (out : (BitVec 256 × State D) × (Record D × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false)
    (hit : (reference decode g hi residual q).extractLsb' 0 128 =
      (reference decode g hi residual canonical).extractLsb' 0 128) :
    q = canonical ∧ ∀ p ∈ f.inputs, s.seen p.1 = some p.2 := by
  obtain ⟨_, value, _, _, exposed⟩ := request_agrees decode g hi residual q s bad valid out run clear
  rw [← value] at hit
  have hl : (reference decode g hi residual canonical).extractLsb' 0 128 = g f.site := by
    simp only [reference, honestFrame, if_pos honest, site]
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    exact BitVec.extractLsb'_eq_self
  have seen := inspect_known valid.seen (exposed f frame (hit.trans hl))
  exact ⟨unique (fun p hp => (seen p hp).2), fun p hp => (seen p hp).1⟩

/-- Compile a public computation by disclosing planted labels selectively and
    memoizing residual answers. The program itself sees only ordinary replies. -/
def compile {α : Type} (decode : Query → Option (Frame D)) (hi : Table D)
    (p : OracleComp World α) : State D → OracleComp (Blind D) (α × State D) :=
  OracleComp.construct (fun x s => pure (x, s)) (fun q _ rec s =>
    match q with
    | .inl n => do
      let y ← (Blind D).query (.inl (.inl (.inl n)))
      rec y s
    | .inr q => do
      let (y, s') ← request decode hi q s
      rec y s') p


private theorem request_fixed (decode : Query → Option (Frame D)) (g hi : Table D)
    (residual : Hash) (q : Query) (s : State D) (bad : Bool) :
    ∃ out, ((simulateQ (BlindCore.fixedMonitor g residual) (request decode hi q s)).run
      (s.seen, bad)) = pure out := by
  cases hc : s.cache q with
  | some y => exact ⟨((y, s), s.seen, bad), by simp only [request, hc, simulateQ_pure, StateT.run_pure]⟩
  | none =>
    cases hf : decode q with
    | none => exact ⟨_, by rw [request, hc, hf, readResidual_fixed]⟩
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known => exact ⟨_, by
          simp only [request, hc, hf, hs, disclose, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records]; rfl⟩
      | different => exact ⟨_, by simp only [request, hc, hf, hs, readResidual_fixed]; rfl⟩
      | guess d x =>
        obtain ⟨hd, _⟩ := inspect_guess hs
        refine ⟨((residual q, {s with cache := s.cache.cacheQuery q (residual q)}), s.seen,
          (bad || decide (g d = x)) || decide ((residual q).extractLsb' 0 128 = g f.site)), ?_⟩
        simp only [request, hc, hf, hs, BlindCore.guess, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records]
        dsimp only [StateT.run]
        simp only [pure_bind, hd, Option.isNone_none, Bool.true_and]
        exact readResidual_fixed g residual q (some f.site) s (bad || decide (g d = x))

private theorem sticky {α : Type} (g : Table D) (residual : Hash)
    (p : OracleComp (Blind D) α) (s : Record D) (z : α × (Record D × Bool))
    (run : z ∈ support ((simulateQ (BlindCore.fixedMonitor g residual) p).run (s, true))) :
    z.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure y =>
    have he : z = (y, s, true) := by simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using run
    rw [he]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨y, s', b'⟩, step, rest⟩ := run
    have hb : b' = true := by
      cases q with
      | inr request =>
        rcases request with ⟨r, t⟩
        simpa [BlindCore.fixedMonitor, StateT.run] using congrArg (fun z => z.2.2)
          ((mem_support_pure_iff _ _).mp step)
      | inl action =>
        cases action with
        | inr access =>
          cases access <;> simpa [BlindCore.fixedMonitor, BlindCore.records, StateT.run] using
            congrArg (fun z => z.2.2) ((mem_support_pure_iff _ _).mp step)
        | inl w =>
          cases w with
          | inr r => exact congrArg (fun z => z.2.2) ((mem_support_pure_iff _ _).mp step)
          | inl n =>
            change (y, s', b') ∈ support ((fun v => (v, s, true)) <$> query (spec := unifSpec) n) at step
            rw [support_map] at step
            obtain ⟨v, _, he⟩ := step
            exact (congrArg (fun z => z.2.2) he).symm
    subst b'
    exact ih y s' rest

/-- On fixed planted and residual tables, a public computation either agrees
    with its blind interpretation or trips a silent binding flag. -/
theorem public_transfer {α : Type} (decode : Query → Option (Frame D)) (g hi : Table D)
    (residual : Hash) (p : OracleComp World α) (event : α → Prop)
    (s : State D) (valid : Coherent decode g residual s) :
    Pr[event | simulateQ (SecTransfer.fixed (reference decode g hi residual)) p] ≤
      Pr[fun z => event z.1.1 ∨ z.2.2 = true |
        (simulateQ (BlindCore.fixedMonitor g residual) (compile decode hi p s)).run (s.seen, false)] := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp [compile]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    cases q with
    | inl n =>
      simp only [compile, construct_query_bind, SecTransfer.fixed, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records, BlindCore.observe]
      change Pr[event | query (spec := unifSpec) n >>= fun x =>
        simulateQ (SecTransfer.fixed (reference decode g hi residual)) (k x)] ≤
        Pr[fun z => event z.1.1 ∨ z.2.2 = true |
          ((fun x => (x, s.seen, false)) <$> query (spec := unifSpec) n) >>= fun z =>
            (simulateQ (BlindCore.fixedMonitor g residual) (compile decode hi (k z.1) s)).run z.2]
      rw [bind_map_left, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ (fun x => ih x s valid)
    | inr q =>
      obtain ⟨out, step⟩ := request_fixed decode g hi residual q s false
      simp only [compile, construct_query_bind, SecTransfer.fixed, pure_bind, simulateQ_bind, StateT.run_bind]
      rw [step, pure_bind]
      cases hb : out.2.2 with
      | false =>
        have hit : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
            (request decode hi q s)).run (s.seen, false)) := by rw [step]; simp
        obtain ⟨_, hy, hh, hv, _⟩ := request_agrees decode g hi residual q s false valid out hit hb
        have hs : out.2 = (out.1.2.seen, false) := Prod.ext hh hb
        rw [← hy, hs]
        exact ih out.1.1 out.1.2 hv
      | true =>
        apply probEvent_le_one.trans
        have hs : out.2 = (out.2.1, true) := Prod.ext rfl hb
        rw [hs]
        have he : Pr[fun _ => True | (simulateQ (BlindCore.fixedMonitor g residual)
            (compile decode hi (k out.1.1) out.1.2)).run (out.2.1, true)] = 1 := by simp
        rw [← he]
        exact probEvent_mono (fun z hz _ => Or.inr (sticky g residual _ _ z hz))

section Planting

abbrev Cache := QueryCache HashSpec

/-- Each address's canonical wire is computed from the values already planted
    at its dependencies. -/
abbrev Plan := List (Cache → Query)

def Fresh : Plan → Cache → Prop
  | [], _ => True
  | next :: rest, c =>
    let q := next c
    c q = none ∧ ∀ y, Fresh rest (c.cacheQuery q y)

def readPlan : Plan → Cache → OracleComp World Cache
  | [], c => pure c
  | next :: rest, c => do
    let q := next c
    let y ← World.query (.inr q)
    readPlan rest (c.cacheQuery q y)

def drawPlan : Plan → Cache → ProbComp Cache
  | [], c => pure c
  | next :: rest, c => do
    let q := next c
    let y ← $ᵗ BitVec 256
    drawPlan rest (c.cacheQuery q y)

/-- An ordered plan with disjoint sites can be evaluated by independent draws
    and leaves the same initialized cache for every subsequent public program. -/
theorem readPlan_couples {α : Type} (plan : Plan) (c : Cache) (fresh : Fresh plan c)
    (rest : Cache → OracleComp World α) :
    (simulateQ SecTransfer.shared (readPlan plan c >>= rest)).run' c =
      (drawPlan plan c >>= fun cache => (simulateQ SecTransfer.shared (rest cache)).run' cache) := by
  induction plan generalizing c with
  | nil => simp only [readPlan, drawPlan, pure_bind]
  | cons next plan ih =>
    obtain ⟨unused, follow⟩ := fresh
    simp only [readPlan, drawPlan, bind_assoc]
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change ((HashSpec.randomOracle (next c)).run c >>= fun z =>
      (simulateQ SecTransfer.shared (readPlan plan (c.cacheQuery (next c) z.1) >>= rest)).run' z.2) = _
    rw [randomOracle.run_eq, unused]
    simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro y
    exact ih _ (follow y)

end Planting

section V1Frames

open Requests Digits

/-- The frame header and tree word determine the address of a public label.
    For a PRF pair, bit 63 selects the half and is outside its 56-bit header. -/
abbrev Address := BitVec 128

def address (hdr tree : BitVec 64) : Address := tree ++ hdr

def secretAddress (kind layer pair : Nat) (tree : BitVec 64) (high : Bool) : Address :=
  address ((w0PrfSecret kind layer pair) ||| (if high then (1#64 <<< 63) else 0#64)) tree

def wotsAt (l lf c step : Nat) (tree : BitVec 64) : Address :=
  address (w0Hdr 0 1 l lf c step) tree

def xmssLeafAt (l lf : Nat) (tree : BitVec 64) : Address :=
  address (w0Hdr 0 2 l lf 0 0) tree

def xmssAt (l h i : Nat) (tree : BitVec 64) : Address :=
  address (w0Hdr 0 4 l h i 0) tree

def forsLeafAt (k idx : Nat) (tree : BitVec 64) : Address :=
  address (w0ForsLeaf k idx) tree

def forsAt (k h i : Nat) (tree : BitVec 64) : Address :=
  address (w0ForsNode k h i) tree

def forsCompressAt (tree : BitVec 64) : Address :=
  address 28#64 tree

private def word (q : Query) (i : Nat) : BitVec 64 := q.2.extractLsb' (64 * i) 64
private def node (q : Query) (i : Nat) : Node := (word q i, word q (i + 1))
private def slot (q : Query) (start width : Nat) : Nat :=
  ((word0Of q).extractLsb' start width).toNat

private def framed (q wire : Query) (inputs : List (Address × BitVec 128)) : Option (Frame Address) :=
  if q = wire then some ⟨address (word0Of q) (word q 1), inputs⟩ else none

/-- Decode the ordinary public circuit frames. Reserializing the payload checks
    the request length, reserved header bits and padding. Grinding has its own
    handler because its programmed answers end at the first successful counter. -/
def decodeFrame (q : Query) : Option (Frame Address) :=
  if tagOf q ≠ 0 then none else
    let tree := word q 1
    let a := slot q 8 8
    let b := slot q 16 8
    let c := slot q 24 8
    let d := slot q 32 16
    match kindOf q with
    | 1 =>
      let x := node q 2
      let parent := if d = 0 then secretAddress 0 a (16 * b + c / 2) tree (c % 2 == 1)
        else wotsAt a b c (d - 1) tree
      framed q (reqWotsChain a b c d tree x) [(parent, Spec.packNode x)]
    | 2 =>
      let ends : Fin 22 → Node := fun i => node q (2 + 2 * i.val)
      framed q (reqWotsCompress a b tree ends) ((List.finRange 22).map fun i =>
        (wotsAt a b i.val (digitMax i - 1) tree, Spec.packNode (ends i)))
    | 4 =>
      let left := node q 2
      let right := node q 4
      let parent (i : Nat) := if b = 1 then xmssLeafAt a i tree else xmssAt a (b - 1) i tree
      if b = 0 then none else
        framed q (reqXmssNode a b c tree left right)
          [(parent (2 * c), Spec.packNode left), (parent (2 * c + 1), Spec.packNode right)]
    | 5 =>
      let i := slot q 16 16
      let x := node q 2
      framed q (reqForsLeaf a i tree x)
        [(secretAddress 1 a (i / 2) tree (i % 2 == 1), Spec.packNode x)]
    | 6 =>
      let i := slot q 24 16
      let left := node q 2
      let right := node q 4
      let parent (j : Nat) := if b = 1 then forsLeafAt a j tree else forsAt a (b - 1) j tree
      if b = 0 then none else
        framed q (reqForsNode a b i tree left right)
          [(parent (2 * i), Spec.packNode left), (parent (2 * i + 1), Spec.packNode right)]
    | 7 =>
      let roots : Fin 8 → Node := fun i => node q (2 + 2 * i.val)
      framed q (reqForsCompress tree roots) ((List.finRange 8).map fun i =>
        (forsAt i.val 16 0 tree, Spec.packNode (roots i)))
    | _ => none

private theorem word_block1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (i : Fin 8) :
    word (qBlock1 w0 w1 w2 w3 w4 w5 w6 w7) i.val =
      (![w0,w1,w2,w3,w4,w5,w6,w7] : Fin 8 → BitVec 64) i := by
  exact unpackWord_packWords _ i

private theorem fields_hdr (q : Query) (kind a b c d : Nat)
    (header : word0Of q = w0Hdr 0 kind a b c d)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 65536) :
    slot q 8 8 = a ∧ slot q 16 8 = b ∧ slot q 24 8 = c ∧ slot q 32 16 = d := by
  simp only [slot, header, w0Hdr, Nat.zero_mod, Nat.zero_add, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]
  omega

theorem decode_wotsChain (l leaf c j : Nat) (hl : l < 256) (hf : leaf < 256)
    (hc : c < 256) (hj : j < 65536) (tree : BitVec 64) (x : Node) :
    decodeFrame (reqWotsChain l leaf c j tree x) = some
      ⟨wotsAt l leaf c j tree,
        [((if j = 0 then secretAddress 0 l (16 * leaf + c / 2) tree (c % 2 == 1)
          else wotsAt l leaf c (j - 1) tree), Spec.packNode x)]⟩ := by
  let q := reqWotsChain l leaf c j tree x
  have hw (i : Fin 8) : word q i.val =
      (![w0Hdr 0 1 l leaf c j, tree, x.1, x.2, 0#64, 0#64, 0#64, 0#64] : Fin 8 → BitVec 64) i :=
    word_block1 _ _ _ _ _ _ _ _ i
  have ht : word q 1 = tree := hw 1
  have hn : node q 2 = x := Prod.ext (hw 2) (hw 3)
  have hs : word0Of q = w0Hdr 0 1 l leaf c j := word0Of_qBlock1 ..
  obtain ⟨h0, h1, h2, h3⟩ := fields_hdr q 1 l leaf c j hs hl hf hc hj
  change decodeFrame q = _
  simp only [decodeFrame, show tagOf q = 0 from tagOf_reqWotsChain ..,
    show kindOf q = 1 from kindOf_reqWotsChain .., ne_eq, not_true_eq_false, if_false,
    ht, hn, h0, h1, h2, h3, framed, hs, wotsAt]
  exact if_pos (show q = reqWotsChain l leaf c j tree x from rfl)

theorem decode_xmssNode (l h i : Nat) (hl : l < 256) (hh : h < 256) (hp : 0 < h)
    (hi : i < 256) (tree : BitVec 64) (left right : Node) :
    let parent (k : Nat) := if h = 1 then xmssLeafAt l k tree else xmssAt l (h - 1) k tree
    decodeFrame (reqXmssNode l h i tree left right) = some
      ⟨xmssAt l h i tree, [(parent (2 * i), Spec.packNode left), (parent (2 * i + 1), Spec.packNode right)]⟩ := by
  let q := reqXmssNode l h i tree left right
  have hw (j : Fin 8) : word q j.val =
      (![w0Hdr 0 4 l h i 0, tree, left.1, left.2, right.1, right.2, 0#64, 0#64] : Fin 8 → BitVec 64) j :=
    word_block1 _ _ _ _ _ _ _ _ j
  have ht : word q 1 = tree := hw 1
  have hleft : node q 2 = left := Prod.ext (hw 2) (hw 3)
  have hright : node q 4 = right := Prod.ext (hw 4) (hw 5)
  have hs : word0Of q = w0Hdr 0 4 l h i 0 := word0Of_qBlock1 ..
  obtain ⟨h0, h1, h2, _⟩ := fields_hdr q 4 l h i 0 hs hl hh hi (by decide)
  change decodeFrame q = _
  simp only [decodeFrame, show tagOf q = 0 from tagOf_reqXmssNode ..,
    show kindOf q = 4 from kindOf_reqXmssNode .., ne_eq, not_true_eq_false, if_false,
    ht, hleft, hright, h0, h1, h2, if_neg (Nat.ne_of_gt hp), framed,
    hs, xmssAt]
  exact if_pos (show q = reqXmssNode l h i tree left right from rfl)

theorem decode_forsNode (k h i : Nat) (hk : k < 256) (hh : h < 256) (hp : 0 < h)
    (hi : i < 65536) (tree : BitVec 64) (left right : Node) :
    let parent (j : Nat) := if h = 1 then forsLeafAt k j tree else forsAt k (h - 1) j tree
    decodeFrame (reqForsNode k h i tree left right) = some
      ⟨forsAt k h i tree, [(parent (2 * i), Spec.packNode left), (parent (2 * i + 1), Spec.packNode right)]⟩ := by
  let q := reqForsNode k h i tree left right
  have hw (j : Fin 8) : word q j.val =
      (![w0ForsNode k h i, tree, left.1, left.2, right.1, right.2, 0#64, 0#64] : Fin 8 → BitVec 64) j :=
    word_block1 _ _ _ _ _ _ _ _ j
  have ht : word q 1 = tree := hw 1
  have hleft : node q 2 = left := Prod.ext (hw 2) (hw 3)
  have hright : node q 4 = right := Prod.ext (hw 4) (hw 5)
  have hs : word0Of q = w0ForsNode k h i := word0Of_qBlock1 ..
  have hslots : slot q 8 8 = k ∧ slot q 16 8 = h ∧ slot q 24 16 = i := by
    simp only [slot, hs, w0ForsNode, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hi]
    omega
  obtain ⟨h0, h1, h2⟩ := hslots
  change decodeFrame q = _
  simp only [decodeFrame, show tagOf q = 0 from tagOf_reqForsNode ..,
    show kindOf q = 6 from kindOf_reqForsNode .., ne_eq, not_true_eq_false, if_false,
    ht, hleft, hright, h0, h1, h2, if_neg (Nat.ne_of_gt hp), framed,
    hs, forsAt]
  exact if_pos (show q = reqForsNode k h i tree left right from rfl)

theorem decode_forsLeaf (k i : Nat) (hk : k < 256) (hi : i < 65536) (tree : BitVec 64) (x : Node) :
    decodeFrame (reqForsLeaf k i tree x) = some
      ⟨forsLeafAt k i tree, [(secretAddress 1 k (i / 2) tree (i % 2 == 1), Spec.packNode x)]⟩ := by
  have hw (j : Fin 8) : word (reqForsLeaf k i tree x) j.val =
      (![w0ForsLeaf k i, tree, x.1, x.2, 0#64, 0#64, 0#64, 0#64] : Fin 8 → BitVec 64) j :=
    word_block1 _ _ _ _ _ _ _ _ j
  have ht : word (reqForsLeaf k i tree x) 1 = tree := hw 1
  have hn : node (reqForsLeaf k i tree x) 2 = x := Prod.ext (hw 2) (hw 3)
  have hs : word0Of (reqForsLeaf k i tree x) = w0ForsLeaf k i := word0Of_qBlock1 ..
  have ha : slot (reqForsLeaf k i tree x) 8 8 = k := by
    simp only [slot, hs, w0ForsLeaf, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi]
    omega
  have hb : slot (reqForsLeaf k i tree x) 16 16 = i := by
    simp only [slot, hs, w0ForsLeaf, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi]
    omega
  simp only [decodeFrame, tagOf_reqForsLeaf, ne_eq, not_true_eq_false, if_false,
    kindOf_reqForsLeaf, ht, hn, ha, hb, framed, if_true, hs, forsLeafAt]

private def compressWords (m n : Nat) (positive : 0 < n) (header tree : BitVec 64) (xs : Fin n → Node)
    (i : Fin m) : BitVec 64 :=
  if i.val = 0 then header
  else if i.val = 1 then tree
  else if hi : i.val < 2 + 2 * n then
    let c : Fin n := ⟨(i.val - 2) / 2, by omega⟩
    if (i.val - 2) % 2 = 0 then (xs c).1 else (xs c).2
  else 0#64

private theorem compress_inputs {m n : Nat} {q : Query} (hm : 2 + 2 * n ≤ m) (positive : 0 < n)
    (header tree : BitVec 64) (xs : Fin n → Node)
    (words : ∀ i : Fin m, word q i.val = compressWords m n positive header tree xs i) :
    ∀ i : Fin n, node q (2 + 2 * i.val) = xs i := by
  intro i
  have h := i.isLt
  apply Prod.ext
  · refine (words ⟨2 + 2 * i.val, by omega⟩).trans ?_
    simp only [compressWords, dif_pos (show 2 + 2 * i.val < 2 + 2 * n by omega),
      if_neg (show 2 + 2 * i.val ≠ 0 by omega), if_neg (show 2 + 2 * i.val ≠ 1 by omega),
      if_pos (show (2 + 2 * i.val - 2) % 2 = 0 by omega)]
    exact congrArg (fun c : Fin n => (xs c).1) (Fin.ext (by
      change (2 + 2 * i.val - 2) / 2 = i.val
      omega))
  · refine (words ⟨2 + 2 * i.val + 1, by omega⟩).trans ?_
    simp only [compressWords, dif_pos (show 2 + 2 * i.val + 1 < 2 + 2 * n by omega),
      if_neg (show 2 + 2 * i.val + 1 ≠ 0 by omega), if_neg (show 2 + 2 * i.val + 1 ≠ 1 by omega),
      if_neg (show (2 + 2 * i.val + 1 - 2) % 2 ≠ 0 by omega)]
    exact congrArg (fun c : Fin n => (xs c).2) (Fin.ext (by
      change (2 + 2 * i.val + 1 - 2) / 2 = i.val
      omega))

theorem decode_wotsCompress (l leaf : Nat) (hl : l < 256) (hf : leaf < 256)
    (tree : BitVec 64) (ends : Fin 22 → Node) :
    decodeFrame (reqWotsCompress l leaf tree ends) = some
      ⟨xmssLeafAt l leaf tree, (List.finRange 22).map fun i =>
        (wotsAt l leaf i.val (digitMax i - 1) tree, Spec.packNode (ends i))⟩ := by
  let q := reqWotsCompress l leaf tree ends
  let h := w0Hdr 0 2 l leaf 0 0
  have words (i : Fin 48) : word q i.val = compressWords 48 22 (by decide) h tree ends i :=
    unpackWord_packWords _ i
  have tree_word : word q 1 = tree := words 1
  have endpoints := compress_inputs (m := 48) (by decide) (by decide) h tree ends words
  have header : word0Of q = h := word0Of_qBlock6 ..
  obtain ⟨ha, hb, _, _⟩ := fields_hdr q 2 l leaf 0 0 header hl hf (by decide) (by decide)
  change decodeFrame q = _
  simp only [decodeFrame, show tagOf q = 0 from tagOf_reqWotsCompress ..,
    show kindOf q = 2 from kindOf_reqWotsCompress .., ne_eq, not_true_eq_false, if_false,
    tree_word, ha, hb, endpoints, framed, header, xmssLeafAt]
  exact if_pos (show q = reqWotsCompress l leaf tree ends from rfl)

theorem decode_forsCompress (tree : BitVec 64) (roots : Fin 8 → Node) :
    decodeFrame (reqForsCompress tree roots) = some
      ⟨forsCompressAt tree, (List.finRange 8).map fun i =>
        (forsAt i.val 16 0 tree, Spec.packNode (roots i))⟩ := by
  let q := reqForsCompress tree roots
  have words (i : Fin 24) : word q i.val = compressWords 24 8 (by decide) 28#64 tree roots i :=
    unpackWord_packWords _ i
  have tree_word : word q 1 = tree := words 1
  have inputs := compress_inputs (m := 24) (by decide) (by decide) 28#64 tree roots words
  have header : word0Of q = 28#64 := word0Of_qBlock3 ..
  change decodeFrame q = _
  simp only [decodeFrame, show tagOf q = 0 from tagOf_reqForsCompress ..,
    show kindOf q = 7 from kindOf_reqForsCompress .., ne_eq, not_true_eq_false, if_false,
    tree_word, inputs, framed, header, forsCompressAt]
  exact if_pos (show q = reqForsCompress tree roots from rfl)

/-- A clear FORS-leaf lookup can reach the planted leaf value only when the
    verifier supplied the actual, previously disclosed secret. -/
theorem forsLeaf_exposes (g hi : Table Address) (residual : Hash)
    (k i : Nat) (hk : k < 256) (hi' : i < 65536) (tree : BitVec 64) (x secret : Node)
    (s : State Address) (bad : Bool) (valid : Coherent decodeFrame g residual s)
    (honest : g (secretAddress 1 k (i / 2) tree (i % 2 == 1)) = Spec.packNode secret)
    (out : (BitVec 256 × State Address) × (Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decodeFrame hi (reqForsLeaf k i tree x) s)).run (s.seen, bad)))
    (clear : out.2.2 = false)
    (hit : (reference decodeFrame g hi residual (reqForsLeaf k i tree x)).extractLsb' 0 128 =
      (reference decodeFrame g hi residual (reqForsLeaf k i tree secret)).extractLsb' 0 128) :
    x = secret ∧ s.seen (secretAddress 1 k (i / 2) tree (i % 2 == 1)) = some (Spec.packNode secret) := by
  let d := secretAddress 1 k (i / 2) tree (i % 2 == 1)
  let frame (v : Node) : Frame Address := ⟨forsLeafAt k i tree, [(d, Spec.packNode v)]⟩
  have hf (v : Node) : decodeFrame (reqForsLeaf k i tree v) = some (frame v) :=
    decode_forsLeaf k i hk hi' tree v
  have actual (v : Node) (h : (frame v).Matches g) : g d = Spec.packNode v :=
    h (d, Spec.packNode v) List.mem_cons_self
  have hcanon : (frame secret).Matches g := by
    intro p hp
    change p ∈ [(d, Spec.packNode secret)] at hp
    rcases List.mem_singleton.mp hp with rfl
    exact honest
  obtain ⟨equal, seen⟩ := request_no_collision decodeFrame g hi residual
    (reqForsLeaf k i tree x) (reqForsLeaf k i tree secret) s bad valid (frame x) (frame secret)
    (hf x) (hf secret) rfl hcanon (fun h =>
      congrArg (reqForsLeaf k i tree) (by
        have he := congrArg Spec.unpackNode ((actual x h).symm.trans honest)
        simpa only [Spec.unpackNode_packNode] using he)) out run clear hit
  have he := Extraction.forsLeaf_payload_injective k i tree equal
  subst x
  exact ⟨rfl, seen (d, Spec.packNode secret) List.mem_cons_self⟩

structure GrindInput where
  position : Address
  child : Address
  payload : BitVec 128
  ctr : BitVec 16

def grindPosition (l leaf : Nat) (tree : BitVec 64) : Address :=
  address (w0Hdr 0 3 l leaf 0 0) tree

def grindChild (l leaf : Nat) (tree : BitVec 64) : Address :=
  let t := (tree <<< 8) ||| BitVec.ofNat 64 leaf
  if l = 0 then forsCompressAt t else xmssAt (l - 1) 8 0 t

def decodeGrind (q : Query) : Option GrindInput :=
  if tagOf q = 0 ∧ kindOf q = 3 then
    let l := slot q 8 8
    let leaf := slot q 16 8
    let tree := word q 1
    let ctr := (word0Of q).extractLsb' 32 16
    let value := node q 2
    if q = reqWotsGrind l leaf ctr.toNat tree value then
      some ⟨grindPosition l leaf tree, grindChild l leaf tree, Spec.packNode value, ctr⟩
    else none
  else none

theorem decode_reqWotsGrind (l leaf : Nat) (hl : l < 256) (hf : leaf < 256)
    (ctr : BitVec 16) (tree : BitVec 64) (x : Node) :
    decodeGrind (reqWotsGrind l leaf ctr.toNat tree x) =
      some ⟨grindPosition l leaf tree, grindChild l leaf tree, Spec.packNode x, ctr⟩ := by
  let q := reqWotsGrind l leaf ctr.toNat tree x
  have hw (i : Fin 8) : word q i.val =
      (![w0Hdr 0 3 l leaf 0 ctr.toNat, tree, x.1, x.2, 0#64, 0#64, 0#64, 0#64] : Fin 8 → BitVec 64) i :=
    word_block1 _ _ _ _ _ _ _ _ i
  have ht : word q 1 = tree := hw 1
  have hn : node q 2 = x := Prod.ext (hw 2) (hw 3)
  have hs : word0Of q = w0Hdr 0 3 l leaf 0 ctr.toNat := word0Of_qBlock1 ..
  obtain ⟨h0, h1, _, hctr⟩ := fields_hdr q 3 l leaf 0 ctr.toNat hs hl hf (by decide) ctr.isLt
  have he : (word0Of q).extractLsb' 32 16 = ctr := BitVec.eq_of_toNat_eq hctr
  change decodeGrind q = _
  simp only [decodeGrind, show tagOf q = 0 from tagOf_reqWotsGrind ..,
    show kindOf q = 3 from kindOf_reqWotsGrind .., and_self, if_true, h0, h1, he, ht, hn]
  exact if_pos (show q = reqWotsGrind l leaf ctr.toNat tree x from rfl)

abbrev GrindPosition := Fin 256 × Fin 256 × BitVec 64
abbrev GrindSite := GrindPosition × BitVec 16

/-- Decode a serialized grind request in a byte-sized layer and leaf. -/
def decodeGrindSite (q : Query) : Option (GrindSite × Node) :=
  let l := slot q 8 8
  let leaf := slot q 16 8
  let tree := word q 1
  let counter := (word0Of q).extractLsb' 32 16
  let claim := node q 2
  if hl : l < 256 then
    if hf : leaf < 256 then
      if q = reqWotsGrind l leaf counter.toNat tree claim then
        some (((⟨l, hl⟩, ⟨leaf, hf⟩, tree), counter), claim)
      else none
    else none
  else none

theorem decodeGrindSite_request (i : GrindSite) (claim : Node) :
    decodeGrindSite (reqWotsGrind i.1.1.val i.1.2.1.val i.2.toNat i.1.2.2 claim) =
      some (i, claim) := by
  let q := reqWotsGrind i.1.1.val i.1.2.1.val i.2.toNat i.1.2.2 claim
  have hw (j : Fin 8) : word q j.val =
      (![w0Hdr 0 3 i.1.1.val i.1.2.1.val 0 i.2.toNat, i.1.2.2,
        claim.1, claim.2, 0#64, 0#64, 0#64, 0#64] : Fin 8 → BitVec 64) j :=
    word_block1 _ _ _ _ _ _ _ _ j
  have ht : word q 1 = i.1.2.2 := hw 1
  have hn : node q 2 = claim := Prod.ext (hw 2) (hw 3)
  have hs : word0Of q = w0Hdr 0 3 i.1.1.val i.1.2.1.val 0 i.2.toNat := word0Of_qBlock1 ..
  obtain ⟨hl, hf, _, hc⟩ := fields_hdr q 3 i.1.1.val i.1.2.1.val 0 i.2.toNat hs
    i.1.1.isLt i.1.2.1.isLt (by decide) i.2.isLt
  have ctr : (word0Of q).extractLsb' 32 16 = i.2 := BitVec.eq_of_toNat_eq hc
  change decodeGrindSite q = _
  simp only [decodeGrindSite, hl, hf, ht, hn, ctr, dif_pos i.1.1.isLt, dif_pos i.1.2.1.isLt]
  exact if_pos (show q = _ by rfl)

theorem decodeGrindSite_sound {q : Query} {i : GrindSite} {claim : Node}
    (decoded : decodeGrindSite q = some (i, claim)) :
    q = reqWotsGrind i.1.1.val i.1.2.1.val i.2.toNat i.1.2.2 claim := by
  unfold decodeGrindSite at decoded
  dsimp only at decoded
  split at decoded
  · split at decoded
    · split at decoded
      · rename_i eq
        cases decoded
        exact eq
      · cases decoded
    · cases decoded
  · cases decoded

theorem decodeGrind_of_site {q : Query} {i : GrindSite} {claim : Node}
    (decoded : decodeGrindSite q = some (i, claim)) :
    decodeGrind q =
      some ⟨grindPosition i.1.1.val i.1.2.1.val i.1.2.2,
        grindChild i.1.1.val i.1.2.1.val i.1.2.2, Spec.packNode claim, i.2⟩ := by
  rw [decodeGrindSite_sound decoded]
  exact decode_reqWotsGrind _ _ i.1.1.isLt i.1.2.1.isLt _ _ _

theorem decodeGrindSite_none (q : Query) :
    decodeGrindSite q = none ↔ decodeGrind q = none := by
  constructor
  · intro no
    unfold decodeGrind
    split
    · dsimp only
      split
      · rename_i eq
        let l : Fin 256 := ⟨slot q 8 8, (BitVec.extractLsb' 8 8 (word0Of q)).isLt⟩
        let leaf : Fin 256 := ⟨slot q 16 8, (BitVec.extractLsb' 16 8 (word0Of q)).isLt⟩
        let i : GrindSite := ((l, leaf, word q 1), (word0Of q).extractLsb' 32 16)
        have read := decodeGrindSite_request i (node q 2)
        change decodeGrindSite (reqWotsGrind (slot q 8 8) (slot q 16 8)
          ((word0Of q).extractLsb' 32 16).toNat (word q 1) (node q 2)) = _ at read
        rw [← eq, no] at read
        cases read
      · rfl
    · rfl
  · intro no
    cases h : decodeGrindSite q with
    | none => rfl
    | some value =>
      have read := decodeGrind_of_site (i := value.1) (claim := value.2) h
      rw [no] at read
      cases read

/-- The selected grind ends at its first successful counter. All other
    fresh requests at the position run through the residual binding test. -/
def grindRequest (grindTable : Address → BlindCore.GrindPrefix) (q : Query) (input : GrindInput)
    (s : State Address) : OracleComp (Blind Address) (BitVec 256) :=
  BlindCore.grindQuery s.seen (grindTable input.position) input.child q input.payload input.ctr (s.cache q)

theorem grindRequest_bill (g : Table Address) (grindTable : Address → BlindCore.GrindPrefix)
    (q : Query) (input : GrindInput) (s : State Address) :
    expectedValue (BlindCore.billed g (grindRequest grindTable q input s)) BlindCore.invoice ≤ 2 * BlindCore.risk :=
  BlindCore.grindQuery_fee g s.seen (grindTable input.position) input.child q input.payload input.ctr (s.cache q)

/-- Trusted signing replies read labels explicitly. A reader has no operation
    that can inspect a hidden label without adding it to the disclosed record. -/
abbrev ReceiptSpec := Address →ₒ BitVec 128

private def readNode (d : Address) : OracleComp ReceiptSpec Node :=
  Spec.unpackNode <$> ReceiptSpec.query d

private theorem eval_readNode (g : Table Address) (d : Address) :
    evalWithAnswerFn g (readNode d) = Spec.unpackNode (g d) := rfl

private def gather {ι α : Type} {σ : OracleSpec ι} : (n : Nat) → (Fin n → OracleComp σ α) →
    OracleComp σ (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let first ← f 0
    let rest ← gather n fun i => f i.succ
    return Fin.cons first rest

private theorem eval_gather {ι α : Type} {σ : OracleSpec ι} (g : QueryImpl σ Id) (n : Nat)
    (f : Fin n → OracleComp σ α) :
    evalWithAnswerFn g (gather n f) = fun i => evalWithAnswerFn g (f i) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [gather, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp

def forsSecretAt (k idx : Nat) (tree : BitVec 64) : Address :=
  secretAddress 1 k (idx / 2) tree (idx % 2 == 1)

def forsAuthAt (k idx height : Nat) (tree : BitVec 64) : Address :=
  let sibling := (idx / 2 ^ height) ^^^ 1
  if height = 0 then forsLeafAt k sibling tree else forsAt k height sibling tree

def xmssAuthAt (l leaf height : Nat) (tree : BitVec 64) : Address :=
  let sibling := (leaf / 2 ^ height) ^^^ 1
  if height = 0 then xmssLeafAt l sibling tree else xmssAt l height sibling tree

def chainAt (l leaf chain step : Nat) (tree : BitVec 64) : Address :=
  if step = 0 then secretAddress 0 l (16 * leaf + chain / 2) tree (chain % 2 == 1)
  else wotsAt l leaf chain (step - 1) tree

def keygenReceipt : OracleComp ReceiptSpec PublicKey :=
  ReceiptSpec.query (xmssAt 4 8 0 0#64)

def forsReceipt (tree : BitVec 64) (k : Fin 8) (i : Nat) : OracleComp ReceiptSpec Spec.ForsTreeSig := do
  let secret ← readNode (forsSecretAt k.val i tree)
  let auth ← gather 16 fun height => readNode (forsAuthAt k.val i height.val tree)
  return ⟨secret, auth⟩

def layerReceipt (tree : BitVec 64) (l : Fin 5) (g : BitVec 16 × Node) : OracleComp ReceiptSpec Spec.LayerSig := do
  let leaf := Extraction.leafAt tree l.val
  let taddr := Extraction.treeAt tree (l.val + 1)
  let wots ← gather 22 fun c => readNode
    (chainAt l.val leaf c.val (extractDigit g.2.1 g.2.2 c) taddr)
  let auth ← gather 8 fun height => readNode (xmssAuthAt l.val leaf height.val taddr)
  return ⟨wots, auth, g.1⟩

/-- The signer exposes its FORS leaf secrets, WOTS start nodes, and
    authentication siblings once all five grinds have succeeded. -/
def signReceipt (randomizer : Node) (digest : BitVec 256) (grinds : Fin 5 → BitVec 16 × Node) :
    OracleComp ReceiptSpec Spec.Sig := do
  let d := Spec.parseDigest digest
  let fors ← gather 8 fun k => forsReceipt d.1 k (d.2 k)
  let layers ← gather 5 fun l => layerReceipt d.1 l (grinds l)
  return ⟨randomizer, fors, layers⟩

theorem eval_forsReceipt (g : Table Address) (tree : BitVec 64) (k : Fin 8) (i : Nat) :
    evalWithAnswerFn g (forsReceipt tree k i) =
      ⟨Spec.unpackNode (g (forsSecretAt k.val i tree)),
        fun height => Spec.unpackNode (g (forsAuthAt k.val i height.val tree))⟩ := by
  simp only [forsReceipt, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_gather, eval_readNode]

theorem eval_layerReceipt (g : Table Address) (tree : BitVec 64) (l : Fin 5)
    (answer : BitVec 16 × Node) :
    let leaf := Extraction.leafAt tree l.val
    let taddr := Extraction.treeAt tree (l.val + 1)
    evalWithAnswerFn g (layerReceipt tree l answer) =
      ⟨fun c => Spec.unpackNode (g (chainAt l.val leaf c.val (extractDigit answer.2.1 answer.2.2 c) taddr)),
        fun height => Spec.unpackNode (g (xmssAuthAt l.val leaf height.val taddr)), answer.1⟩ := by
  simp only [layerReceipt, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_gather, eval_readNode]

theorem eval_signReceipt (g : Table Address) (randomizer : Node) (digest : BitVec 256)
    (grinds : Fin 5 → BitVec 16 × Node) :
    let d := Spec.parseDigest digest
    evalWithAnswerFn g (signReceipt randomizer digest grinds) =
      ⟨randomizer, fun k => evalWithAnswerFn g (forsReceipt d.1 k (d.2 k)),
        fun l => evalWithAnswerFn g (layerReceipt d.1 l (grinds l))⟩ := by
  simp only [signReceipt, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_gather]

theorem eval_keygenReceipt (g : Table Address) :
    evalWithAnswerFn g keygenReceipt = g (xmssAt 4 8 0 0#64) := rfl

/-- Interpret honest disclosures in the same record used by raw queries. -/
def receiptOracle : QueryImpl ReceiptSpec (StateT (State Address) (OracleComp (Blind Address))) :=
  fun d s => do
    let y ← disclose d
    return (y, {s with seen := Function.update s.seen d (some y)})

/-- Every request of a receipt is authorized, on every branch of its input labels. -/
def ReceiptWithin {α : Type} (allowed : Address → Prop) (p : OracleComp ReceiptSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun d _ rest => allowed d ∧ ∀ x, rest x) p

theorem receiptWithin_pure {α : Type} (allowed : Address → Prop) (a : α) :
    ReceiptWithin allowed (pure a : OracleComp ReceiptSpec α) := by
  simp only [ReceiptWithin, construct_pure]

theorem receiptWithin_bind {α β : Type} (allowed : Address → Prop)
    (p : OracleComp ReceiptSpec α) (f : α → OracleComp ReceiptSpec β)
    (head : ReceiptWithin allowed p) (tail : ∀ x, ReceiptWithin allowed (f x)) :
    ReceiptWithin allowed (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [pure_bind] using tail x
  | query_bind q k ih =>
    simp only [ReceiptWithin, construct_query_bind, bind_assoc] at head ⊢
    exact ⟨head.1, fun x => ih x (head.2 x)⟩

private theorem readNode_within (allowed : Address → Prop) (d : Address) (safe : allowed d) :
    ReceiptWithin allowed (readNode d) := by
  unfold readNode
  rw [map_eq_pure_bind]
  simp only [ReceiptWithin, construct_query_bind, construct_pure]
  exact ⟨safe, fun _ => trivial⟩

private theorem gather_within {α : Type} (allowed : Address → Prop) (n : Nat)
    (f : Fin n → OracleComp ReceiptSpec α) (safe : ∀ i, ReceiptWithin allowed (f i)) :
    ReceiptWithin allowed (gather n f) := by
  induction n with
  | zero => exact receiptWithin_pure _ _
  | succ n ih =>
    unfold gather
    apply receiptWithin_bind _ _ _ (safe 0)
    intro x
    apply receiptWithin_bind _ _ _ (ih _ (fun i => safe i.succ))
    exact fun _ => receiptWithin_pure _ _

theorem signReceipt_within (allowed : Address → Prop) (randomizer : Node) (digest : BitVec 256)
    (grinds : Fin 5 → BitVec 16 × Node)
    (forsSecret : ∀ k : Fin 8, allowed (forsSecretAt k.val ((Spec.parseDigest digest).2 k) (Spec.parseDigest digest).1))
    (forsAuth : ∀ (k : Fin 8) (j : Fin 16), allowed
      (forsAuthAt k.val ((Spec.parseDigest digest).2 k) j.val (Spec.parseDigest digest).1))
    (wots : ∀ (l : Fin 5) (c : Fin 22), allowed (chainAt l.val (Extraction.leafAt (Spec.parseDigest digest).1 l.val)
      c.val (extractDigit (grinds l).2.1 (grinds l).2.2 c)
      (Extraction.treeAt (Spec.parseDigest digest).1 (l.val + 1))))
    (xmssAuth : ∀ (l : Fin 5) (j : Fin 8), allowed
      (xmssAuthAt l.val (Extraction.leafAt (Spec.parseDigest digest).1 l.val) j.val
        (Extraction.treeAt (Spec.parseDigest digest).1 (l.val + 1)))) :
    ReceiptWithin allowed (signReceipt randomizer digest grinds) := by
  unfold signReceipt
  dsimp only
  apply receiptWithin_bind
  · apply gather_within
    intro k
    unfold forsReceipt
    apply receiptWithin_bind _ _ _ (readNode_within _ _ (forsSecret k))
    intro x
    apply receiptWithin_bind _ _ _ (gather_within _ _ _ (fun j => readNode_within _ _ (forsAuth k j)))
    exact fun _ => receiptWithin_pure _ _
  · intro f
    apply receiptWithin_bind
    · apply gather_within
      intro l
      unfold layerReceipt
      dsimp only
      apply receiptWithin_bind _ _ _ (gather_within _ _ _ (fun c => readNode_within _ _ (wots l c)))
      intro x
      apply receiptWithin_bind _ _ _ (gather_within _ _ _ (fun j => readNode_within _ _ (xmssAuth l j)))
      exact fun _ => receiptWithin_pure _ _
    · exact fun _ => receiptWithin_pure _ _

theorem receipt_preserves_within {α : Type} (allowed : Address → Prop) (p : OracleComp ReceiptSpec α)
    (authorized : ReceiptWithin allowed p) (s : State Address) (h : Within allowed s)
    (out : α × State Address) (run : out ∈ support ((simulateQ receiptOracle p).run s)) :
    Within allowed out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst out
    exact h
  | query_bind q k ih =>
    simp only [ReceiptWithin, construct_query_bind] at authorized
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨x, t⟩, first, rest⟩ := run
    simp only [receiptOracle, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at first
    obtain ⟨v, _, eq⟩ := first
    cases eq
    apply ih x (authorized.2 x) _ ?_ rest
    intro d known
    by_cases same : d = q
    · exact same ▸ authorized.1
    · apply h d
      simpa only [Function.update_of_ne same] using known

section Verification

open Spec

private def climb (req : Nat → Nat → Node → Node → Query) (idx : Nat) (leaf : Node) :
    (height : Nat) → (Fin height → Node) → OracleComp HashSpec Node
  | 0, _ => pure leaf
  | height + 1, auth => do
    let cur ← climb req idx leaf height (fun i => auth i.castSucc)
    let sibling := auth (Fin.last height)
    let pos := idx / 2 ^ height
    if pos % 2 = 0 then loNode <$> queryH (req (height + 1) (pos / 2) cur sibling)
    else loNode <$> queryH (req (height + 1) (pos / 2) sibling cur)

private theorem eval_climb (h : Hash) (req : Nat → Nat → Node → Node → Query)
    (idx : Nat) (leaf : Node) (height : Nat) (auth : Fin height → Node) :
    evalWithAnswerFn h (climb req idx leaf height auth) =
      merkleClimbF (fun level pos l r => loNode (h (req level pos l r))) idx leaf height auth := by
  induction height with
  | zero => rfl
  | succ height ih =>
    by_cases he : idx / 2 ^ height % 2 = 0
    · simp only [climb, merkleClimbF, evalWithAnswerFn_bind, evalWithAnswerFn_map,
        evalWithAnswerFn_queryH, ih, if_pos he]
      rfl
    · simp only [climb, merkleClimbF, evalWithAnswerFn_bind, evalWithAnswerFn_map,
        evalWithAnswerFn_queryH, ih, if_neg he]
      rfl

private theorem calls_climb (h : Hash) (req : Nat → Nat → Node → Node → Query)
    (idx : Nat) (leaf : Node) (height : Nat) (auth : Fin height → Node) :
    hashCalls h (climb req idx leaf height auth) = height := by
  induction height with
  | zero => rfl
  | succ height ih =>
    simp only [climb, hashCalls_bind, ih]
    split <;> simp only [map_eq_pure_bind, hashCalls_bind, hashCalls_queryH, hashCalls_pure, add_zero]

private theorem calls_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α) :
    hashCalls h (gather n f) = ∑ i, hashCalls h (f i) := by
  induction n with
  | zero => simp [gather, hashCalls_pure]
  | succ n ih =>
    simp only [gather, hashCalls_bind, hashCalls_pure, add_zero, ih, Fin.sum_univ_succ]

private theorem calls_chain (h : Hash) (l leaf c : Nat) (tree : BitVec 64)
    (x : Node) (start length : Nat) : hashCalls h (wotsChainM l leaf c tree x start length) = length := by
  induction length generalizing x start with
  | zero => rfl
  | succ length ih => simp only [wotsChainM, hashCalls_bind, hashCalls_queryH, ih, Nat.add_comm]

private def forsVerify (s : Sig) (tree : BitVec 64) (idxs : Fin 8 → Nat) : OracleComp HashSpec Node := do
  let roots ← gather 8 fun k => do
    let y ← queryH (reqForsLeaf k.val (idxs k) tree (s.fors k).skLeaf)
    climb (reqForsNode k.val · · tree) (idxs k) (loNode y) 16 (s.fors k).auth
  loNode <$> queryH (reqForsCompress tree roots)

private theorem eval_forsVerify (h : Hash) (s : Sig) (tree : BitVec 64) (idxs : Fin 8 → Nat) :
    evalWithAnswerFn h (forsVerify s tree idxs) = loNode (h (reqForsCompress tree (Extraction.forsRoots h tree idxs s))) := by
  simp only [forsVerify, evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_queryH,
    eval_gather, eval_climb]
  rfl

private theorem calls_forsVerify (h : Hash) (s : Sig) (tree : BitVec 64) (idxs : Fin 8 → Nat) :
    hashCalls h (forsVerify s tree idxs) = 137 := by
  simp only [forsVerify, map_eq_pure_bind, hashCalls_bind, calls_gather, calls_climb, hashCalls_queryH,
    hashCalls_pure, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private def layerVerify (s : Sig) (l : Fin 5) (tree : BitVec 64) (root : Node) :
    OracleComp HashSpec (Option (BitVec 64 × Node)) := do
  let leaf := (tree &&& 255#64).toNat
  let taddr := tree >>> 8
  let ls := s.layers l
  let d := loNode (← queryH (reqWotsGrind l.val leaf ls.ctr.toNat taddr root))
  if digitSum d.1 d.2 = TARGET_SUM then
    let ends ← gather 22 fun c =>
      let j := extractDigit d.1 d.2 c
      wotsChainM l.val leaf c.val taddr (ls.wots c) j (digitMax c - j)
    let y ← queryH (reqWotsCompress l.val leaf taddr ends)
    let root ← climb (reqXmssNode l.val · · taddr) leaf (loNode y) 8 ls.auth
    return some (taddr, root)
  else return none

private theorem eval_layerVerify (h : Hash) (s : Sig) (l : Fin 5) (tree : BitVec 64) (root : Node) :
    evalWithAnswerFn h (layerVerify s l tree root) = verifyLayerStepF h s l tree root := by
  simp only [layerVerify, verifyLayerStepF, evalWithAnswerFn_bind, evalWithAnswerFn_queryH]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_queryH, eval_gather,
    eval_wotsChainM, eval_climb, evalWithAnswerFn_pure]
  rfl

private theorem calls_layerVerify (h : Hash) (s : Sig) (l : Fin 5) (tree : BitVec 64) (root : Node) :
    hashCalls h (layerVerify s l tree root) = if (verifyLayerStepF h s l tree root).isSome then 673 else 1 := by
  simp only [layerVerify, verifyLayerStepF, hashCalls_bind, hashCalls_queryH, evalWithAnswerFn_queryH]
  split
  · rename_i valid
    simp only [hashCalls_bind, hashCalls_queryH, calls_gather, calls_chain, calls_climb, hashCalls_pure,
      Option.isSome_some, if_true, add_zero]
    rw [verify_steps_sum _ _ valid]
  · simp only [hashCalls_pure, Option.isSome_none, Bool.false_eq_true, if_false, add_zero]

attribute [local irreducible] verifyLayerStepF

private def layersVerify (s : Sig) : List (Fin 5) → BitVec 64 → Node → OracleComp HashSpec (Option Node)
  | [], _, root => pure (some root)
  | l :: ls, tree, root => do
    let some (taddr, child) ← layerVerify s l tree root | return none
    layersVerify s ls taddr child

private def layerResult (h : Hash) (s : Sig) : List (Fin 5) → BitVec 64 → Node → Option Node
  | [], _, root => some root
  | l :: ls, tree, root =>
    match verifyLayerStepF h s l tree root with
    | none => none
    | some (taddr, child) => layerResult h s ls taddr child

private theorem eval_layersVerify (h : Hash) (s : Sig) (ls : List (Fin 5)) (tree : BitVec 64) (root : Node) :
    evalWithAnswerFn h (layersVerify s ls tree root) = layerResult h s ls tree root := by
  induction ls generalizing tree root with
  | nil => rfl
  | cons l ls ih =>
    simp only [layersVerify, layerResult, evalWithAnswerFn_bind, eval_layerVerify]
    cases verifyLayerStepF h s l tree root with
    | none => rfl
    | some p => obtain ⟨t, r⟩ := p; exact ih t r

private def layersCost (h : Hash) (s : Sig) : List (Fin 5) → BitVec 64 → Node → Nat
  | [], _, _ => 0
  | l :: ls, tree, root =>
    match verifyLayerStepF h s l tree root with
    | none => 1
    | some (taddr, child) => 673 + layersCost h s ls taddr child

private theorem calls_layersVerify (h : Hash) (s : Sig) (ls : List (Fin 5)) (tree : BitVec 64) (root : Node) :
    hashCalls h (layersVerify s ls tree root) = layersCost h s ls tree root := by
  induction ls generalizing tree root with
  | nil => rfl
  | cons l ls ih =>
    simp only [layersVerify, layersCost, hashCalls_bind, calls_layerVerify, eval_layerVerify]
    cases verifyLayerStepF h s l tree root with
    | none => rfl
    | some p => obtain ⟨t, r⟩ := p; simp [ih]

/-- The verification path uses the raw oracle for each digest, FORS, WOTS
    and authentication-node lookup. -/
def verifyOracle (msg : Message) (pk : PublicKey) (s : Sig) : OracleComp HashSpec Bool := do
  let rawDigest ← queryH (reqHMsg s.rand msg)
  if powField rawDigest ≠ 0#16 then return false
  else
    let (tree, idxs) := parseDigest rawDigest
    let root ← forsVerify s tree idxs
    let some top ← layersVerify s (List.finRange 5) tree root | return false
    return decide (top = unpackNode pk)

theorem eval_verifyOracle (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) :
    evalWithAnswerFn h (verifyOracle msg pk s) = v1VerifyStructF h msg pk s := by
  simp only [verifyOracle, evalWithAnswerFn_bind, evalWithAnswerFn_queryH]
  unfold v1VerifyStructF
  dsimp only
  split
  · rfl
  · simp only [evalWithAnswerFn_bind, eval_forsVerify, eval_layersVerify]
    let d := parseDigest (h (reqHMsg s.rand msg))
    let root := loNode (h (reqForsCompress d.1 (Extraction.forsRoots h d.1 d.2 s)))
    have he : layerResult h s (List.finRange 5) d.1 root = verifyAllLayersF h s d.1 root := by
      rw [show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
      unfold verifyAllLayersF
      simp only [layerResult]
      rfl
    change (evalWithAnswerFn h (match layerResult h s (List.finRange 5) d.1 root with
      | some top => pure (decide (top = unpackNode pk)) | _ => pure false)) =
      (match verifyAllLayersF h s d.1 root with
      | some top => decide (top = unpackNode pk) | none => false)
    rw [he]
    cases verifyAllLayersF h s d.1 root <;> rfl

theorem calls_verifyOracle (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) :
    hashCalls h (verifyOracle msg pk s) = verifyCallsF h msg s := by
  simp only [verifyOracle, hashCalls_bind, hashCalls_queryH, evalWithAnswerFn_queryH]
  unfold verifyCallsF
  dsimp only
  split
  · simp only [hashCalls_pure, add_zero]
  · simp only [hashCalls_bind, calls_forsVerify, eval_forsVerify, calls_layersVerify, eval_layersVerify]
    let d := parseDigest (h (reqHMsg s.rand msg))
    let root := loNode (h (reqForsCompress d.1 (Extraction.forsRoots h d.1 d.2 s)))
    have hc : layersCost h s (List.finRange 5) d.1 root = verifyLayersCallsF h s d.1 root := by
      rw [show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
      unfold verifyLayersCallsF
      simp only [layersCost]
      repeat' (first | rfl | (split <;> simp_all only))
    change 1 + (137 + (layersCost h s (List.finRange 5) d.1 root + _)) = 138 + verifyLayersCallsF h s d.1 root
    rw [hc]
    cases layerResult h s (List.finRange 5) d.1 root <;> simp only [hashCalls_pure, add_zero, ← Nat.add_assoc]

section VerificationTrace

open Extraction

/-- Pair each FORS verification request with the canonical request at
that address, in verification order. -/
def forsTreePairs (h : Hash) (sk : SecretKey) (s : Sig) (tree : BitVec 64)
    (indices : Fin 8 → Nat) (k : Fin 8) : List (Query × Query) :=
  let i := indices k
  let q := reqForsLeaf k.val i tree (s.fors k).skLeaf
  let canonical := reqForsLeaf k.val i tree (forsSecretF h sk tree k i)
  (q, canonical) :: (merkleTrace h
      (fun level pos p => reqForsNode k.val level pos tree p.1 p.2)
      (forsLeafPkF h sk tree k) i (loNode (h q)) 16 (s.fors k).auth).reverse

def forsPairs (h : Hash) (sk : SecretKey) (s : Sig) (tree : BitVec 64)
    (indices : Fin 8 → Nat) : List (Query × Query) :=
  (List.finRange 8).flatMap (forsTreePairs h sk s tree indices) ++
    [(reqForsCompress tree (forsRoots h tree indices s),
      reqForsCompress tree (honestForsRoots h sk tree))]

/-- Every chain query in a verifier layer, including the first query
that reads the signature's claimed chain node. -/
def chainPairs (h : Hash) (sk : SecretKey) (s : LayerSig) (l : Fin 5)
    (tree : BitVec 64) (leaf : Nat) (child : Node) (c : Fin 22) : List (Query × Query) :=
  let d := layerDigest h l tree leaf s.ctr child
  let start := extractDigit d.1 d.2 c
  (List.range (digitMax c - start)).map fun offset =>
    let value := wotsChainF h l.val leaf c.val tree (s.wots c) start offset
    let canonical := chainNode h sk l.val leaf tree c (start + offset)
    (reqWotsChain l.val leaf c.val (start + offset) tree value,
      reqWotsChain l.val leaf c.val (start + offset) tree canonical)

def layerPairs (h : Hash) (sk : SecretKey) (s : LayerSig) (l : Fin 5)
    (tree : BitVec 64) (leaf : Nat) (child : Node) : List (Query × Query) :=
  let ends := layerEnds h s l tree leaf child
  let q := reqWotsCompress l.val leaf tree ends
  (List.finRange 22).flatMap (chainPairs h sk s l tree leaf child) ++
    [(q, reqWotsCompress l.val leaf tree (fun c => chainNode h sk l.val leaf tree c (digitMax c)))] ++
    (merkleTrace h (fun level pos p => reqXmssNode l.val level pos tree p.1 p.2)
      (wotsLeafPkF h sk l.val tree) leaf (loNode (h q)) 8 s.auth).reverse

def Clear (h : Hash) (pairs : List (Query × Query)) : Prop :=
  ∀ pair ∈ pairs, ¬ TargetCollision h pair.1 pair.2

theorem forsChecks_of_trace (h : Hash) (sk : SecretKey) (s : Sig) (tree : BitVec 64)
    (indices : Fin 8 → Nat) (clear : Clear h (forsPairs h sk s tree indices)) :
    ForsChecks h sk tree indices s := by
  have tree_clear (k : Fin 8) : Clear h (forsTreePairs h sk s tree indices k) := by
    intro pair hp
    apply clear pair
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩
  apply forsChecks_of_clear
  · intro k pair hp
    apply tree_clear k
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr hp)
  · refine clear (_, _) ?_
    exact List.mem_append_right _ List.mem_cons_self
  · intro k
    refine tree_clear k (_, _) ?_
    exact List.mem_cons_self

theorem layerChecks_of_trace (h : Hash) (sk : SecretKey) (s : LayerSig) (l : Fin 5)
    (tree : BitVec 64) (leaf : Nat) (child honestChild : Node)
    (clear : Clear h (layerPairs h sk s l tree leaf child))
    (exposed : ∀ c,
      let d := layerDigest h l tree leaf s.ctr child
      let i := extractDigit d.1 d.2 c
      i < digitMax c → s.wots c = chainNode h sk l.val leaf tree c i →
        ∃ g, grindCtrF h l.val leaf tree honestChild = some g ∧
          extractDigit g.2.1 g.2.2 c ≤ i)
    (grind : ∀ g, grindCtrF h l.val leaf tree honestChild = some g →
      ¬ TargetCollision h (reqWotsGrind l.val leaf s.ctr.toNat tree child)
        (reqWotsGrind l.val leaf g.1.toNat tree honestChild)) :
    LayerChecks h sk s l tree leaf child honestChild := by
  apply layerChecks_of_clear h sk s l tree leaf child honestChild _ _ _ exposed grind
  · intro pair hp
    apply clear pair
    exact List.mem_append_right _ (List.mem_reverse.mpr hp)
  · refine clear (_, _) ?_
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · intro c offset
    dsimp only
    intro ho
    refine clear (_, _) ?_
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_map.mpr
      ⟨offset, List.mem_range.mpr ho, rfl⟩⟩

/-- The complete public verification trace on a path that reaches all
five layers. Only the first component of each binding pair is queried. -/
def verificationQueries (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (roots : Nat → Node) : List Query :=
  let digestQuery := reqHMsg s.rand msg
  let (tree, indices) := parseDigest (h digestQuery)
  digestQuery :: ((forsPairs h sk s tree indices).map Prod.fst ++
    (List.finRange 5).flatMap fun l =>
      let leaf := leafAt tree l.val
      let address := treeAt tree (l.val + 1)
      let child := roots l.val
      reqWotsGrind l.val leaf (s.layers l).ctr.toNat address child ::
        (layerPairs h sk (s.layers l) l address leaf child).map Prod.fst)

theorem accepted_powField (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig)
    (accepted : v1VerifyStructF h msg pk s = true) :
    powField (h (reqHMsg s.rand msg)) = 0#16 := by
  unfold v1VerifyStructF at accepted
  dsimp only at accepted
  by_contra hne
  simp only [hne, if_true, Bool.false_eq_true] at accepted

theorem accepted_path (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig)
    (accepted : v1VerifyStructF h msg pk s = true) :
    let d := parseDigest (h (reqHMsg s.rand msg))
    ∃ roots, roots 0 = loNode (h (reqForsCompress d.1 (forsRoots h d.1 d.2 s))) ∧
      roots 5 = unpackNode pk ∧ VerifyPath h s d.1 roots := by
  have hpow := accepted_powField h msg pk s accepted
  let d := parseDigest (h (reqHMsg s.rand msg))
  let child := loNode (h (reqForsCompress d.1 (forsRoots h d.1 d.2 s)))
  unfold v1VerifyStructF at accepted
  dsimp only at accepted
  simp only [hpow, ne_eq, not_true_eq_false, if_false] at accepted
  change (match verifyAllLayersF h s d.1 child with
    | some root => decide (root = unpackNode pk)
    | none => false) = true at accepted
  cases he : verifyAllLayersF h s d.1 child with
  | none => simp only [he, Bool.false_eq_true] at accepted
  | some root =>
    have eq : root = unpackNode pk := by simpa only [he, decide_eq_true_eq] using accepted
    rw [eq] at he
    exact verification_path h s d.1 child _ he

/-- Count repeat calls in the queried order under a fixed shared hash. -/
def queryTrace {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ tail => q :: tail (h q)) p

private theorem queryTrace_pure {α : Type} (h : Hash) (a : α) :
    queryTrace h (pure a : OracleComp HashSpec α) = [] := rfl

private theorem queryTrace_queryH (h : Hash) (q : Query) :
    queryTrace h (queryH q) = [q] := rfl

private theorem eval_queryH (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryH q) = h q := rfl

private theorem queryTrace_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    queryTrace h (p >>= k) = queryTrace h p ++ queryTrace h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [pure_bind, queryTrace_pure, evalWithAnswerFn_pure, List.nil_append]
  | query_bind q f ih =>
    rw [bind_assoc]
    change q :: queryTrace h (f (h q) >>= k) =
      (q :: queryTrace h (f (h q))) ++ queryTrace h (k (evalWithAnswerFn h (f (h q))))
    rw [ih]
    rfl

private theorem queryTrace_map {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    queryTrace h (f <$> p) = queryTrace h p := by
  rw [map_eq_bind_pure_comp, queryTrace_bind]
  simp only [Function.comp_def, queryTrace_pure, List.append_nil]

private theorem queryTrace_climbM (h : Hash) (wire : Nat → Nat → Node × Node → Query)
    (leaves : Nat → Node) (i : Nat) (leaf : Node) (height : Nat) (auth : Fin height → Node) :
    queryTrace h (climb (fun l j a b => wire l j (a, b)) i leaf height auth) =
      (merkleTrace h wire leaves i leaf height auth).reverse.map Prod.fst := by
  induction height with
  | zero => rfl
  | succ height ih =>
    simp only [climb, queryTrace_bind, eval_climb, ih,
      merkleTrace, List.reverse_cons, List.map_append, List.map_singleton]
    split <;> rfl

private theorem queryTrace_gather {α : Type} (h : Hash) (n : Nat)
    (f : Fin n → OracleComp HashSpec α) :
    queryTrace h (gather n f) = (List.finRange n).flatMap (fun i => queryTrace h (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gather, queryTrace_bind, queryTrace_pure, List.append_nil, List.finRange_succ,
      List.flatMap_cons, List.flatMap_map, ih]

private theorem queryTrace_forsVerify (h : Hash) (sk : SecretKey) (s : Sig) (tree : BitVec 64)
    (indices : Fin 8 → Nat) :
    queryTrace h (forsVerify s tree indices) = (forsPairs h sk s tree indices).map Prod.fst := by
  let one (k : Fin 8) : OracleComp HashSpec Node := do
    let y ← queryH (reqForsLeaf k.val (indices k) tree (s.fors k).skLeaf)
    climb (reqForsNode k.val · · tree) (indices k) (loNode y) 16 (s.fors k).auth
  have root : evalWithAnswerFn h (gather 8 one) = forsRoots h tree indices s := by
    rw [eval_gather]
    funext k
    simp only [one, evalWithAnswerFn_bind, eval_queryH, eval_climb]
    rfl
  have trace (k : Fin 8) : queryTrace h (one k) = (forsTreePairs h sk s tree indices k).map Prod.fst := by
    simp only [one, queryTrace_bind, queryTrace_queryH, eval_queryH, forsTreePairs,
      List.map_cons, List.singleton_append]
    exact congrArg (List.cons _) (queryTrace_climbM h
      (fun level pos pair => reqForsNode k.val level pos tree pair.1 pair.2)
      (forsLeafPkF h sk tree k) (indices k) _ 16 (s.fors k).auth)
  change queryTrace h (gather 8 one >>= fun roots => loNode <$> queryH (reqForsCompress tree roots)) = _
  simp only [queryTrace_bind, queryTrace_gather, root, queryTrace_map, queryTrace_queryH, trace,
    forsPairs, List.map_append, List.map_flatMap, List.map_singleton]

attribute [local irreducible] reqWotsChain

private theorem queryTrace_wots (h : Hash) (l leaf c : Nat) (t : BitVec 64)
    (x : Node) (start n : Nat) :
    queryTrace h (wotsChainM l leaf c t x start n) =
      (List.range n).map (fun i =>
        reqWotsChain l leaf c (start + i) t (wotsChainF h l leaf c t x start i)) := by
  induction n generalizing x start with
  | zero => rfl
  | succ n ih =>
    rw [wotsChainM, queryTrace_bind, queryTrace_queryH, eval_queryH, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.singleton_append, Nat.add_zero, wotsChainF, List.map_map]
    apply congrArg (List.cons _)
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    rw [show start + 1 + i = start + i.succ by omega, wotsChainF]

private theorem queryTrace_chain (h : Hash) (sk : SecretKey) (s : LayerSig) (l : Fin 5)
    (tree : BitVec 64) (leaf : Nat) (child : Node) (c : Fin 22) :
    let d := layerDigest h l tree leaf s.ctr child
    let i := extractDigit d.1 d.2 c
    queryTrace h (wotsChainM l.val leaf c.val tree (s.wots c) i (digitMax c - i)) =
      (chainPairs h sk s l tree leaf child c).map Prod.fst := by
  simp only [chainPairs, queryTrace_wots, List.map_map, Function.comp_def]

private theorem queryTrace_layerVerify (h : Hash) (sk : SecretKey) (s : Sig) (l : Fin 5)
    (tree : BitVec 64) (child : Node)
    (valid : let d := layerDigest h l (tree >>> 8) (tree &&& 255#64).toNat (s.layers l).ctr child
      digitSum d.1 d.2 = TARGET_SUM) :
    let t := tree >>> 8
    let leaf := (tree &&& 255#64).toNat
    queryTrace h (layerVerify s l tree child) =
      reqWotsGrind l.val leaf (s.layers l).ctr.toNat t child ::
        (layerPairs h sk (s.layers l) l t leaf child).map Prod.fst := by
  let t := tree >>> 8
  let leaf := (tree &&& 255#64).toNat
  let sig := s.layers l
  let d := layerDigest h l t leaf sig.ctr child
  let f := fun c : Fin 22 =>
    let dc := extractDigit d.1 d.2 c
    wotsChainM l.val leaf c.val t (sig.wots c) dc (digitMax c - dc)
  have he : evalWithAnswerFn h (gather 22 f) =
      layerEnds h sig l t leaf child := by
    simp only [eval_gather, f, eval_wotsChainM, d]
    rfl
  have hc (c : Fin 22) : queryTrace h (f c) =
      (chainPairs h sk sig l t leaf child c).map Prod.fst :=
    queryTrace_chain h sk sig l t leaf child c
  simp only [layerVerify, queryTrace_bind, queryTrace_queryH, eval_queryH, List.singleton_append]
  change _ :: queryTrace h (if digitSum d.1 d.2 = TARGET_SUM then _ else _) = _
  rw [if_pos valid]
  simp only [queryTrace_bind, queryTrace_queryH, eval_queryH, queryTrace_pure, List.append_nil]
  change _ :: (queryTrace h (gather 22 f) ++ _) = _
  rw [queryTrace_gather]
  simp only [hc, layerPairs, List.map_append, List.map_flatMap, List.map_singleton,
    List.singleton_append]
  simp only [f, d, layerDigest, sig, t, leaf] at he
  rw [he]
  rw [queryTrace_climbM h (fun level pos p => reqXmssNode l.val level pos t p.1 p.2)
    (wotsLeafPkF h sk l.val t) leaf _ 8 sig.auth]
  conv_rhs => rw [List.append_assoc]
  rfl

attribute [local irreducible] layerVerify layersVerify

private theorem queryTrace_layersVerify (h : Hash) (sk : SecretKey) (s : Sig) (tree : BitVec 64)
    (roots : Nat → Node) (path : VerifyPath h s tree roots) :
    queryTrace h (layersVerify s (List.finRange 5) tree (roots 0)) =
      (List.finRange 5).flatMap (fun l =>
        let t := treeAt tree (l.val + 1)
        let leaf := leafAt tree l.val
        let child := roots l.val
        reqWotsGrind l.val leaf (s.layers l).ctr.toNat t child ::
          (layerPairs h sk (s.layers l) l t leaf child).map Prod.fst) := by
  let layerQs := fun l : Fin 5 =>
    let t := treeAt tree (l.val + 1)
    let leaf := leafAt tree l.val
    let child := roots l.val
    reqWotsGrind l.val leaf (s.layers l).ctr.toNat t child ::
      (layerPairs h sk (s.layers l) l t leaf child).map Prod.fst
  have one (l : Fin 5) (rest : List (Fin 5)) :
      queryTrace h (layersVerify s (l :: rest) (treeAt tree l.val) (roots l.val)) =
        layerQs l ++ queryTrace h (layersVerify s rest (treeAt tree (l.val + 1)) (roots (l.val + 1))) := by
    rw [layersVerify, queryTrace_bind, eval_layerVerify, path l]
    let d := layerDigest h l (treeAt tree l.val >>> 8) (leafAt tree l.val)
      (s.layers l).ctr (roots l.val)
    have hv : digitSum d.1 d.2 = TARGET_SUM := by
      have hs := path l
      by_contra bad
      simp only [d, layerDigest, leafAt] at bad
      simp only [verifyLayerStepF, if_neg bad, reduceCtorEq] at hs
    rw [queryTrace_layerVerify h sk s l _ _ hv]
    simp only [layerQs, leafAt, treeAt_succ]
  have he : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  have h0 : treeAt tree 0 = tree := by simp [treeAt]
  change queryTrace h (layersVerify s (List.finRange 5) tree (roots 0)) =
    (List.finRange 5).flatMap layerQs
  conv_lhs => rw [← h0]
  rw [he]
  erw [one 0 [1, 2, 3, 4], one 1 [2, 3, 4], one 2 [3, 4], one 3 [4], one 4 []]
  simp only [layersVerify, queryTrace_pure, List.flatMap_cons, List.flatMap_nil]

theorem queryTrace_verifyOracle (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey)
    (s : Sig) (roots : Nat → Node)
    (hpow : powField (h (reqHMsg s.rand msg)) = 0#16)
    (start : let d := parseDigest (h (reqHMsg s.rand msg))
      roots 0 = loNode (h (reqForsCompress d.1 (forsRoots h d.1 d.2 s))))
    (path : VerifyPath h s (parseDigest (h (reqHMsg s.rand msg))).1 roots) :
    queryTrace h (verifyOracle msg pk s) = verificationQueries h sk msg s roots := by
  have finish (r : Option Node) : queryTrace h (match r with
      | some root => pure (decide (root = unpackNode pk))
      | _ => pure false) = [] := by
    cases r <;> rfl
  simp only [verifyOracle, queryTrace_bind, queryTrace_queryH, eval_queryH, hpow, ne_eq,
    not_true_eq_false, if_false, eval_forsVerify, queryTrace_forsVerify h sk, finish,
    List.append_nil, List.singleton_append, verificationQueries]
  rw [← start, queryTrace_layersVerify h sk _ _ _ path]

end VerificationTrace

end Verification

/-- Shared serialization of the payload at one public address. This
depends on the header and tree word only. -/
private structure Layout where
  arity : Nat
  parent : Fin arity → Address
  serialize : (Fin arity → Node) → Query

private def publicLayout (hdr tree : BitVec 64) : Option Layout :=
  if hdr.toNat % 4 ≠ 0 then none else
    let a := (hdr.extractLsb' 8 8).toNat
    let b := (hdr.extractLsb' 16 8).toNat
    let c := (hdr.extractLsb' 24 8).toNat
    let d := (hdr.extractLsb' 32 16).toNat
    match (hdr.toNat / 4) % 64 with
    | 1 =>
      let parent := if d = 0 then secretAddress 0 a (16 * b + c / 2) tree (c % 2 == 1)
        else wotsAt a b c (d - 1) tree
      some ⟨1, fun _ => parent, fun xs => reqWotsChain a b c d tree (xs 0)⟩
    | 2 => some ⟨22, fun i => wotsAt a b i.val (digitMax i - 1) tree, reqWotsCompress a b tree⟩
    | 4 =>
      let parent (i : Nat) := if b = 1 then xmssLeafAt a i tree else xmssAt a (b - 1) i tree
      if b = 0 then none else
        some ⟨2, fun i => parent (2 * c + i.val), fun xs => reqXmssNode a b c tree (xs 0) (xs 1)⟩
    | 5 =>
      let i := (hdr.extractLsb' 16 16).toNat
      some ⟨1, fun _ => forsSecretAt a i tree, fun xs => reqForsLeaf a i tree (xs 0)⟩
    | 6 =>
      let i := (hdr.extractLsb' 24 16).toNat
      let parent (j : Nat) := if b = 1 then forsLeafAt a j tree else forsAt a (b - 1) j tree
      if b = 0 then none else
        some ⟨2, fun j => parent (2 * i + j.val), fun xs => reqForsNode a b i tree (xs 0) (xs 1)⟩
    | 7 => some ⟨8, fun i => forsAt i.val 16 0 tree, reqForsCompress tree⟩
    | _ => none

private def layoutDecode (q : Query) : Option (Frame Address) :=
  match publicLayout (word0Of q) (word q 1) with
  | none => none
  | some lay =>
    let claims (i : Fin lay.arity) := node q (2 + 2 * i.val)
    framed q (lay.serialize claims) ((List.finRange lay.arity).map fun i =>
      (lay.parent i, Spec.packNode (claims i)))

private theorem decodeFrame_layout (q : Query) : decodeFrame q = layoutDecode q := by
  simp only [decodeFrame, layoutDecode, publicLayout, tagOf, kindOf, slot]
  split
  · rfl
  · split <;> first | rfl | (split <;> rfl)

private theorem layoutDecode_some {q : Query} {frame : Frame Address}
    (read : layoutDecode q = some frame) :
    ∃ lay, publicLayout (word0Of q) (word q 1) = some lay ∧
      q = lay.serialize (fun i => node q (2 + 2 * i.val)) ∧
      frame = ⟨address (word0Of q) (word q 1),
        (List.finRange lay.arity).map (fun i => (lay.parent i, Spec.packNode (node q (2 + 2 * i.val))))⟩ := by
  unfold layoutDecode at read
  split at read
  · cases read
  · rename_i lay hl
    unfold framed at read
    dsimp only at read
    split at read
    · rename_i h
      exact ⟨lay, hl, h, (Option.some.inj read).symm⟩
    · cases read

private theorem address_injective {a b a' b' : BitVec 64} (eq : address a b = address a' b') :
    a = a' ∧ b = b' := by
  have ha := congrArg (fun x : Address => x.extractLsb' 0 64) eq
  have hb := congrArg (fun x : Address => x.extractLsb' 64 64) eq
  simp only [address, BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
    BitVec.extractLsb'_eq_self] at ha
  simp only [address, BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
    Nat.sub_self, BitVec.extractLsb'_eq_self] at hb
  exact ⟨ha, hb⟩

/-- At each ordinary public address there is at most one serialized
request whose entire payload consists of canonical labels. -/
theorem decodeFrame_unique (g : Table Address) (q r : Query) (f f' : Frame Address)
    (hq : decodeFrame q = some f) (hr : decodeFrame r = some f')
    (same : f.site = f'.site) (left : f.Matches g) (right : f'.Matches g) :
    q = r := by
  rw [decodeFrame_layout] at hq hr
  obtain ⟨ql, layoutQ, serializeQ, rfl⟩ := layoutDecode_some hq
  obtain ⟨rl, layoutR, serializeR, rfl⟩ := layoutDecode_some hr
  obtain ⟨header, tree⟩ := address_injective same
  rw [header, tree] at layoutQ
  have layoutEq := Option.some.inj (layoutQ.symm.trans layoutR)
  subst rl
  calc
    q = _ := serializeQ
    _ = _ := by
      congr 1
      funext i
      have hleft := left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have hright := right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have payload := congrArg Spec.unpackNode (hleft.symm.trans hright)
      simpa only [Spec.unpackNode_packNode] using payload
    _ = r := serializeR.symm

private def headerRank (hdr : BitVec 64) : Nat :=
  match (hdr.toNat / 4) % 64 with
  | 1 => 1 + (hdr.extractLsb' 32 16).toNat
  | 2 => 65537
  | 4 => 65537 + (hdr.extractLsb' 16 8).toNat
  | 5 => 1
  | 6 => 1 + (hdr.extractLsb' 16 8).toNat
  | 7 => 257
  | _ => 0

def labelRank (a : Address) : Nat := headerRank (a.extractLsb' 0 64)

private theorem labelRank_at (hdr tree : BitVec 64) :
    labelRank (address hdr tree) = headerRank hdr := by
  simp only [labelRank, address,
    BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64), BitVec.extractLsb'_eq_self]

private theorem hdr_fields (kind a b c d : Nat) (hk : kind < 64) :
    let hdr := w0Hdr 0 kind a b c d
    hdr.toNat / 4 % 64 = kind ∧ (hdr.extractLsb' 16 8).toNat = b % 256 ∧
      (hdr.extractLsb' 32 16).toNat = d % 65536 := by
  simp only [w0Hdr, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hk]
  omega

private theorem wots_rank (l leaf c j : Nat) (tree : BitVec 64) :
    labelRank (wotsAt l leaf c j tree) = 1 + j % 65536 := by
  obtain ⟨kind, _, step⟩ := hdr_fields 1 l leaf c j (by decide)
  rw [wotsAt, labelRank_at, headerRank, kind, step]
  rfl

private theorem xmss_leaf_rank (l leaf : Nat) (tree : BitVec 64) :
    labelRank (xmssLeafAt l leaf tree) = 65537 := by
  obtain ⟨kind, _, _⟩ := hdr_fields 2 l leaf 0 0 (by decide)
  rw [xmssLeafAt, labelRank_at, headerRank, kind]
  rfl

private theorem xmss_rank (l height i : Nat) (tree : BitVec 64) :
    labelRank (xmssAt l height i tree) = 65537 + height % 256 := by
  obtain ⟨kind, depth, _⟩ := hdr_fields 4 l height i 0 (by decide)
  rw [xmssAt, labelRank_at, headerRank, kind, depth]
  rfl

private theorem fors_leaf_rank (k i : Nat) (tree : BitVec 64) :
    labelRank (forsLeafAt k i tree) = 1 := by
  have kind : (w0ForsLeaf k i).toNat / 4 % 64 = 5 := by
    simp only [w0ForsLeaf, BitVec.toNat_ofNat]
    omega
  rw [forsLeafAt, labelRank_at, headerRank, kind]
  rfl

private theorem fors_rank (k height i : Nat) (tree : BitVec 64) :
    labelRank (forsAt k height i tree) = 1 + height % 256 := by
  have hf : (w0ForsNode k height i).toNat / 4 % 64 = 6 ∧
      ((w0ForsNode k height i).extractLsb' 16 8).toNat = height % 256 := by
    simp only [w0ForsNode, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [forsAt, labelRank_at, headerRank, hf.1, hf.2]
  rfl

private theorem secret_rank (kind l pair : Nat) (tree : BitVec 64) (high : Bool) :
    labelRank (secretAddress kind l pair tree high) = 0 := by
  have trim (w : BitVec 64) :
      ((w ||| (if high then (1#64 <<< 63) else 0#64)).extractLsb' 2 6) =
        w.extractLsb' 2 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lowZero : (9223372036854775808#64).getLsbD (2 + i) = false := by
      interval_cases i <;> decide
    cases high <;> simp [BitVec.getLsbD_or, hi, lowZero]
  have divEq (w : BitVec 64) : w.toNat / 4 % 64 = (w.extractLsb' 2 6).toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have zero : (w0PrfSecret kind l pair).toNat / 4 % 64 = 0 := by
    simp only [w0PrfSecret, BitVec.toNat_ofNat]
    omega
  rw [secretAddress, labelRank_at, headerRank, divEq, trim, ← divEq, zero]
  rfl

private theorem publicLayout_rank {hdr tree : BitVec 64} {lay : Layout}
    (hl : publicLayout hdr tree = some lay) (i : Fin lay.arity) :
    labelRank (lay.parent i) < labelRank (address hdr tree) := by
  rw [labelRank_at, headerRank]
  simp only [publicLayout] at hl
  split at hl
  · cases hl
  · split at hl
    ·
      cases hl
      dsimp only
      split
      · rw [secret_rank]
        omega
      · rw [wots_rank, Nat.mod_eq_of_lt]
        · omega
        · have := (hdr.extractLsb' 32 16).isLt
          omega
    ·
      cases hl
      dsimp only
      rw [wots_rank]
      have := Nat.mod_lt (digitMax i - 1) (by decide : 0 < 65536)
      omega
    ·
      split at hl
      · cases hl
      · rename_i positive
        cases hl
        dsimp only
        split
        · rw [xmss_leaf_rank]
          omega
        · rw [xmss_rank, Nat.mod_eq_of_lt]
          · omega
          · have := (hdr.extractLsb' 16 8).isLt
            omega
    ·
      cases hl
      simp [forsSecretAt, secret_rank]
    ·
      split at hl
      · cases hl
      · rename_i positive
        cases hl
        dsimp only
        split
        · rw [fors_leaf_rank]
          omega
        · rw [fors_rank, Nat.mod_eq_of_lt]
          · omega
          · have := (hdr.extractLsb' 16 8).isLt
            omega
    ·
      cases hl
      dsimp only
      rw [fors_rank]
      decide
    · cases hl

theorem decodeFrame_rank (q : Query) (frame : Frame Address) (hf : decodeFrame q = some frame)
    (p : Address × BitVec 128) (mem : p ∈ frame.inputs) :
    labelRank p.1 < labelRank frame.site := by
  rw [decodeFrame_layout] at hf
  obtain ⟨lay, hl, _, rfl⟩ := layoutDecode_some hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact publicLayout_rank hl i

private theorem publicLayout_bounded {hdr tree : BitVec 64} {layout : Layout}
    (hl : publicLayout hdr tree = some layout) (xs : Fin layout.arity → Node) :
    (layout.serialize xs).1 < 6 := by
  simp only [publicLayout] at hl
  split at hl
  · cases hl
  · split at hl
    · cases hl
      exact (by decide : (0 : Nat) < 6)
    · cases hl
      exact (by decide : (5 : Nat) < 6)
    · split at hl <;> cases hl
      exact (by decide : (0 : Nat) < 6)
    · cases hl
      exact (by decide : (0 : Nat) < 6)
    · split at hl <;> cases hl
      exact (by decide : (0 : Nat) < 6)
    · cases hl
      exact (by decide : (2 : Nat) < 6)
    · cases hl

theorem decodeFrame_bounded (q : Query) (frame : Frame Address) (hr : decodeFrame q = some frame) :
    q.1 < 6 := by
  rw [decodeFrame_layout] at hr
  obtain ⟨layout, hl, hs, _⟩ := layoutDecode_some hr
  exact hs.symm ▸ publicLayout_bounded hl _

theorem decodeFrame_domain {q : Query} {frame : Frame Address}
    (hit : decodeFrame q = some frame) :
    tagOf q = 0 ∧ kindOf q ≠ 3 ∧ frame.site.extractLsb' 0 2 = 0#2 := by
  have ht : tagOf q = 0 := by
    by_contra ht
    simp only [decodeFrame, if_pos ht] at hit
    cases hit
  have hk : kindOf q ≠ 3 := by
    intro hk
    simp only [decodeFrame, ht, ne_eq, not_true_eq_false, if_false, hk] at hit
    cases hit
  rw [decodeFrame_layout] at hit
  obtain ⟨layout, _, _, eq⟩ := layoutDecode_some hit
  rw [eq]
  refine ⟨ht, hk, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simpa only [address, BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 64),
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, tagOf, show (0#2).toNat = 0 by decide] using ht


def grindAddress (p : GrindPosition) : Address :=
  grindPosition p.1.val p.2.1.val p.2.2

theorem grindAddress_injective : Function.Injective grindAddress := by
  intro a b same
  obtain ⟨header, tree⟩ := address_injective same
  have val := congrArg BitVec.toNat header
  simp only [w0Hdr, BitVec.toNat_ofNat] at val
  have al := a.1.isLt
  have bl := b.1.isLt
  have af := a.2.1.isLt
  have bf := b.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) tree)

end V1Frames

end ShrincsGolfCandidate.V1.SecBlindGame

namespace ShrincsGolfCandidate.V1.SecBlindMemo

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BlindCore (Blind Table Record)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {D : Type} [DecidableEq D]

abbrev ResidualCache := QueryCache HashSpec
abbrev MonitorState (D : Type) := Record D × Bool

/-- Each residual output test reads the same random oracle as an ordinary
    residual lookup. The private circuit operations are interpreted locally. -/
def worldMonitor (g : Table D) : QueryImpl (Blind D) (StateT (MonitorState D) (OracleComp World))
  | .inl (.inl w) => fun s => (fun x => (x, s)) <$> World.query w
  | .inl (.inr (.inl d)) => fun s => pure (g d, Function.update s.1 d (some (g d)), s.2)
  | .inl (.inr (.inr (d, x))) => fun s =>
    pure ((), s.1, s.2 || ((s.1 d).isNone && decide (g d = x)))
  | .inr (q, target) => fun s =>
    (fun y : BitVec 256 => (y, s.1, s.2 || decide (y.extractLsb' 0 128 = target.elim g id))) <$>
      World.query (.inr q)

omit [DecidableEq D] in
/-- Each residual read uses an unassigned cache entry, and the final
    cache and output satisfy the supplied postcondition. -/
def Tracks {α : Type} (p : OracleComp (Blind D) α) (post : α → ResidualCache → Prop) :
    ResidualCache → Prop :=
  OracleComp.construct post (fun q _ k c =>
    match q with
    | .inl (.inl (.inr r)) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
    | .inr (r, _) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
    | .inl (.inl (.inl _)) => ∀ x, k x c
    | .inl (.inr _) => ∀ x, k x c) p

omit [DecidableEq D] in
abbrev FreshReads {α : Type} (p : OracleComp (Blind D) α) : ResidualCache → Prop :=
  Tracks p (fun _ _ => True)

omit [DecidableEq D] in
theorem tracks_bind {α β : Type} (p : OracleComp (Blind D) α) (k : α → OracleComp (Blind D) β)
    (post : β → ResidualCache → Prop) (c : ResidualCache) :
    Tracks (p >>= k) post c ↔ Tracks p (fun a c' => Tracks (k a) post c') c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp only [pure_bind, Tracks, construct_pure]
  | query_bind q tail ih =>
    simp only [bind_assoc, Tracks, construct_query_bind]
    let after (a : α) (c' : ResidualCache) := Tracks (k a) post c'
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        change (∀ x, Tracks (tail x >>= k) post c) ↔ ∀ x, Tracks (tail x) after c
        simp only [ih, after]
      | inr r =>
        change (c r = none ∧ ∀ x, Tracks (tail x >>= k) post (c.cacheQuery r x)) ↔
          c r = none ∧ ∀ x, Tracks (tail x) after (c.cacheQuery r x)
        simp only [ih, after]
    · change (∀ x, Tracks (tail x >>= k) post c) ↔ ∀ x, Tracks (tail x) after c
      simp only [ih, after]
    · obtain ⟨r, target⟩ := test
      change (c r = none ∧ ∀ x, Tracks (tail x >>= k) post (c.cacheQuery r x)) ↔
        c r = none ∧ ∀ x, Tracks (tail x) after (c.cacheQuery r x)
      simp only [ih, after]

omit [DecidableEq D] in
theorem tracks_pure {α : Type} (a : α) (post : α → ResidualCache → Prop) (c : ResidualCache) :
    Tracks (pure a : OracleComp (Blind D) α) post c ↔ post a c := by
  simp only [Tracks, construct_pure]

omit [DecidableEq D] in
theorem tracks_mono {α : Type} (p : OracleComp (Blind D) α) (post post' : α → ResidualCache → Prop)
    (c : ResidualCache) (imp : ∀ a c', post a c' → post' a c') (h : Tracks p post c) :
    Tracks p post' c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => exact (tracks_pure a post' c).mpr (imp _ _ ((tracks_pure a post c).mp h))
  | query_bind q tail ih =>
    simp only [Tracks, construct_query_bind] at h ⊢
    rcases q with (w | access) | test
    · cases w with
      | inl n => exact fun x => ih x c (h x)
      | inr r => exact ⟨h.1, fun x => ih x _ (h.2 x)⟩
    · exact fun x => ih x c (h x)
    · obtain ⟨r, target⟩ := test
      exact ⟨h.1, fun x => ih x _ (h.2 x)⟩

/-- The state used by the blind program remembers every cached residual query. -/
def Remembers (c recorded : ResidualCache) : Prop :=
  ∀ q, recorded q = none → c q = none

theorem remembers_update {c d : ResidualCache} (h : Remembers c d) (q : Query) (y : BitVec 256) :
    Remembers (c.cacheQuery q y) (d.cacheQuery q y) := by
  intro r empty
  by_cases eq : r = q
  · subst r
    rw [QueryCache.cacheQuery_self] at empty
    contradiction
  · rw [QueryCache.cacheQuery_of_ne _ _ eq] at empty ⊢
    exact h r empty

omit [DecidableEq D] in
private theorem residual_tracks (q : Query) (target : Option D) (s : SecBlindGame.State D)
    (c : ResidualCache) (h : Remembers c s.cache) (fresh : s.cache q = none) :
    Tracks (SecBlindGame.readResidual q target s) (fun x c' => Remembers c' x.2.cache) c := by
  cases target <;> simp only [SecBlindGame.readResidual, SecBlindGame.raw, BlindCore.test,
    Tracks, construct_query_bind, construct_pure]
  all_goals exact ⟨h q fresh, fun y => remembers_update h q y⟩

/-- The circuit's residual cache is sufficient to replay its reads against
    a memoized residual oracle. -/
theorem request_tracks (decode : Query → Option (SecBlindGame.Frame D)) (hi : Table D) (q : Query)
    (s : SecBlindGame.State D) (c : ResidualCache) (h : Remembers c s.cache) :
    Tracks (SecBlindGame.request decode hi q s) (fun x c' => Remembers c' x.2.cache) c := by
  cases hit : s.cache q with
  | some y =>
    simp only [SecBlindGame.request, hit, tracks_pure]
    exact h
  | none =>
    cases decoded : decode q with
    | none => simpa only [SecBlindGame.request, hit, decoded] using residual_tracks q none s c h hit
    | some f =>
      cases inspection : SecBlindGame.inspect s.seen f.inputs with
      | known =>
        simp only [SecBlindGame.request, hit, decoded, inspection, SecBlindGame.disclose,
          Tracks, construct_query_bind, construct_pure]
        exact fun _ => h
      | different =>
        simpa only [SecBlindGame.request, hit, decoded, inspection] using residual_tracks q (some f.site) s c h hit
      | guess d x =>
        simp only [SecBlindGame.request, hit, decoded, inspection]
        apply (tracks_bind _ _ _ _).mpr
        change ∀ _ : Unit, Tracks (SecBlindGame.readResidual q (some f.site) s)
          (fun y c' => Remembers c' y.2.cache) c
        exact fun _ => residual_tracks q (some f.site) s c h hit

theorem remembers_store {c d : ResidualCache} (h : Remembers c d) (q : Query) (y : BitVec 256) :
    Remembers c (d.cacheQuery q y) := by
  intro r empty
  by_cases eq : r = q
  · subst r
    rw [QueryCache.cacheQuery_self] at empty
    contradiction
  · rw [QueryCache.cacheQuery_of_ne _ _ eq] at empty
    exact h r empty

open SecBlindGame (Address GrindInput)

theorem grind_tracks (table : Address → BlindCore.GrindPrefix) (q : Query) (input : GrindInput)
    (s : SecBlindGame.State Address) (c : ResidualCache) (h : Remembers c s.cache) :
    Tracks (SecBlindGame.grindRequest table q input s) (fun y c' =>
      Remembers c' (if s.seen input.child = some input.payload ∧ input.ctr.toNat ≤ (table input.position).last.toNat
        then s.cache else s.cache.cacheQuery q y)) c := by
  simp only [SecBlindGame.grindRequest]
  cases hc : s.cache q with
  | some y =>
    simp only [BlindCore.grindQuery, tracks_pure]
    split
    · exact h
    · exact remembers_store h _ _
  | none =>
    cases seen : s.seen input.child with
    | none =>
      simp only [BlindCore.grindQuery, seen, reduceCtorEq, false_and, if_false, tracks_bind]
      change ∀ _ : Unit, c q = none ∧ ∀ y, Remembers (c.cacheQuery q y) (s.cache.cacheQuery q y)
      exact fun _ => ⟨h q hc, fun y => remembers_update h q y⟩
    | some value =>
      by_cases good : input.payload = value ∧ input.ctr.toNat ≤ (table input.position).last.toNat
      · simp only [BlindCore.grindQuery, seen, good]
        exact h
      · simp only [BlindCore.grindQuery, seen, good, if_false, Option.some.injEq]
        have hn : ¬ (value = input.payload ∧ input.ctr.toNat ≤ (table input.position).last.toNat) :=
          fun he => good ⟨he.1.symm, he.2⟩
        simp only [hn, if_false]
        exact ⟨h q hc, fun y => remembers_update h q y⟩

theorem receipt_tracks {α : Type} (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : SecBlindGame.State Address) (c : ResidualCache) :
    Tracks ((simulateQ SecBlindGame.receiptOracle p).run s) (fun x c' => x.2.cache = s.cache ∧ c' = c) c := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, tracks_pure, and_self]
  | query_bind q tail ih =>
    rw [run_simulateQ_query_bind, tracks_bind]
    simp only [SecBlindGame.receiptOracle, StateT.run, SecBlindGame.disclose, Tracks,
      construct_query_bind, construct_pure]
    intro x
    exact ih x {s with seen := Function.update s.seen q (some x)}

theorem fixed {α : Type} (g : Table D) (residual : Hash) (p : OracleComp (Blind D) α)
    (s : MonitorState D) :
    simulateQ (SecTransfer.fixed residual) ((simulateQ (worldMonitor g) p).run s) =
      (simulateQ (BlindCore.fixedMonitor g residual) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind]
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
          BlindCore.fixedMonitor, BlindCore.records, BlindCore.observe, bind_map_left]
        apply bind_congr
        intro x
        exact ih x s
      | inr r =>
        simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
          BlindCore.fixedMonitor, map_pure, pure_bind]
        exact ih _ _
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
        exact ih _ _
      | inr pair =>
        obtain ⟨d, value⟩ := pair
        simp only [worldMonitor, StateT.run, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
        exact ih _ _
    · obtain ⟨r, target⟩ := test
      simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
        BlindCore.fixedMonitor, map_pure, pure_bind]
      exact ih _ _

private theorem shared_bind {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β)
    (c : ResidualCache) :
    (simulateQ SecTransfer.shared (p >>= k)).run' c =
      (simulateQ SecTransfer.shared p).run c >>= fun x =>
        (simulateQ SecTransfer.shared (k x.1)).run' x.2 := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

private theorem shared_map {α : Type} {q : World.Domain} (f : World.Range q → α) (c : ResidualCache) :
    (simulateQ SecTransfer.shared (f <$> World.query q : OracleComp World α)).run c =
      (fun x => (f x.1, x.2)) <$> (SecTransfer.shared q).run c := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]

/-- Memoizing the residual oracle leaves the blind law unchanged when its own
    cache already prevents repeated residual reads. -/
theorem shared {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (c : ResidualCache) (fresh : FreshReads p c) :
    (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) p).run s)).run' c =
      (simulateQ (BlindCore.monitor g) p).run s := by
  induction p using OracleComp.inductionOn generalizing s c with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, StateT.run'_eq, map_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, shared_bind]
    simp only [FreshReads, Tracks, construct_query_bind] at fresh
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        simp only [worldMonitor, StateT.run, BlindCore.monitor, BlindCore.records,
          BlindCore.observe, bind_map_left]
        change (((fun x => (x, c)) <$> query (spec := unifSpec) n) >>= fun x =>
          (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) (k x.1)).run s)).run' x.2) = _
        rw [bind_map_left]
        exact bind_congr (fun x => ih x s c (fresh x))
      | inr r =>
        have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inl (.inl (.inr r)))).run s)).run c =
            (fun x : BitVec 256 × ResidualCache => ((x.1, s), x.2)) <$> (HashSpec.randomOracle r).run c :=
          shared_map (q := .inr r) (fun x => (x, s)) c
        rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
        simp only [BlindCore.monitor, BlindCore.records, BlindCore.observe, StateT.run,
          bind_map_left, bind_assoc, pure_bind]
        exact bind_congr (fun x => ih x s _ (fresh.2 x))
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, pure_bind,
          BlindCore.monitor, BlindCore.records]
        exact ih (g d) _ c (fresh (g d))
      | inr pair =>
        obtain ⟨d, value⟩ := pair
        simp only [worldMonitor, StateT.run, simulateQ_pure, pure_bind,
          BlindCore.monitor, BlindCore.records]
        exact ih () _ c (fresh ())
    · obtain ⟨r, target⟩ := test
      let next (x : BitVec 256) : MonitorState D := (s.1, s.2 || decide (x.extractLsb' 0 128 = target.elim g id))
      have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inr (r, target))).run s)).run c =
          (fun x : BitVec 256 × ResidualCache => ((x.1, next x.1), x.2)) <$> (HashSpec.randomOracle r).run c :=
        shared_map (q := .inr r) (fun x => (x, next x)) c
      rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
      simp only [BlindCore.monitor, StateT.run, bind_map_left, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x (next x) _ (fresh.2 x))

/-- The probability law of a fresh residual execution can be evaluated
    with one fixed table covering every possible residual query. -/
theorem eager {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (fresh : FreshReads p ∅)
    (queries : Finset Query) (covers : SecTransfer.footprint ((simulateQ (worldMonitor g) p).run s) ⊆ queries) :
    𝒮[(simulateQ (BlindCore.monitor g) p).run s] =
      𝒮[($ᵗ (queries → BitVec 256)) >>= fun draws =>
        (simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend queries ∅ draws)) p).run s] := by
  rw [← shared g p s ∅ fresh, SecTransfer.shared_eager _ queries covers ∅]
  exact evalSPMF_bind_congr' _ fun draws => congrArg (fun m => 𝒮[m]) (fixed g _ p s)

end ShrincsGolfCandidate.V1.SecBlindMemo
