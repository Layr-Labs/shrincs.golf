/-
GAME stream, hops H6 / H7 of `big/HOPS.md`, abstract over the scheme: the blind handler of a system of
planted sites (`Sec/BlindSystem`), charged call by call.

The honest structure is planted as a uniform table `g : Site → BitVec 256` (one full oracle answer
per site). The adversary has coins, hash calls, a disclosure oracle (one disclosure `d` shows the
129 kept bits of the labels of the sites `slots d` and adds `slots d` to the disclosed set `base`)
and a node-label oracle (the 128 kept bits of a node label, at any time).

The blind handler logs every hash call `q` and answers it as follows.
* Seen before (a stored residual answer): the stored answer, no probe.
* `S.addr q = none`, or the addressed site is a source: a fresh residual answer, stored.
* The addressed site `v` is a node-input site, or a step or tuple site whose parents are all
  readable (`readCompare`): read the parents' labels; if `q` is the honest input of `v` for these
  labels, answer the label of `v`; else a fresh answer, tested against the kept bits of the label of
  `v` (second preimage) and stored.
* `v` is a step site with a parent that is not readable: a SILENT guess (129 bits) that the value
  field of `q` for the first such parent is its hidden label; then a tested fresh answer, stored.
  (Under `S.Laws` a step site has one parent: `siteStep_step`.)
* `v` is a tuple site with at least two parents that are not readable: a SILENT pair guess
  (2 x 129 bits) on the first two of them; then a tested fresh answer, stored. With exactly one such
  parent: no guess, a tested fresh answer, stored.
A guess returns nothing and a tested answer is fresh: the handler learns labels by reading only.

Results.
* `sites_charged`: for every `rate` that gives a query addressed to a site `v` at least `fee S v`
  (step: `2^-129 + 2^-(width v)`; tuple: `2^-258 + 2^-(width v)`; node-input: `2^-(width v)`;
  source: 0), the probability that the silent flag is raised is at most the expected sum of `rate`
  over the adversary's hash calls. No law of the system is assumed.
* `hidden_unread`: under `S.Laws`, in every outcome a slot site whose label the handler has read is
  in the closure `Pub` of the final disclosed set.

What this file does NOT contain: the scheme instance; the comparison with the real planted oracle
(`Sec/BlindSitesSound`); the layer-digest and message-digest classes (ODIG, MDIG are not sites);
the lazy-oracle bridge (the residual answers here are fresh samples, `BlindRates.monitor`).
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSystem

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSites

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem

set_option backward.isDefEq.respectTransparency false

/-! ### Sequencing in the calculi of `Sec/BlindRates` -/

section Calculus

variable {D : Type}

/-- Sequencing of pathwise bounds: the costs add up. -/
theorem bounded_bind {β γ : Type} {g : Table D} {p : OracleComp (BlindSpec D) β}
    {f : β → OracleComp (BlindSpec D) γ} {r r' : ℝ≥0∞} {Mid : β → Prop} {Post : γ → Prop}
    (hp : Bounded g p r Mid) (hf : ∀ x, Mid x → Bounded g (f x) r' Post) :
    Bounded g (p >>= f) (r + r') Post := by
  intro c z hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  obtain ⟨h1, h2⟩ := hp c x hx
  obtain ⟨h3, h4⟩ := hf x.1 h2 x.2 z hz
  exact ⟨h3.trans ((add_le_add h1 le_rfl).trans_eq (add_assoc _ _ _)), h4⟩

/-- Sequencing of invariants of the monitored semantics. -/
theorem keeps_bind [DecidableEq D] {β γ : Type} {g : Table D} {p : OracleComp (BlindSpec D) β}
    {f : β → OracleComp (BlindSpec D) γ} {Pre : Record D × Bool → Prop}
    {Mid : β → Record D × Bool → Prop} {Post : γ → Record D × Bool → Prop}
    (hp : Keeps g p Pre Mid) (hf : ∀ x, Keeps g (f x) (Mid x) Post) :
    Keeps g (p >>= f) Pre Post := by
  intro st hst z hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  exact hf x.1 x.2 (hp st hst x hx) z hz

/-- An invariant holds from every stronger precondition. -/
theorem keeps_of_pre [DecidableEq D] {β : Type} {g : Table D} {p : OracleComp (BlindSpec D) β}
    {Pre Pre' : Record D × Bool → Prop} {Post : β → Record D × Bool → Prop}
    (h : Keeps g p Pre Post) (hpre : ∀ st, Pre' st → Pre st) : Keeps g p Pre' Post :=
  fun st hst => h st (hpre st hst)

/-! ### Reading a list of labels -/

/-- Read the labels of a list of sites, in order, into a table (the table keeps its other
entries). -/
def readInto [DecidableEq D] : List D → Table D → OracleComp (BlindSpec D) (Table D)
  | [], t => pure t
  | u :: us, t => ask (.reveal u) >>= fun (a : BitVec 256) => readInto us (Function.update t u a)

/-- Reading labels costs nothing. -/
theorem readInto_bounded [DecidableEq D] (g : Table D) (us : List D) (t : Table D) :
    Bounded g (readInto us t) 0 (fun _ => True) := by
  induction us generalizing t with
  | nil => exact Bounded.pure g _ _ trivial
  | cons u us ih =>
    rw [readInto]
    exact Bounded.ask_le g (.reveal u) _ 0 (by simp [risk]) fun a => ih _

/-- Reading the labels of `us` keeps every condition on the record that each single read of a site
of `us` keeps. -/
theorem readInto_keeps [DecidableEq D] (g : Table D) (us : List D) (t : Table D)
    (I : Record D × Bool → Prop)
    (hI : ∀ u ∈ us, ∀ st y, I st → I (next g (.reveal u) st y)) :
    Keeps g (readInto us t) I (fun _ st => I st) := by
  induction us generalizing t with
  | nil => exact Keeps.pure g _ fun st h => h
  | cons u us ih =>
    rw [readInto]
    exact Keeps.ask_bind g (.reveal u) _ (fun _ => I)
      (fun st y h _ => hI u List.mem_cons_self st y h)
      fun a => ih _ fun u' hu' => hI u' (List.mem_cons_of_mem _ hu')

end Calculus

/-! ### The adversary's interface and the state of the blind game -/

/-- The adversary's oracles: coins and the hash (`World`); a disclosure oracle (the 129 kept bits of
the labels of the sites a disclosure shows, `none` elsewhere); a node-label oracle (the 128 kept
bits of a node label; `0` at a site that is not a node label). -/
abbrev AdvSpec (S : SiteSystem) (Disc : Type) :=
  World + ((Disc →ₒ (S.Site → Option (BitVec 129))) + (S.Site →ₒ BitVec 128))

/-- The state of the blind game. -/
structure State (S : SiteSystem) where
  /-- Residual answers given so far (the untested and the tested ones). -/
  cache : QueryCache HashSpec
  /-- The disclosed sites: the union of the sets shown by the disclosures so far. -/
  base : Finset S.Site
  /-- The adversary's hash calls, most recent first, repetitions included. -/
  probes : List Query

/-- Nothing asked, nothing disclosed. -/
def State.init (S : SiteSystem) : State S := ⟨∅, ∅, []⟩

/-- Store a residual answer. -/
def State.store {S : SiteSystem} (s : State S) (q : Query) (y : BitVec 256) : State S :=
  { s with cache := s.cache.cacheQuery q y }

/-- Blind programs over the sites of the system. -/
abbrev Prog (S : SiteSystem) := OracleComp (BlindSpec S.Site)

variable {S : SiteSystem} {Disc : Type}

/-! ### The blind handler -/

/-- An untested fresh residual answer, stored. -/
def rawStore (q : Query) (s : State S) : Prog S (BitVec 256 × State S) :=
  ask (.raw q) >>= fun (y : BitVec 256) => pure (y, s.store q y)

/-- A fresh residual answer, tested against the kept bits of the label of `v`, stored. -/
def testStore (S : SiteSystem) (q : Query) (v : S.Site) (s : State S) :
    Prog S (BitVec 256 × State S) :=
  ask (.test q v (S.width v)) >>= fun (y : BitVec 256) => pure (y, s.store q y)

/-- Read the labels of the parents of `v`. If `q` is the honest input of `v` for these labels, read
and answer the label of `v` (nothing is stored); else a tested fresh answer, stored. -/
def readCompare (S : SiteSystem) (q : Query) (v : S.Site) (s : State S) :
    Prog S (BitVec 256 × State S) :=
  readInto (S.parents v) (fun _ => 0) >>= fun t =>
    if q = S.wire v t then ask (.reveal v) >>= fun (y : BitVec 256) => pure (y, s)
    else testStore S q v s

/-- A hash call addressed to the site `v`, not answered from the cache.
* Source: an untested fresh answer (no query addresses a source under `S.Laws`).
* Node-input site: `readCompare`, always.
* Step site: `readCompare` if every parent is readable; else a silent 129-bit guess on the first
  parent that is not readable (under `S.Laws` a step site has one parent), then a tested fresh
  answer.
* Tuple site: `readCompare` if every parent is readable; else a silent pair guess on the first two
  parents that are not readable if there are two, no guess if there is one; then a tested fresh
  answer. -/
noncomputable def siteStep (S : SiteSystem) (q : Query) (v : S.Site) (s : State S) :
    Prog S (BitVec 256 × State S) :=
  match S.kind v with
  | .source => rawStore q s
  | .node => readCompare S q v s
  | .step =>
    match hiddenParents S s.base v with
    | [] => readCompare S q v s
    | u :: _ => ask (.guess u .w129 (S.field q u)) >>= fun _ => testStore S q v s
  | .tuple =>
    match hiddenParents S s.base v with
    | [] => readCompare S q v s
    | [_] => testStore S q v s
    | u₁ :: u₂ :: _ =>
        ask (.guess2 u₁ u₂ .w129 (S.field q u₁) (S.field q u₂)) >>= fun _ => testStore S q v s

/-- Under the laws a step site has one parent `u`, and `siteStep` at it is `readCompare` if `u` is
readable, the silent 129-bit guess on `u` followed by a tested fresh answer if it is not. -/
theorem siteStep_step (hS : S.Laws) (q : Query) {v : S.Site} (s : State S)
    (hk : S.kind v = .step) :
    ∃ u, S.parents v = [u] ∧
      (Readable S s.base u → siteStep S q v s = readCompare S q v s) ∧
      (¬ Readable S s.base u → siteStep S q v s =
        ask (.guess u .w129 (S.field q u)) >>= fun _ => testStore S q v s) := by
  obtain ⟨u, hu, _⟩ := hS.step_parent v hk
  refine ⟨u, hu, fun hr => ?_, fun hr => ?_⟩
  · have hh : hiddenParents S s.base v = [] :=
      hiddenParents_eq_nil.mpr (by rw [hu]; simpa using hr)
    simp only [siteStep, hk, hh]
  · have hh : hiddenParents S s.base v = [u] := by
      unfold hiddenParents
      rw [hu]
      simp [hr]
    simp only [siteStep, hk, hh]

/-- One hash call (not yet logged): the stored answer if there is one; an untested fresh answer if
the query addresses no site; else `siteStep`. -/
noncomputable def hashStep (S : SiteSystem) (q : Query) (s : State S) :
    Prog S (BitVec 256 × State S) :=
  match s.cache q with
  | some y => pure (y, s)
  | none =>
    match S.addr q with
    | none => rawStore q s
    | some v => siteStep S q v s

/-- One disclosure: read the labels of the sites it shows, return their 129 kept bits, add the
sites to the disclosed set. -/
noncomputable def disclose (S : SiteSystem) (slots : Disc → Finset S.Site) (d : Disc)
    (s : State S) : Prog S ((S.Site → Option (BitVec 129)) × State S) :=
  readInto (slots d).toList (fun _ => 0) >>= fun t =>
    pure (fun u => if u ∈ slots d then some (low .w129 (t u)) else none,
      { s with base := s.base ∪ slots d })

/-- One node-label read: the 128 kept bits of a node label; `0`, with no read, at a site that is
not a node label. -/
def nodeRead (S : SiteSystem) (v : S.Site) (s : State S) : Prog S (BitVec 128 × State S) :=
  if S.width v = .w128 then
    ask (.reveal v) >>= fun (a : BitVec 256) => pure (low .w128 a, s)
  else pure ((0 : BitVec 128), s)

/-- The blind handler: coins are forwarded, a hash call is logged and answered by `hashStep`, a
disclosure by `disclose`, a node-label read by `nodeRead`. -/
noncomputable def handler (S : SiteSystem) (slots : Disc → Finset S.Site) :
    QueryImpl (AdvSpec S Disc) (StateT (State S) (Prog S))
  | .inl (.inl n) => fun s => ask (.coin n) >>= fun y => pure (y, s)
  | .inl (.inr q) => fun s => hashStep S q { s with probes := q :: s.probes }
  | .inr (.inl d) => fun s => disclose S slots d s
  | .inr (.inr v) => fun s => nodeRead S v s

/-- The blind game as a program over the probe interface. -/
noncomputable def run (S : SiteSystem) (slots : Disc → Finset S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) : Prog S (α × State S) :=
  (simulateQ (handler S slots) a).run (State.init S)

/-- The law of the blind game: a uniform planted table, the monitored run from the empty record.
An outcome is the adversary's result, the final state (with the probes) and the record of read
labels with the silent flag. -/
noncomputable def law (S : SiteSystem) (slots : Disc → Finset S.Site)
    [SampleableType (Table S.Site)] {α : Type} (a : OracleComp (AdvSpec S Disc) α) :
    ProbComp ((α × State S) × (Record S.Site × Bool)) :=
  ($ᵗ Table S.Site) >>= fun g =>
    (simulateQ (monitor g) (run S slots a)).run (fun _ => none, false)

/-! ### Each step pays for its probes -/

/-- What a hash call addressed to a site may cost. Step site: a 129-bit guess and a test on the
kept bits of the site's label. Tuple site: a pair guess (2 x 129 bits) and a test. Node-input site:
a test. Source: nothing. -/
noncomputable def fee (S : SiteSystem) (v : S.Site) : ℝ≥0∞ :=
  match S.kind v with
  | .step => ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ (S.width v).bits)⁻¹
  | .tuple => ((2 : ℝ≥0∞) ^ 258)⁻¹ + ((2 : ℝ≥0∞) ^ (S.width v).bits)⁻¹
  | .node => ((2 : ℝ≥0∞) ^ (S.width v).bits)⁻¹
  | .source => 0

/-- What a hash call may cost: the fee of the site it addresses, nothing if it addresses none. -/
noncomputable def callFee (S : SiteSystem) (q : Query) : ℝ≥0∞ :=
  match S.addr q with
  | some v => fee S v
  | none => 0

/-- The hash calls a query of the adversary adds to the log. -/
def newProbes : (AdvSpec S Disc).Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

theorem rawStore_bounded (g : Table S.Site) (q : Query) (s : State S) :
    Bounded g (rawStore q s) 0 (fun r => r.2.probes = s.probes) := by
  unfold rawStore
  refine Bounded.ask_le g (.raw q) _ 0 (by simp [risk]) fun y => ?_
  exact Bounded.pure g _ _ rfl

theorem testStore_bounded (g : Table S.Site) (q : Query) (v : S.Site) (s : State S) :
    Bounded g (testStore S q v s) ((2 : ℝ≥0∞) ^ (S.width v).bits)⁻¹
      (fun r => r.2.probes = s.probes) := by
  unfold testStore
  refine Bounded.ask_le g (.test q v (S.width v)) _ 0 (by simp [risk]) fun y => ?_
  exact Bounded.pure g _ _ rfl

theorem readCompare_bounded (g : Table S.Site) (q : Query) (v : S.Site) (s : State S) :
    Bounded g (readCompare S q v s) ((2 : ℝ≥0∞) ^ (S.width v).bits)⁻¹
      (fun r => r.2.probes = s.probes) := by
  unfold readCompare
  refine (bounded_bind (r' := ((2 : ℝ≥0∞) ^ (S.width v).bits)⁻¹) (readInto_bounded g _ _)
    fun t _ => ?_).mono (zero_add _).le fun _ h => h
  by_cases heq : q = S.wire v t
  · rw [if_pos heq]
    refine Bounded.ask_le g (.reveal v) _ 0 (by simp [risk]) fun y => ?_
    exact Bounded.pure g _ _ rfl
  · rw [if_neg heq]
    exact testStore_bounded g q v s

/-- A hash call addressed to a site issues probes of total risk at most the fee of the site. -/
theorem siteStep_bounded (g : Table S.Site) (q : Query) (v : S.Site) (s : State S) :
    Bounded g (siteStep S q v s) (fee S v) (fun r => r.2.probes = s.probes) := by
  unfold siteStep fee
  cases hk : S.kind v with
  | source => exact rawStore_bounded g q s
  | node => exact readCompare_bounded g q v s
  | step =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil => exact (readCompare_bounded g q v s).mono le_add_self fun _ h => h
    | cons u rest =>
      dsimp only
      refine Bounded.ask_le g (.guess u .w129 (S.field q u)) _ _ ?_
        fun _ => testStore_bounded g q v s
      simp [risk, Width.bits]
  | tuple =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil => exact (readCompare_bounded g q v s).mono le_add_self fun _ h => h
    | cons u₁ rest =>
      cases rest with
      | nil => exact (testStore_bounded g q v s).mono le_add_self fun _ h => h
      | cons u₂ rest =>
        dsimp only
        refine Bounded.ask_le g (.guess2 u₁ u₂ .w129 (S.field q u₁) (S.field q u₂)) _ _ ?_
          fun _ => testStore_bounded g q v s
        simp [risk, Width.bits]

theorem hashStep_bounded (g : Table S.Site) (q : Query) (s : State S) :
    Bounded g (hashStep S q s) (callFee S q) (fun r => r.2.probes = s.probes) := by
  unfold hashStep callFee
  cases hc : s.cache q with
  | some y => exact Bounded.pure g _ _ rfl
  | none =>
    cases ha : S.addr q with
    | none => exact rawStore_bounded g q s
    | some v => exact siteStep_bounded g q v s

/-- One step of the handler: its probes cost at most the rate of the hash call it logs (nothing for
a coin, a disclosure or a node-label read), and the log grows by exactly that call. -/
theorem handler_bounded (slots : Disc → Finset S.Site) (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q)
    (g : Table S.Site) (t : (AdvSpec S Disc).Domain) (s : State S) :
    Bounded g ((handler S slots t).run s) ((newProbes t).map rate).sum
      (fun r => r.2.probes = newProbes t ++ s.probes) := by
  rcases t with (n | q) | (d | v)
  · show Bounded g (ask (.coin n) >>= fun y => pure (y, s)) _ _
    refine Bounded.ask_le g _ _ 0 ?_ fun y => ?_
    · simp [risk, newProbes]
    · exact Bounded.pure g _ _ rfl
  · show Bounded g (hashStep S q { s with probes := q :: s.probes }) _ _
    refine (hashStep_bounded g q _).mono ?_ ?_
    · simp only [newProbes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold callFee
      cases ha : S.addr q with
      | none => exact zero_le
      | some v => exact hrate q v ha
    · intro r hr
      simpa [newProbes] using hr
  · show Bounded g (disclose S slots d s) _ _
    unfold disclose
    refine (bounded_bind (r' := 0) (readInto_bounded g _ _) fun t _ => ?_).mono ?_ fun _ h => h
    · exact Bounded.pure g _ _ rfl
    · simp [newProbes]
  · show Bounded g (nodeRead S v s) _ _
    unfold nodeRead
    by_cases hw : S.width v = .w128
    · rw [if_pos hw]
      refine Bounded.ask_le g (.reveal v) _ 0 ?_ fun a => ?_
      · simp [risk, newProbes]
      · exact Bounded.pure g _ _ rfl
    · rw [if_neg hw]
      exact Bounded.pure g _ _ rfl

/-- On every path of the metered blind game the accumulated risk is at most the sum of the rates of
the hash calls logged on that path. -/
theorem run_paid (slots : Disc → Finset S.Site) (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q)
    (g : Table S.Site) {α : Type} (a : OracleComp (AdvSpec S Disc) α) (s : State S) (c : ℝ≥0∞) :
    ∀ z ∈ support ((simulateQ (meter g) ((simulateQ (handler S slots) a).run s)).run c),
      ∃ qs : List Query, z.1.2.probes = qs ++ s.probes ∧ z.2 ≤ c + (qs.map rate).sum := by
  induction a using OracleComp.inductionOn generalizing s c with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], rfl, by simp⟩
  | query_bind t k ih =>
    intro z hz
    rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨hcost, hpost⟩ := handler_bounded slots rate hrate g t s c v hv
    obtain ⟨qs, hqs, hle⟩ := ih v.1.1 v.1.2 v.2 z hz
    refine ⟨qs ++ newProbes t, ?_, ?_⟩
    · rw [hqs, hpost, List.append_assoc]
    · calc z.2 ≤ v.2 + (qs.map rate).sum := hle
        _ ≤ c + ((newProbes t).map rate).sum + (qs.map rate).sum := add_le_add hcost le_rfl
        _ = c + ((qs ++ newProbes t).map rate).sum := by
          rw [List.map_append, List.sum_append, add_assoc, add_comm ((qs.map rate).sum)]

/-! ### The charged bound -/

/-- **The blind game of a system of sites, charged call by call.** Let `rate` give every query
addressed to a site `v` at least `fee S v`. For every adversary (coins, hash calls, adaptive
disclosures and node-label reads), the probability that the blind game raises its silent flag is at
most the expected sum of `rate` over the adversary's hash calls. No law of the system is assumed. -/
theorem sites_charged (S : SiteSystem) (slots : Disc → Finset S.Site)
    [SampleableType (Table S.Site)] (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q)
    {α : Type} (a : OracleComp (AdvSpec S Disc) α) :
    Pr[fun z => z.2.2 = true | law S slots a] ≤
      expectedValue (law S slots a) (fun z => (z.1.2.probes.map rate).sum) := by
  refine (from_empty (run S slots a)).trans ?_
  unfold law
  rw [expectedValue_bind, expectedValue_bind]
  apply expectedValue_mono
  intro g
  calc expectedValue (billed g (run S slots a)) (fun z => z.2)
      ≤ expectedValue (billed g (run S slots a)) (fun z => (z.1.2.probes.map rate).sum) := by
        apply expectedValue_mono_of_support
        intro z hz
        obtain ⟨qs, hqs, hle⟩ := run_paid slots rate hrate g a (State.init S) 0 z hz
        have hq : z.1.2.probes = qs := by simpa [State.init] using hqs
        rw [hq]
        simpa using hle
    _ = expectedValue (Prod.fst <$> billed g (run S slots a))
          (fun x => (x.2.probes.map rate).sum) := by
        rw [expectedValue_map]
    _ = expectedValue (Prod.fst <$> (simulateQ (monitor g) (run S slots a)).run
          (fun _ => none, false)) (fun x => (x.2.probes.map rate).sum) := by
        rw [billed_value, monitor_value]
    _ = _ := by
        rw [expectedValue_map]

/-! ### The handler reads readable labels only

The silent guesses of `BlindRates.monitor` fire only on sites the program has not read. The lemmas
below show that every step of the handler keeps `Disciplined`: a slot label that has been read is
in the closure of the disclosed set. A parent that is not readable is a slot label outside the
closure (`BlindSystem.slot_of_mem_hiddenParents`), so it is unread and a guess on it is live. -/

/-- The closure discipline: every slot site whose label the program has read is in the closure of
the disclosed set. -/
def Disciplined (S : SiteSystem) (s : State S) (st : Record S.Site × Bool) : Prop :=
  ∀ u, S.width u = .w129 → st.1 u ≠ none → Pub S s.base u

/-- The discipline survives a growth of the disclosed set. -/
theorem Disciplined.mono {s s' : State S} {st : Record S.Site × Bool} (h : Disciplined S s st)
    (hsub : s.base ⊆ s'.base) : Disciplined S s' st :=
  fun u hw hne => (h u hw hne).mono hsub

/-- An operation that reads readable labels only keeps the discipline. -/
theorem Disciplined.next {s : State S} {st : Record S.Site × Bool} (h : Disciplined S s st)
    (g : Table S.Site) (op : Op S.Site) (y : (BlindSpec S.Site).Range op)
    (hop : ∀ u, op = .reveal u → Readable S s.base u) :
    Disciplined S s (BlindRates.next g op st y) := by
  intro u hw hne
  rcases next_record g op st y u hne with h0 | h0
  · exact h u hw h0
  · exact (hop u h0).pub hw

theorem rawStore_keeps (g : Table S.Site) (q : Query) (s : State S) :
    Keeps g (rawStore q s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold rawStore
  exact Keeps.ask_bind g (.raw q) _ (fun _ => Disciplined S s)
    (fun st y h _ => h.next g _ y (fun _ he => nomatch he))
    fun y => Keeps.pure g _ fun st h => h

theorem testStore_keeps (g : Table S.Site) (q : Query) (v : S.Site) (s : State S) :
    Keeps g (testStore S q v s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold testStore
  exact Keeps.ask_bind g (.test q v (S.width v)) _ (fun _ => Disciplined S s)
    (fun st y h _ => h.next g _ y (fun _ he => nomatch he))
    fun y => Keeps.pure g _ fun st h => h

/-- `readCompare` at a site that is not a source and whose parents are all readable keeps the
discipline: the parents are readable, and the site itself is in the closure by the closure rule. -/
theorem readCompare_keeps (g : Table S.Site) (q : Query) (v : S.Site) (s : State S)
    (hk : S.kind v ≠ .source) (hr : ∀ u ∈ S.parents v, Readable S s.base u) :
    Keeps g (readCompare S q v s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold readCompare
  refine keeps_bind (readInto_keeps g _ _ (Disciplined S s)
    fun u hu st y h => h.next g _ y (fun u' he => by cases he; exact hr u hu)) fun t => ?_
  by_cases heq : q = S.wire v t
  · rw [if_pos heq]
    exact Keeps.ask_bind g (.reveal v) _ (fun _ => Disciplined S s)
      (fun st y h _ => h.next g _ y
        (fun u' he => by cases he; exact Readable.of_pub (Pub.of_readable hk hr)))
      fun y => Keeps.pure g _ fun st h => h
  · rw [if_neg heq]
    exact testStore_keeps g q v s

theorem siteStep_keeps (hnode : ∀ v, S.kind v = .node → ∀ u ∈ S.parents v, S.width u = .w128)
    (g : Table S.Site) (q : Query) (v : S.Site) (s : State S) :
    Keeps g (siteStep S q v s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold siteStep
  cases hk : S.kind v with
  | source => exact rawStore_keeps g q s
  | node =>
    exact readCompare_keeps g q v s (by simp [hk]) fun u hu => Or.inl (hnode v hk u hu)
  | step =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil => exact readCompare_keeps g q v s (by simp [hk]) (hiddenParents_eq_nil.mp hh)
    | cons u rest =>
      exact Keeps.ask_bind g (.guess u .w129 (S.field q u)) _ (fun _ => Disciplined S s)
        (fun st y h _ => h.next g _ y (fun _ he => nomatch he))
        fun _ => testStore_keeps g q v s
  | tuple =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil => exact readCompare_keeps g q v s (by simp [hk]) (hiddenParents_eq_nil.mp hh)
    | cons u₁ rest =>
      cases rest with
      | nil => exact testStore_keeps g q v s
      | cons u₂ rest =>
        exact Keeps.ask_bind g (.guess2 u₁ u₂ .w129 (S.field q u₁) (S.field q u₂)) _
          (fun _ => Disciplined S s)
          (fun st y h _ => h.next g _ y (fun _ he => nomatch he))
          fun _ => testStore_keeps g q v s

theorem hashStep_keeps (hnode : ∀ v, S.kind v = .node → ∀ u ∈ S.parents v, S.width u = .w128)
    (g : Table S.Site) (q : Query) (s : State S) :
    Keeps g (hashStep S q s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold hashStep
  cases hc : s.cache q with
  | some y => exact Keeps.pure g _ fun st h => h
  | none =>
    cases ha : S.addr q with
    | none => exact rawStore_keeps g q s
    | some v => exact siteStep_keeps hnode g q v s

/-- A disclosure keeps the discipline: the labels it reads are in the new disclosed set. -/
theorem disclose_keeps (slots : Disc → Finset S.Site) (g : Table S.Site) (d : Disc)
    (s : State S) :
    Keeps g (disclose S slots d s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold disclose
  have hread : Keeps g (readInto (slots d).toList (fun _ => 0))
      (Disciplined S { s with base := s.base ∪ slots d })
      (fun _ st => Disciplined S { s with base := s.base ∪ slots d } st) :=
    readInto_keeps g _ _ _ fun u hu st y h => h.next g _ y (fun u' he => by
      cases he
      exact Readable.of_pub (Pub.base (Finset.mem_union_right _ (Finset.mem_toList.mp hu))))
  refine keeps_of_pre (keeps_bind hread fun t => ?_)
    fun st hst => hst.mono (s' := { s with base := s.base ∪ slots d }) Finset.subset_union_left
  exact Keeps.pure g _ fun st h => h

/-- A node-label read keeps the discipline: it reads a node label or nothing. -/
theorem nodeRead_keeps (g : Table S.Site) (v : S.Site) (s : State S) :
    Keeps g (nodeRead S v s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  unfold nodeRead
  by_cases hw : S.width v = .w128
  · rw [if_pos hw]
    exact Keeps.ask_bind g (.reveal v) _ (fun _ => Disciplined S s)
      (fun st y h _ => h.next g _ y (fun u' he => by cases he; exact Or.inl hw))
      fun a => Keeps.pure g _ fun st h => h
  · rw [if_neg hw]
    exact Keeps.pure g _ fun st h => h

/-- Every step of the handler keeps the closure discipline, if the parents of node-input sites are
node labels. -/
theorem handler_keeps (hnode : ∀ v, S.kind v = .node → ∀ u ∈ S.parents v, S.width u = .w128)
    (slots : Disc → Finset S.Site) (g : Table S.Site) (t : (AdvSpec S Disc).Domain)
    (s : State S) :
    Keeps g ((handler S slots t).run s) (Disciplined S s) (fun r st => Disciplined S r.2 st) := by
  rcases t with (n | q) | (d | v)
  · show Keeps g (ask (.coin n) >>= fun y => pure (y, s)) _ _
    exact Keeps.ask_bind g _ _ (fun _ => Disciplined S s)
      (fun st y h _ => h.next g _ y (fun _ he => nomatch he))
      fun y => Keeps.pure g _ fun st h => h
  · show Keeps g (hashStep S q { s with probes := q :: s.probes }) _ _
    exact hashStep_keeps hnode g q _
  · exact disclose_keeps slots g d s
  · exact nodeRead_keeps g v s

theorem run_keeps (hnode : ∀ v, S.kind v = .node → ∀ u ∈ S.parents v, S.width u = .w128)
    (slots : Disc → Finset S.Site) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (s : State S) :
    Keeps g ((simulateQ (handler S slots) a).run s) (Disciplined S s)
      (fun r st => Disciplined S r.2 st) := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure x =>
    intro st hst z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hst
  | query_bind t k ih =>
    intro st hst z hz
    rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hz⟩ := hz
    exact ih v.1.1 v.1.2 v.2 (handler_keeps hnode slots g t s st hst v hv) z hz

/-- **Hidden slots are never read.** Under the laws of the system (only `node_parents` is used), in
every outcome of the blind game a slot site whose label the program has read is in the closure of
the final disclosed set. (`run_keeps` is the same statement from any state that satisfies the
discipline, hence at every moment of a run.) -/
theorem hidden_unread (hS : S.Laws) (slots : Disc → Finset S.Site)
    [SampleableType (Table S.Site)] {α : Type} (a : OracleComp (AdvSpec S Disc) α) :
    ∀ z ∈ support (law S slots a), ∀ u, S.width u = .w129 → z.2.1 u ≠ none →
      Pub S z.1.2.base u := by
  intro z hz
  unfold law at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨g, _, hz⟩ := hz
  exact run_keeps hS.node_parents slots g a (State.init S) (fun _ => none, false)
    (fun _ _ hne => absurd rfl hne) z hz

end ShrincsGolfCandidate.BigRung.Sec.BlindSites

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSites.siteStep_step
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSites.run_paid
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSites.sites_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSites.hidden_unread
