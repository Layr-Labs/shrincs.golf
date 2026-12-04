/-
GAME stream, hop H6 of `big/HOPS.md`, abstract over the scheme: the blind game of a system of planted
sites agrees with the real planted oracle until its silent flag is raised, for a FIXED table and a
FIXED residual function.

Fix a system of sites `S` (`Sec/BlindSystem`), what a disclosure shows (`slots`), the planted table
`g` (one full 256-bit answer per site) and a residual function `base0 : Hash` (the oracle outside
the honest inputs of the sites).

* The real oracle is `overlay S g base0`: a query addressed to a site `v` that is the honest input
  of `v` for the table `g` gets the planted answer `g v`; every other query gets `base0`. The real
  game `realImpl` answers hash calls with it, and disclosures and node-label reads with the table.
* The blind game is `BlindSites.run S slots a` under `BlindRates.fixed g base0`: the handler of
  `Sec/BlindSites`, with every residual answer read from `base0`.

Hypotheses: the laws `S.Laws` of the system, and all-or-nothing `AON S slots` (after any list of
disclosures, a tuple site whose parents are not all in the closure has at least two parents outside
it).

`real_le_blind`: for every adversary and every event `E` of its result,

    Pr[E | real] ≤ Pr[E or the flag | blind],

and `blind_unflagged_le_real`: `Pr[E and no flag | blind] ≤ Pr[E | real]`. Together: the two games
are identical until the flag. The step lemma is `hashStep_sound`: from a state that satisfies the
invariant `Valid`, every outcome of a hash step has the flag set, or returns the real oracle's
answer and satisfies the invariant. In its proof the handler's answer is the real oracle's except
at a call that is the honest input of a step or tuple site with a parent that is not readable, and
that call raises the flag: its value fields are the hidden labels (`field_wire`), the guessed
parents are unread (`Valid.disc`), and at a tuple site there are two different ones (`AON`,
`parents_nodup`).

The last section (`Toy`) checks that `S.Laws` and `AON` are satisfiable together, on a system with
a site of every kind.

What this file does NOT contain: the scheme instance and the proofs of `S.Laws` and `AON` for it;
the layer-digest and message-digest classes (ODIG, MDIG are not sites); the lazy-oracle bridge,
i.e. the link between the fresh-sampling semantics `BlindRates.monitor` (in which
`BlindSites.sites_charged` bounds the flag) and a shared lazy residual oracle, and the integration
over the uniform table and the residual function.
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSites

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites

set_option backward.isDefEq.respectTransparency false

/-! ### The calculus of the fixed-residual semantics -/

section Calculus

variable {D : Type} [DecidableEq D]

/-- Sequencing of invariants of the fixed-residual semantics. -/
theorem keepsFixed_bind {β γ : Type} {g : Table D} {base0 : Hash}
    {p : OracleComp (BlindSpec D) β} {f : β → OracleComp (BlindSpec D) γ}
    {Pre : Record D × Bool → Prop} {Mid : β → Record D × Bool → Prop}
    {Post : γ → Record D × Bool → Prop}
    (hp : KeepsFixed g base0 p Pre Mid) (hf : ∀ x, KeepsFixed g base0 (f x) (Mid x) Post) :
    KeepsFixed g base0 (p >>= f) Pre Post := by
  intro st hst z hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  exact hf x.1 x.2 (hp st hst x hx) z hz

/-- An invariant holds from every stronger precondition. -/
theorem keepsFixed_of_pre {β : Type} {g : Table D} {base0 : Hash}
    {p : OracleComp (BlindSpec D) β} {Pre Pre' : Record D × Bool → Prop}
    {Post : β → Record D × Bool → Prop}
    (h : KeepsFixed g base0 p Pre Post) (hpre : ∀ st, Pre' st → Pre st) :
    KeepsFixed g base0 p Pre' Post :=
  fun st hst => h st (hpre st hst)

/-- An invariant gives every weaker postcondition. -/
theorem keepsFixed_post {β : Type} {g : Table D} {base0 : Hash}
    {p : OracleComp (BlindSpec D) β} {Pre : Record D × Bool → Prop}
    {Post Post' : β → Record D × Bool → Prop}
    (h : KeepsFixed g base0 p Pre Post) (hpost : ∀ r st, Post r st → Post' r st) :
    KeepsFixed g base0 p Pre Post' :=
  fun st hst z hz => hpost _ _ (h st hst z hz)

/-- A fact that does not depend on the monitor state can be taken out of the precondition. -/
theorem keepsFixed_of_and {β : Type} {g : Table D} {base0 : Hash}
    {p : OracleComp (BlindSpec D) β} {P : Prop} {Pre : Record D × Bool → Prop}
    {Post : β → Record D × Bool → Prop}
    (h : P → KeepsFixed g base0 p Pre Post) :
    KeepsFixed g base0 p (fun st => P ∧ Pre st) Post :=
  fun st hst => h hst.1 st hst.2

/-- The flag is sticky, as an invariant. -/
theorem keepsFixed_flagged {β : Type} (g : Table D) (base0 : Hash)
    (p : OracleComp (BlindSpec D) β) :
    KeepsFixed g base0 p (fun st => st.2 = true) (fun _ st => st.2 = true) :=
  fun st hst z hz => fixed_sticky g base0 p st hst z hz

/-- Reading the labels of `us` into a table over the fixed residual function: the table gets the
planted answers at the sites of `us` and keeps its other entries, and every condition on the record
that each single read of a site of `us` keeps is kept. -/
theorem readInto_fixed (g : Table D) (base0 : Hash) (us : List D) (t : Table D)
    (I : Record D × Bool → Prop)
    (hI : ∀ u ∈ us, ∀ st y, I st → I (next g (.reveal u) st y)) :
    KeepsFixed g base0 (readInto us t) I
      (fun t' st => (∀ u, t' u = if u ∈ us then g u else t u) ∧ I st) := by
  induction us generalizing t with
  | nil => exact KeepsFixed.pure g base0 _ fun st h => ⟨fun u => by simp, h⟩
  | cons u us ih =>
    rw [readInto]
    refine KeepsFixed.ask_bind g base0 (.reveal u) _ (fun (a : BitVec 256) st => a = g u ∧ I st)
      (fun st y h hy => ⟨mem_answerFixed_reveal hy, hI u List.mem_cons_self st y h⟩) fun a => ?_
    refine keepsFixed_of_and fun ha => ?_
    subst ha
    refine keepsFixed_post (ih (Function.update t u (g u))
      fun u' hu' => hI u' (List.mem_cons_of_mem _ hu')) fun t' st h => ⟨fun u' => ?_, h.2⟩
    rw [h.1 u']
    by_cases he : u' = u
    · subst he
      simp
    · simp [he]

end Calculus

variable {S : SiteSystem} {Disc : Type}

/-! ### The real oracle and the real game -/

/-- The real oracle for the planted table `g` and the residual function `base0`: a query addressed
to a site that is the honest input of that site gets the planted answer; every other query gets
`base0`. -/
def overlay (S : SiteSystem) (g : Table S.Site) (base0 : Hash) : Hash :=
  fun q => match S.addr q with
    | some v => if q = S.wire v g then g v else base0 q
    | none => base0 q

theorem overlay_none {g : Table S.Site} {base0 : Hash} {q : Query} (h : S.addr q = none) :
    overlay S g base0 q = base0 q := by
  simp only [overlay, h]

theorem overlay_hit {g : Table S.Site} {base0 : Hash} {q : Query} {v : S.Site}
    (h : S.addr q = some v) (hq : q = S.wire v g) : overlay S g base0 q = g v := by
  simp only [overlay, h, if_pos hq]

theorem overlay_miss {g : Table S.Site} {base0 : Hash} {q : Query} {v : S.Site}
    (h : S.addr q = some v) (hq : q ≠ S.wire v g) : overlay S g base0 q = base0 q := by
  simp only [overlay, h, if_neg hq]

/-- Under the laws, the real oracle answers the honest input of a site that is not a source with
the planted answer of that site. -/
theorem overlay_wire (hS : S.Laws) (g : Table S.Site) (base0 : Hash) {v : S.Site}
    (hk : S.kind v ≠ .source) : overlay S g base0 (S.wire v g) = g v :=
  overlay_hit (hS.addr_wire v g hk) rfl

/-- The real game: coins are coins, a hash call is answered by the real oracle, a disclosure by the
129 kept bits of the planted answers at the sites it shows, a node-label read by the 128 kept bits
of the planted answer (`0` at a site that is not a node label). -/
def realImpl (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) (base0 : Hash) :
    QueryImpl (AdvSpec S Disc) ProbComp
  | .inl (.inl n) => (query (spec := unifSpec) n : ProbComp _)
  | .inl (.inr q) => pure (overlay S g base0 q)
  | .inr (.inl d) => pure (fun u => if u ∈ slots d then some (low .w129 (g u)) else none)
  | .inr (.inr v) => pure (if S.width v = .w128 then low .w128 (g v) else (0 : BitVec 128))

/-! ### All-or-nothing -/

/-- The sites shown by a list of disclosures. -/
def disclosed (slots : Disc → Finset S.Site) : List Disc → Finset S.Site
  | [] => ∅
  | d :: ds => disclosed slots ds ∪ slots d

theorem mem_disclosed {slots : Disc → Finset S.Site} {ds : List Disc} {u : S.Site} :
    u ∈ disclosed slots ds ↔ ∃ d ∈ ds, u ∈ slots d := by
  induction ds with
  | nil => simp [disclosed]
  | cons d ds ih =>
    simp only [disclosed, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
    exact or_comm

open Classical in
/-- All-or-nothing: after any list of disclosures, a tuple site whose parents are not all in the
closure of what was shown has at least two parents outside it. -/
def AON (S : SiteSystem) (slots : Disc → Finset S.Site) : Prop :=
  ∀ (ds : List Disc) (v : S.Site), S.kind v = .tuple →
    ¬ (∀ u ∈ S.parents v, Pub S (disclosed slots ds) u) →
    2 ≤ ((S.parents v).filter fun u => ¬ Pub S (disclosed slots ds) u).length

private theorem two_le_length_of_mem {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => exact absurd ha List.not_mem_nil
  | [x], ha, hb =>
    exact absurd ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm) hne
  | _ :: _ :: _, _, _ => simp

/-- All-or-nothing from two different parents outside the closure (a form with no decision
procedure in it). -/
theorem aon_of_pair {slots : Disc → Finset S.Site}
    (h : ∀ (ds : List Disc) (v : S.Site), S.kind v = .tuple →
      ¬ (∀ u ∈ S.parents v, Pub S (disclosed slots ds) u) →
      ∃ u₁ ∈ S.parents v, ∃ u₂ ∈ S.parents v, u₁ ≠ u₂ ∧
        ¬ Pub S (disclosed slots ds) u₁ ∧ ¬ Pub S (disclosed slots ds) u₂) :
    AON S slots := by
  intro ds v hk hnot
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hp₁, hp₂⟩ := h ds v hk hnot
  exact two_le_length_of_mem (List.mem_filter.mpr ⟨hu₁, by simpa using hp₁⟩)
    (List.mem_filter.mpr ⟨hu₂, by simpa using hp₂⟩) hne

/-- All-or-nothing in the form "all in the closure or none": if every tuple site has at least two
parents and, after any list of disclosures, its parents are all in the closure or all outside it,
then `AON` holds. -/
theorem aon_of_all_or_none {slots : Disc → Finset S.Site}
    (hlen : ∀ v : S.Site, S.kind v = .tuple → 2 ≤ (S.parents v).length)
    (h : ∀ (ds : List Disc) (v : S.Site), S.kind v = .tuple →
      (∀ u ∈ S.parents v, Pub S (disclosed slots ds) u) ∨
        (∀ u ∈ S.parents v, ¬ Pub S (disclosed slots ds) u)) :
    AON S slots := by
  intro ds v hk hnot
  rcases h ds v hk with hall | hnone
  · exact absurd hall hnot
  · rw [List.filter_eq_self.mpr fun u hu => by simpa using hnone u hu]
    exact hlen v hk

/-- The hidden parents of a site whose parents are all slot labels are its parents outside the
closure, whatever procedure `p` decides the closure. -/
theorem hiddenParents_eq_filter {base : Finset S.Site} {v : S.Site}
    (h : ∀ u ∈ S.parents v, S.width u = .w129) (p : S.Site → Bool)
    (hp : ∀ u, p u = true ↔ ¬ Pub S base u) :
    hiddenParents S base v = (S.parents v).filter p := by
  unfold hiddenParents
  apply List.filter_congr
  intro u hu
  rw [Bool.eq_iff_iff, hp u]
  simp only [decide_eq_true_eq]
  exact not_congr (readable_iff_pub (h u hu))

/-! ### The invariant of the blind game -/

/-- What holds of the blind game's state and of the record of read labels as long as the flag is
not raised. -/
structure Valid (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) (base0 : Hash)
    (s : State S) (st : Record S.Site × Bool) : Prop where
  /-- Every stored answer is the residual function's, at an input where the real oracle answers with
  the residual function. -/
  cache : ∀ (q : Query) (y : BitVec 256), s.cache q = some y →
    y = base0 q ∧ overlay S g base0 q = base0 q
  /-- The closure discipline of `Sec/BlindSites`: every slot site whose label has been read is in
  the closure of the disclosed set. -/
  disc : Disciplined S s st
  /-- The disclosed set is what a list of disclosures shows. -/
  hist : ∃ ds : List Disc, s.base = disclosed slots ds

variable {slots : Disc → Finset S.Site} {g : Table S.Site} {base0 : Hash} {s : State S}
  {st : Record S.Site × Bool}

theorem valid_init (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    (base0 : Hash) : Valid S slots g base0 (State.init S) (fun _ => none, false) :=
  ⟨by simp [State.init], fun _ _ hne => absurd rfl hne, ⟨[], rfl⟩⟩

/-- Storing a residual answer at an input where the real oracle is the residual function. -/
theorem Valid.store (h : Valid S slots g base0 s st) {q : Query}
    (ho : overlay S g base0 q = base0 q) : Valid S slots g base0 (s.store q (base0 q)) st := by
  refine ⟨?_, h.disc, h.hist⟩
  intro q' y hy
  by_cases he : q' = q
  · subst he
    have hy' : base0 q' = y := by simpa [State.store] using hy
    exact ⟨hy'.symm, ho⟩
  · exact h.cache q' y (by simpa [State.store, QueryCache.cacheQuery_of_ne _ _ he] using hy)

/-- An operation that reads readable labels only keeps the invariant. -/
theorem Valid.next (h : Valid S slots g base0 s st) (op : Op S.Site)
    (y : (BlindSpec S.Site).Range op) (hop : ∀ u, op = .reveal u → Readable S s.base u) :
    Valid S slots g base0 s (BlindRates.next g op st y) :=
  ⟨h.cache, h.disc.next g op y hop, h.hist⟩

/-- A disclosure: the disclosed set grows by what it shows. -/
theorem Valid.disclose (h : Valid S slots g base0 s st) (d : Disc) :
    Valid S slots g base0 { s with base := s.base ∪ slots d } st := by
  refine ⟨h.cache,
    h.disc.mono (s' := { s with base := s.base ∪ slots d }) Finset.subset_union_left, ?_⟩
  obtain ⟨ds, hds⟩ := h.hist
  exact ⟨d :: ds, by
    show s.base ∪ slots d = disclosed slots ds ∪ slots d
    rw [hds]⟩

/-- Under all-or-nothing, in a valid state a tuple site does not have exactly one parent that is
not readable. -/
theorem Valid.hidden_ne_single (hS : S.Laws) (hA : AON S slots) (h : Valid S slots g base0 s st)
    {v : S.Site} (hk : S.kind v = .tuple) (u : S.Site) : hiddenParents S s.base v ≠ [u] := by
  intro hh
  obtain ⟨ds, hds⟩ := h.hist
  have hu : u ∈ hiddenParents S s.base v := by
    rw [hh]
    exact List.mem_cons_self
  have hnot : ¬ ∀ u' ∈ S.parents v, Pub S (disclosed slots ds) u' := fun hall =>
    (slot_of_mem_hiddenParents hu).2 (hds ▸ hall u (mem_hiddenParents.mp hu).1)
  have key : ∀ p : S.Site → Bool, 2 ≤ ((S.parents v).filter p).length →
      (∀ u', p u' = true ↔ ¬ Pub S (disclosed slots ds) u') → False := by
    intro p h2 hp
    rw [← hiddenParents_eq_filter (hS.tuple_parents v hk) p hp, ← hds, hh] at h2
    simp at h2
  exact key _ (hA ds v hk hnot) fun u' => by simp only [decide_eq_true_eq]

/-! ### One step of the blind game against the real oracle -/

/-- At an input where the real oracle is the residual function, from a valid state, `rawStore` over
the fixed residual function returns the real oracle's answer and leaves a valid state. -/
theorem rawStore_sound (g : Table S.Site) (base0 : Hash) (q : Query) (s : State S)
    (ho : overlay S g base0 q = base0 q) :
    KeepsFixed g base0 (rawStore q s) (Valid S slots g base0 s)
      (fun r st => r.1 = overlay S g base0 q ∧ Valid S slots g base0 r.2 st) := by
  unfold rawStore
  refine KeepsFixed.ask_bind g base0 (.raw q) _
    (fun (y : BitVec 256) st => y = base0 q ∧ Valid S slots g base0 s st)
    (fun st y h hy => ⟨mem_answerFixed_raw hy, h.next _ y (fun _ he => nomatch he)⟩) fun y => ?_
  refine keepsFixed_of_and fun hy => ?_
  subst hy
  exact KeepsFixed.pure g base0 _ fun st h => ⟨ho.symm, h.store ho⟩

/-- At an input where the real oracle is the residual function, from a valid state, `testStore`
over the fixed residual function returns the real oracle's answer and leaves a valid state (the
flag may be raised by the test). -/
theorem testStore_sound (g : Table S.Site) (base0 : Hash) (q : Query) (v : S.Site) (s : State S)
    (ho : overlay S g base0 q = base0 q) :
    KeepsFixed g base0 (testStore S q v s) (Valid S slots g base0 s)
      (fun r st => r.1 = overlay S g base0 q ∧ Valid S slots g base0 r.2 st) := by
  unfold testStore
  refine KeepsFixed.ask_bind g base0 (.test q v (S.width v)) _
    (fun (y : BitVec 256) st => y = base0 q ∧ Valid S slots g base0 s st)
    (fun st y h hy => ⟨mem_answerFixed_test hy, h.next _ y (fun _ he => nomatch he)⟩) fun y => ?_
  refine keepsFixed_of_and fun hy => ?_
  subst hy
  exact KeepsFixed.pure g base0 _ fun st h => ⟨ho.symm, h.store ho⟩

/-- **Read and compare.** Under the laws of the system, at a query addressed to a site whose
parents are all readable, from a valid state, `readCompare` over the fixed residual function returns
exactly the real oracle's answer and leaves a valid state: the table it reads agrees with `g` on
the parents, so its comparison is the real oracle's (`wire_local`), and the site it reads on
equality is in the closure by the closure rule. -/
theorem readCompare_sound (hS : S.Laws) (g : Table S.Site) (base0 : Hash) (q : Query)
    (v : S.Site) (s : State S) (ha : S.addr q = some v)
    (hr : ∀ u ∈ S.parents v, Readable S s.base u) :
    KeepsFixed g base0 (readCompare S q v s) (Valid S slots g base0 s)
      (fun r st => r.1 = overlay S g base0 q ∧ Valid S slots g base0 r.2 st) := by
  unfold readCompare
  refine keepsFixed_bind (readInto_fixed g base0 (S.parents v) (fun _ => 0)
    (Valid S slots g base0 s)
    fun u hu st y h => h.next _ y (fun u' he => by cases he; exact hr u hu)) fun t => ?_
  refine keepsFixed_of_and fun ht => ?_
  have hw : S.wire v t = S.wire v g :=
    hS.wire_local v t g fun u hu => by rw [ht u, if_pos hu]
  by_cases heq : q = S.wire v t
  · rw [if_pos heq]
    refine KeepsFixed.ask_bind g base0 (.reveal v) _
      (fun (y : BitVec 256) st => y = g v ∧ Valid S slots g base0 s st)
      (fun st y h hy => ⟨mem_answerFixed_reveal hy, h.next _ y (fun u' he => by
        cases he
        exact Readable.of_pub (Pub.of_readable (hS.addr_not_source q v ha) hr))⟩) fun y => ?_
    refine KeepsFixed.pure g base0 _ fun st h => ⟨?_, h.2⟩
    rw [overlay_hit ha (heq.trans hw)]
    exact h.1
  · rw [if_neg heq]
    exact testStore_sound g base0 q v s (overlay_miss ha fun hq => heq (hq.trans hw.symm))

/-- An operation `op` that is not a read, followed by a tested fresh answer, at a query addressed
to `v`. If `op` raises the flag from every valid state whenever the query is the honest input of
`v`, then from a valid state every outcome has the flag set, or returns the real oracle's answer and
leaves a valid state. -/
theorem guessed_sound (g : Table S.Site) (base0 : Hash) (q : Query) (v : S.Site) (s : State S)
    (ha : S.addr q = some v) (op : Op S.Site) (hop : ∀ u, op ≠ .reveal u)
    (hhit : q = S.wire v g → ∀ st y, Valid S slots g base0 s st →
      (BlindRates.next g op st y).2 = true) :
    KeepsFixed g base0 (ask op >>= fun _ => testStore S q v s) (Valid S slots g base0 s)
      (fun r st => st.2 = true ∨ (r.1 = overlay S g base0 q ∧ Valid S slots g base0 r.2 st)) := by
  by_cases hq : q = S.wire v g
  · exact KeepsFixed.ask_bind g base0 op _ (fun _ st => st.2 = true)
      (fun st y h _ => hhit hq st y h)
      fun _ => keepsFixed_post (keepsFixed_flagged g base0 _) fun _ _ h => Or.inl h
  · exact KeepsFixed.ask_bind g base0 op _ (fun _ st => Valid S slots g base0 s st)
      (fun st y h _ => h.next op y (fun u he => absurd he (hop u)))
      fun _ => keepsFixed_post (testStore_sound g base0 q v s (overlay_miss ha hq))
        fun _ _ h => Or.inr h

/-- **A hash call addressed to a site.** Under the laws of the system and all-or-nothing, from a
valid state, every outcome of `siteStep` at a query addressed to `v`, over the fixed residual
function, either has the flag set, or returns exactly the real oracle's answer and leaves a valid
state. -/
theorem siteStep_sound (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) (base0 : Hash)
    (q : Query) (v : S.Site) (s : State S) (ha : S.addr q = some v) :
    KeepsFixed g base0 (siteStep S q v s) (Valid S slots g base0 s)
      (fun r st => st.2 = true ∨ (r.1 = overlay S g base0 q ∧ Valid S slots g base0 r.2 st)) := by
  unfold siteStep
  cases hk : S.kind v with
  | source => exact absurd hk (hS.addr_not_source q v ha)
  | node =>
    exact keepsFixed_post (readCompare_sound hS g base0 q v s ha
      fun u hu => Or.inl (hS.node_parents v hk u hu)) fun _ _ h => Or.inr h
  | step =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil =>
      exact keepsFixed_post (readCompare_sound hS g base0 q v s ha (hiddenParents_eq_nil.mp hh))
        fun _ _ h => Or.inr h
    | cons u rest =>
      dsimp only
      have hu : u ∈ hiddenParents S s.base v := by
        rw [hh]
        exact List.mem_cons_self
      obtain ⟨hw, hp⟩ := slot_of_mem_hiddenParents hu
      refine guessed_sound g base0 q v s ha (.guess u .w129 (S.field q u))
        (fun _ he => nomatch he) fun hq st y hst => ?_
      have hread : st.1 u = none := by
        by_contra hne
        exact hp (hst.disc u hw hne)
      have hf : S.field q u = low .w129 (g u) := by
        rw [hq]
        exact hS.field_wire v g u (mem_hiddenParents.mp hu).1 hw
      obtain ⟨st1, b⟩ := st
      simp only at hread
      simp [BlindRates.next, hread, hf]
  | tuple =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil =>
      exact keepsFixed_post (readCompare_sound hS g base0 q v s ha (hiddenParents_eq_nil.mp hh))
        fun _ _ h => Or.inr h
    | cons u₁ rest =>
      cases rest with
      | nil => exact fun st hst => absurd hh (hst.hidden_ne_single hS hA hk u₁)
      | cons u₂ rest =>
        dsimp only
        have hu₁ : u₁ ∈ hiddenParents S s.base v := by
          rw [hh]
          exact List.mem_cons_self
        have hu₂ : u₂ ∈ hiddenParents S s.base v := by
          rw [hh]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        have hne : u₁ ≠ u₂ := by
          have hnd := hiddenParents_nodup (base := s.base) (hS.parents_nodup v)
          rw [hh] at hnd
          exact fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_cons_self)
        obtain ⟨hw₁, hp₁⟩ := slot_of_mem_hiddenParents hu₁
        obtain ⟨hw₂, hp₂⟩ := slot_of_mem_hiddenParents hu₂
        refine guessed_sound g base0 q v s ha
          (.guess2 u₁ u₂ .w129 (S.field q u₁) (S.field q u₂))
          (fun _ he => nomatch he) fun hq st y hst => ?_
        have hread₁ : st.1 u₁ = none := by
          by_contra hne'
          exact hp₁ (hst.disc u₁ hw₁ hne')
        have hread₂ : st.1 u₂ = none := by
          by_contra hne'
          exact hp₂ (hst.disc u₂ hw₂ hne')
        have hf₁ : S.field q u₁ = low .w129 (g u₁) := by
          rw [hq]
          exact hS.field_wire v g u₁ (mem_hiddenParents.mp hu₁).1 hw₁
        have hf₂ : S.field q u₂ = low .w129 (g u₂) := by
          rw [hq]
          exact hS.field_wire v g u₂ (mem_hiddenParents.mp hu₂).1 hw₂
        obtain ⟨st1, b⟩ := st
        simp only at hread₁ hread₂
        simp [BlindRates.next, hread₁, hread₂, hf₁, hf₂, hne]

/-- **A hash step.** Under the laws of the system and all-or-nothing, from a valid state, every
outcome of one hash step of the blind handler over the fixed residual function either has the flag
set, or returns exactly the real oracle's answer and leaves a valid state. -/
theorem hashStep_sound (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) (base0 : Hash)
    (q : Query) (s : State S) :
    KeepsFixed g base0 (hashStep S q s) (Valid S slots g base0 s)
      (fun r st => st.2 = true ∨ (r.1 = overlay S g base0 q ∧ Valid S slots g base0 r.2 st)) := by
  unfold hashStep
  cases hc : s.cache q with
  | some y =>
    refine KeepsFixed.pure g base0 _ fun st h => Or.inr ⟨?_, h⟩
    obtain ⟨h1, h2⟩ := h.cache q y hc
    rw [h2]
    exact h1
  | none =>
    cases ha : S.addr q with
    | none =>
      exact keepsFixed_post (rawStore_sound g base0 q s (overlay_none ha)) fun _ _ h => Or.inr h
    | some v => exact siteStep_sound hS hA g base0 q v s ha

/-- **A disclosure step.** From a valid state, over the fixed residual function, it returns the
real game's answer and leaves a valid state. -/
theorem disclose_sound (g : Table S.Site) (base0 : Hash) (d : Disc) (s : State S) :
    KeepsFixed g base0 (disclose S slots d s) (Valid S slots g base0 s)
      (fun r st => r.1 = (fun u => if u ∈ slots d then some (low .w129 (g u)) else none) ∧
        Valid S slots g base0 r.2 st) := by
  unfold disclose
  have hread := readInto_fixed g base0 (slots d).toList (fun _ => 0)
    (Valid S slots g base0 { s with base := s.base ∪ slots d })
    (fun u hu st y h => h.next _ y (fun u' he => by
      cases he
      exact Readable.of_pub (Pub.base (Finset.mem_union_right _ (Finset.mem_toList.mp hu)))))
  refine keepsFixed_of_pre (keepsFixed_bind hread fun t => ?_) fun st hst => hst.disclose d
  refine KeepsFixed.pure g base0 _ fun st h => ⟨?_, h.2⟩
  funext u
  by_cases hu : u ∈ slots d
  · simp only [if_pos hu, h.1 u, if_pos (Finset.mem_toList.mpr hu)]
  · simp only [if_neg hu]

/-- **A node-label read.** From a valid state, over the fixed residual function, it returns the
real game's answer and leaves a valid state. -/
theorem nodeRead_sound (g : Table S.Site) (base0 : Hash) (v : S.Site) (s : State S) :
    KeepsFixed g base0 (nodeRead S v s) (Valid S slots g base0 s)
      (fun r st => r.1 = (if S.width v = .w128 then low .w128 (g v) else (0 : BitVec 128)) ∧
        Valid S slots g base0 r.2 st) := by
  unfold nodeRead
  by_cases hw : S.width v = .w128
  · rw [if_pos hw, if_pos hw]
    refine KeepsFixed.ask_bind g base0 (.reveal v) _
      (fun (a : BitVec 256) st => a = g v ∧ Valid S slots g base0 s st)
      (fun st y h hy => ⟨mem_answerFixed_reveal hy,
        h.next _ y (fun u' he => by cases he; exact Or.inl hw)⟩) fun a => ?_
    exact KeepsFixed.pure g base0 _ fun st h => ⟨by rw [h.1], h.2⟩
  · rw [if_neg hw, if_neg hw]
    exact KeepsFixed.pure g base0 _ fun st h => ⟨rfl, h⟩

/-- **A coin step.** Over the fixed residual function the blind game forwards the coin and changes
neither its state nor the record and the flag. -/
theorem coin_step (slots : Disc → Finset S.Site) (g : Table S.Site) (base0 : Hash) (n : ℕ)
    (s : State S) (st : Record S.Site × Bool) :
    (simulateQ (fixed g base0) ((handler S slots (.inl (.inl n))).run s)).run st =
      (fun y => ((y, s), st)) <$> (query (spec := unifSpec) n : ProbComp _) := by
  show (simulateQ (fixed g base0) (ask (.coin n) >>= fun y => pure (y, s))).run st = _
  unfold ask
  rw [run_simulateQ_query_bind, fixed_run, bind_map_left]
  simp only [answerFixed, BlindRates.next, simulateQ_pure, StateT.run_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-! ### Identical until the flag -/

/-- A blind run that starts flagged ends flagged: its "event or flag" has probability one. -/
theorem blind_flagged (slots : Disc → Finset S.Site) (g : Table S.Site) (base0 : Hash) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) (s : State S)
    (st : Record S.Site × Bool) (hf : st.2 = true) :
    Pr[fun z => E z.1.1 ∨ z.2.2 = true |
      (simulateQ (fixed g base0) ((simulateQ (handler S slots) a).run s)).run st] = 1 :=
  probEvent_eq_one ⟨probFailure_eq_zero, fun z hz => Or.inr (fixed_sticky g base0 _ st hf z hz)⟩

/-- A blind run that starts flagged never ends unflagged. -/
theorem blind_flagged_zero (slots : Disc → Finset S.Site) (g : Table S.Site) (base0 : Hash)
    {α : Type} (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) (s : State S)
    (st : Record S.Site × Bool) (hf : st.2 = true) :
    Pr[fun z => E z.1.1 ∧ z.2.2 = false |
      (simulateQ (fixed g base0) ((simulateQ (handler S slots) a).run s)).run st] = 0 := by
  apply probEvent_eq_zero
  intro z hz hE
  have := fixed_sticky g base0 _ st hf z hz
  simp [this] at hE

/-- The real game is dominated by the blind game from every valid state. -/
theorem real_le_blind_from (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) (base0 : Hash)
    {α : Type} (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) (s : State S)
    (st : Record S.Site × Bool) (h : Valid S slots g base0 s st) :
    Pr[E | simulateQ (realImpl S slots g base0) a] ≤
      Pr[fun z => E z.1.1 ∨ z.2.2 = true |
        (simulateQ (fixed g base0) ((simulateQ (handler S slots) a).run s)).run st] := by
  classical
  induction a using OracleComp.inductionOn generalizing s st with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, probEvent_pure]
    split_ifs <;> simp_all
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with (n | q) | (d | v)
    · rw [coin_step, bind_map_left]
      show Pr[E | (query (spec := unifSpec) n : ProbComp _) >>= fun y =>
        simulateQ (realImpl S slots g base0) (k y)] ≤ _
      rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ fun y => ih y s st h
    · show Pr[E | (pure (overlay S g base0 q) : ProbComp _) >>= fun y =>
        simulateQ (realImpl S slots g base0) (k y)] ≤ _
      rw [pure_bind, probEvent_bind_eq_expectedValue]
      refine le_trans (le_of_eq (expectedValue_const probFailure_eq_zero _).symm)
        (expectedValue_mono_of_support fun r hr => ?_)
      rcases hashStep_sound hS hA g base0 q { s with probes := q :: s.probes } st
        ⟨h.cache, h.disc, h.hist⟩ r hr with hfl | ⟨hy, hv⟩
      · exact probEvent_le_one.trans (blind_flagged slots g base0 _ E _ _ hfl).ge
      · rw [← hy]
        exact ih r.1.1 r.1.2 r.2 hv
    · show Pr[E | (pure (fun u => if u ∈ slots d then some (low .w129 (g u)) else none) :
        ProbComp _) >>= fun y => simulateQ (realImpl S slots g base0) (k y)] ≤ _
      rw [pure_bind, probEvent_bind_eq_expectedValue]
      refine le_trans (le_of_eq (expectedValue_const probFailure_eq_zero _).symm)
        (expectedValue_mono_of_support fun r hr => ?_)
      obtain ⟨hy, hv⟩ := disclose_sound g base0 d s st h r hr
      rw [← hy]
      exact ih r.1.1 r.1.2 r.2 hv
    · show Pr[E | (pure (if S.width v = .w128 then low .w128 (g v) else (0 : BitVec 128)) :
        ProbComp _) >>= fun y => simulateQ (realImpl S slots g base0) (k y)] ≤ _
      rw [pure_bind, probEvent_bind_eq_expectedValue]
      refine le_trans (le_of_eq (expectedValue_const probFailure_eq_zero _).symm)
        (expectedValue_mono_of_support fun r hr => ?_)
      obtain ⟨hy, hv⟩ := nodeRead_sound g base0 v s st h r hr
      rw [← hy]
      exact ih r.1.1 r.1.2 r.2 hv

/-- The unflagged part of the blind game is dominated by the real game from every valid state. -/
theorem blind_unflagged_le_real_from (hS : S.Laws) (hA : AON S slots) (g : Table S.Site)
    (base0 : Hash) {α : Type} (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) (s : State S)
    (st : Record S.Site × Bool) (h : Valid S slots g base0 s st) :
    Pr[fun z => E z.1.1 ∧ z.2.2 = false |
        (simulateQ (fixed g base0) ((simulateQ (handler S slots) a).run s)).run st] ≤
      Pr[E | simulateQ (realImpl S slots g base0) a] := by
  classical
  induction a using OracleComp.inductionOn generalizing s st with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, probEvent_pure]
    split_ifs <;> simp_all
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with (n | q) | (d | v)
    · rw [coin_step, bind_map_left]
      show _ ≤ Pr[E | (query (spec := unifSpec) n : ProbComp _) >>= fun y =>
        simulateQ (realImpl S slots g base0) (k y)]
      rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ fun y => ih y s st h
    · show _ ≤ Pr[E | (pure (overlay S g base0 q) : ProbComp _) >>= fun y =>
        simulateQ (realImpl S slots g base0) (k y)]
      rw [pure_bind, probEvent_bind_eq_expectedValue]
      refine expectedValue_le_of_support fun r hr => ?_
      rcases hashStep_sound hS hA g base0 q { s with probes := q :: s.probes } st
        ⟨h.cache, h.disc, h.hist⟩ r hr with hfl | ⟨hy, hv⟩
      · rw [blind_flagged_zero slots g base0 _ E _ _ hfl]
        exact zero_le
      · rw [← hy]
        exact ih r.1.1 r.1.2 r.2 hv
    · show _ ≤ Pr[E | (pure (fun u => if u ∈ slots d then some (low .w129 (g u)) else none) :
        ProbComp _) >>= fun y => simulateQ (realImpl S slots g base0) (k y)]
      rw [pure_bind, probEvent_bind_eq_expectedValue]
      refine expectedValue_le_of_support fun r hr => ?_
      obtain ⟨hy, hv⟩ := disclose_sound g base0 d s st h r hr
      rw [← hy]
      exact ih r.1.1 r.1.2 r.2 hv
    · show _ ≤ Pr[E | (pure (if S.width v = .w128 then low .w128 (g v) else (0 : BitVec 128)) :
        ProbComp _) >>= fun y => simulateQ (realImpl S slots g base0) (k y)]
      rw [pure_bind, probEvent_bind_eq_expectedValue]
      refine expectedValue_le_of_support fun r hr => ?_
      obtain ⟨hy, hv⟩ := nodeRead_sound g base0 v s st h r hr
      rw [← hy]
      exact ih r.1.1 r.1.2 r.2 hv

/-- **Identical until the flag, first half.** Under the laws of the system and all-or-nothing, for
a fixed planted table and a fixed residual function, every event of the adversary's result in the
real game (hash calls answered by `overlay S g base0`, disclosures and node-label reads by the
table) is, in the blind game over the same residual function, that event or the silent flag. -/
theorem real_le_blind (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) (base0 : Hash)
    {α : Type} (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[E | simulateQ (realImpl S slots g base0) a] ≤
      Pr[fun z => E z.1.1 ∨ z.2.2 = true |
        (simulateQ (fixed g base0) (run S slots a)).run (fun _ => none, false)] :=
  real_le_blind_from hS hA g base0 a E (State.init S) (fun _ => none, false)
    (valid_init S slots g base0)

/-- **Identical until the flag, second half.** Under the laws of the system and all-or-nothing, an
event of the adversary's result that occurs in the blind game without the flag occurs in the real
game at least as often. -/
theorem blind_unflagged_le_real (hS : S.Laws) (hA : AON S slots) (g : Table S.Site)
    (base0 : Hash) {α : Type} (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[fun z => E z.1.1 ∧ z.2.2 = false |
        (simulateQ (fixed g base0) (run S slots a)).run (fun _ => none, false)] ≤
      Pr[E | simulateQ (realImpl S slots g base0) a] :=
  blind_unflagged_le_real_from hS hA g base0 a E (State.init S) (fun _ => none, false)
    (valid_init S slots g base0)

end ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound

/-! ### The hypotheses can hold

A system with a site of every kind that satisfies `Laws` and `AON`, so that both halves of
"identical until the flag" apply to it: two chain starts `a0`, `a1` (sources), a step site `b` over
`a0`, a tuple site `t` over both starts, a node-input site `n` over `t`. A query of this system
carries everything in its block count (`Nat.pair`); a disclosure shows both chain starts. Before
any disclosure the two parents of the tuple site are hidden. This is a check that the hypotheses
are satisfiable together; it is not a model of the scheme. -/

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.Toy

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites

set_option backward.isDefEq.respectTransparency false

/-- The sites of the toy system. -/
inductive Site where
  | a0 | a1 | b | t | n
  deriving DecidableEq

instance : Fintype Site := ⟨{.a0, .a1, .b, .t, .n}, fun x => by cases x <;> simp⟩

/-- What each site of the toy system reads. -/
def kind : Site → Kind
  | .a0 => .source | .a1 => .source | .b => .step | .t => .tuple | .n => .node

/-- The parents of each site of the toy system. -/
def parents : Site → List Site
  | .a0 => [] | .a1 => [] | .b => [.a0] | .t => [.a0, .a1] | .n => [.t]

/-- Slot labels at the chain starts and at the step site, node labels at the other two. -/
def width : Site → Width
  | .a0 => .w129 | .a1 => .w129 | .b => .w129 | .t => .w128 | .n => .w128

/-- The query of `k + 1` zero blocks: it carries the number `k` and nothing else. -/
def code (k : ℕ) : Query := ⟨k, 0⟩

/-- The honest input of a site: a tag for the site (0 for a source) paired with the kept bits of
its parents' labels. -/
def wire (v : Site) (tbl : Table Site) : Query :=
  match v with
  | .a0 => code (Nat.pair 0 0)
  | .a1 => code (Nat.pair 0 0)
  | .b => code (Nat.pair 1 (Nat.pair (low .w129 (tbl .a0)).toNat 0))
  | .t => code (Nat.pair 2 (Nat.pair (low .w129 (tbl .a0)).toNat (low .w129 (tbl .a1)).toNat))
  | .n => code (Nat.pair 3 (Nat.pair (low .w128 (tbl .t)).toNat 0))

/-- The site named by the tag of a query. -/
def addr (q : Query) : Option Site :=
  match (Nat.unpair q.1).1 with
  | 1 => some .b
  | 2 => some .t
  | 3 => some .n
  | _ => none

/-- The value a query carries for a chain start. -/
def field (q : Query) (u : Site) : BitVec 129 :=
  match u with
  | .a0 => BitVec.ofNat 129 (Nat.unpair (Nat.unpair q.1).2).1
  | .a1 => BitVec.ofNat 129 (Nat.unpair (Nat.unpair q.1).2).2
  | _ => 0

/-- The toy system. -/
def sys : SiteSystem where
  Site := Site
  kind := kind
  parents := parents
  width := width
  wire := wire
  addr := addr
  field := field

/-- The toy system satisfies the laws. -/
theorem laws : sys.Laws where
  parents_nodup v := by cases v <;> simp [sys, parents]
  source_parents v h := by cases v <;> simp_all [sys, kind, parents]
  step_parent v h := by cases v <;> simp_all [sys, kind, parents, width]
  tuple_parents v h u hu := by
    cases v <;> simp_all [sys, kind, parents]
    rcases hu with rfl | rfl <;> rfl
  node_parents v h u hu := by
    cases v <;> simp_all [sys, kind, parents]
    rfl
  wire_local v tbl tbl' h := by
    cases v
    · rfl
    · rfl
    · have h0 := h Site.a0 (by simp [sys, parents])
      simp only [sys, width] at h0
      simp only [sys, wire, h0]
    · have h0 := h Site.a0 (by simp [sys, parents])
      have h1 := h Site.a1 (by simp [sys, parents])
      simp only [sys, width] at h0 h1
      simp only [sys, wire, h0, h1]
    · have h0 := h Site.t (by simp [sys, parents])
      simp only [sys, width] at h0
      simp only [sys, wire, h0]
  addr_wire v tbl h := by
    cases v <;> simp_all [sys, kind, wire, addr, code, Nat.unpair_pair]
  addr_not_source q v h := by
    simp only [sys, addr] at h
    split at h
    · cases h; exact fun h => nomatch h
    · cases h; exact fun h => nomatch h
    · cases h; exact fun h => nomatch h
    · exact absurd h (by simp)
  field_wire v tbl u hu hw := by
    cases v <;> simp_all [sys, parents]
    · simp only [wire, field, code, Nat.unpair_pair, BitVec.ofNat_toNat]
      exact BitVec.setWidth_eq _
    · rcases hu with rfl | rfl <;>
        simp only [wire, field, code, Nat.unpair_pair, BitVec.ofNat_toNat] <;>
        exact BitVec.setWidth_eq _
    · simp [width] at hw

/-- What the one disclosure of the toy system shows: both chain starts. -/
def shown : Unit → Finset sys.Site := fun _ => ({Site.a0, Site.a1} : Finset Site)

/-- A chain start is not readable before any disclosure. -/
theorem start_hidden {u : sys.Site} (hk : sys.kind u = .source) (hw : sys.width u = .w129) :
    ¬ Readable sys (disclosed shown []) u := by
  rintro (h | h)
  · rw [hw] at h
    cases h
  · have := h.mem_of_source hk
    simp [disclosed] at this

/-- The toy system with its disclosure is all-or-nothing. -/
theorem aon : AON sys shown := by
  apply aon_of_pair
  intro ds v hk hnot
  have hv : v = Site.t := by cases v <;> simp_all [sys, kind]
  subst hv
  cases ds with
  | nil =>
    have hne : (Site.a0 : sys.Site) ≠ Site.a1 := fun h => Site.noConfusion h
    exact ⟨Site.a0, by simp [sys, parents], Site.a1, by simp [sys, parents], hne,
      fun hp => start_hidden (u := Site.a0) rfl rfl (Or.inr hp),
      fun hp => start_hidden (u := Site.a1) rfl rfl (Or.inr hp)⟩
  | cons d ds =>
    exfalso
    apply hnot
    intro u hu
    apply Pub.base
    simp only [sys, parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    simp only [disclosed, shown, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr hu

/-- Before any disclosure both parents of the tuple site are hidden: a call addressed to it takes
the pair-guess branch of the handler. -/
example : hiddenParents sys (disclosed shown []) Site.t = [Site.a0, Site.a1] := by
  have h0 := start_hidden (u := Site.a0) rfl rfl
  have h1 := start_hidden (u := Site.a1) rfl rfl
  unfold hiddenParents
  show List.filter _ [Site.a0, Site.a1] = _
  simp [h0, h1]

/-- **The hypotheses can hold.** Both halves of "identical until the flag" apply to the toy
system. -/
example (tbl : Table sys.Site) (base0 : Hash) {α : Type} (a : OracleComp (AdvSpec sys Unit) α)
    (E : α → Prop) :
    Pr[E | simulateQ (realImpl sys shown tbl base0) a] ≤
        Pr[fun z => E z.1.1 ∨ z.2.2 = true |
          (simulateQ (fixed tbl base0) (run sys shown a)).run (fun _ => none, false)] ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false |
          (simulateQ (fixed tbl base0) (run sys shown a)).run (fun _ => none, false)] ≤
        Pr[E | simulateQ (realImpl sys shown tbl base0) a] :=
  ⟨real_le_blind laws aon tbl base0 a E, blind_unflagged_le_real laws aon tbl base0 a E⟩

end ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.Toy

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.aon_of_pair
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.aon_of_all_or_none
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.hashStep_sound
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.real_le_blind
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.blind_unflagged_le_real
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.Toy.laws
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.Toy.aon
