/-
GAME stream (blind side), hops H6 and H7 of `big/HOPS.md` composed, abstract over the scheme: the
blind game of a system of planted sites against the contract's LAZY random oracle.

`Sec/BlindSites` bounds the silent flag of the blind game in the fresh-sampling semantics
(`BlindRates.monitor`: every residual answer is a fresh uniform sample; the handler's own cache
makes repeated calls consistent). `Sec/BlindSitesSound` compares the blind game with the real
planted oracle for a FIXED table and a FIXED residual function. This file makes one statement about
the lazy random oracle of the contract (`HashSpec.randomOracle`, `ShrincsGolf/Oracle.lean`), for a
system of sites `S` and a family of disclosures `slots`.

* `planted S g q`: the planted answer at an oracle input: `some (g v)` if `q` addresses a site `v`
  and is the honest input `S.wire v g` of `v` for the table `g`, `none` at every other input.
* `realLazy S slots g`: the real game for the planted table `g`. A hash call at a planted input gets
  the planted answer and leaves the oracle's cache alone; every other hash call goes to the lazy
  random oracle and its cache; a disclosure returns the 129 kept bits of the table at the sites it
  shows; a node-label read returns the 128 kept bits of the table; coins are coins. `realLaw S slots
  a` draws the table uniformly and runs the adversary from the empty cache.
* `Coupled flag rel B R`: identical until a flag, in expectation form (whatever is measured after
  the two steps, a blind quantity that vanishes on flagged outcomes is at most the real quantity at
  every related outcome). It has no reference to sites: `of_rel`, `of_flag`, `bind_both`,
  `bind_left`, `seq` (sequential composition), `image`, `weaken`, `probEvent_le`, and one rule per
  operation of the blind interface under `BlindRates.monitor` (`reveal`, `guess`, `guess2`, `coin`,
  `raw`, `test`, `testv`).
* Step lemmas, for a fixed table, under the laws of the system and all-or-nothing of the
  disclosures: from a state that satisfies `Valid` (the oracle's cache IS the handler's cache
  `State.cache`, no cached input is a planted input, the closure discipline of `Sec/BlindSites`, the
  disclosed set is what a list of disclosures shows), one step of the blind handler under
  `BlindRates.monitor` is coupled with one step of `realLazy` on the handler's cache
  (`hash_coupled`, `disclose_coupled`, `nodeRead_coupled`, `coin_coupled`, `step_coupled`). In both
  games an uncached input that is not planted gets a fresh uniform answer, so the two steps bind
  over the same sample. The two games differ only at a call that is the honest input of a step or
  tuple site with a parent that is not readable, and that call raises the flag.
* `run_coupled`: the two runs are coupled, for every adversary, from every valid state.
* `Terminal` (`Tested`, `Clean`, `Logged`), `step_terminal`, `run_terminal`: three facts about the
  state that every unflagged step preserves, carried along the coupling (the step lemmas take a
  condition `F` on the final state: `hash_coupledF` and its companions): no stored answer at a
  site-addressed input has the kept bits of the label of the site; the honest input of a site was
  asked only while its parents were readable; every logged call has its answer in the planted table
  or in the cache. `Sec/BlindSitesLazyPath` reads them run by run.
* `hashStep_cached_run`, `hashStep_fresh_run`, `disclose_run`: the law of a step of the blind game
  where no label decides the answer (at a hash call that addresses no site the blind game is a lazy
  random oracle on the handler's cache).
* `blind_unflagged_le_lazy`, `lazy_le_blind` (fixed table), `real_le_blind_law`, and

      sites_lazy :  Pr[E, no flag | blind] ≤ Pr[E | real, lazy oracle]
                                           ≤ Pr[E, no flag | blind] + E[sum of rate over hash calls]

  for every `rate` that gives a query addressed to a site `v` at least `BlindSites.fee S v`, every
  adversary and every event `E` of its result.

No fixed residual function and no bridge between fresh samples and a shared lazy oracle is used: in
this game the blind handler is the only user of the residual oracle, and it never forwards an input
twice because it looks every input up in its own cache first.

What this file does NOT contain: that the labels computed by honest oracle calls ARE a uniform
planted table (`Sec/Circuit`); what a signature discloses and all-or-nothing for it
(`Sec/BlindDisclosure`); the layer-digest and message-digest classes (ODIG and MDIG are not sites:
here such a call is an ordinary residual call in both games); any other user of the oracle (honest
searches, programmed digest points): a game that has them must keep the invariant `Valid.cache`
itself, with `Coupled` as the composition tool.
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites
open ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound (disclosed AON overlay)

set_option backward.isDefEq.respectTransparency false

/-! ### Identical until a flag, in expectation form -/

section Coupling

variable {X Y : Type}

/-- A computation `B` (the blind side) is coupled with a computation `R` (the real side), up to the
flag `flag` and with the relation `rel` between outcomes: whatever is measured afterwards, namely a
quantity `φ` of the blind outcome that vanishes on flagged outcomes and a quantity `ψ` of the real
outcome that dominates `φ` at every pair of related outcomes, the mean of `φ` after `B` is at most
the mean of `ψ` after `R`.

This is the form in which "the two steps are the same function of the same sample unless the blind
step raises the flag" is consumed by an induction over a program: `φ` and `ψ` are the probabilities
of an event in the two continuations (`Coupled.seq`, `Coupled.probEvent_le`). -/
def Coupled (flag : X → Prop) (rel : X → Y → Prop) (B : ProbComp X) (R : ProbComp Y) : Prop :=
  ∀ (φ : X → ℝ≥0∞) (ψ : Y → ℝ≥0∞), (∀ x, flag x → φ x = 0) → (∀ x y, rel x y → φ x ≤ ψ y) →
    expectedValue B φ ≤ expectedValue R ψ

variable {flag : X → Prop} {rel : X → Y → Prop}

/-- Two fixed outcomes that are related. -/
theorem Coupled.of_rel {x : X} {y : Y} (h : rel x y) :
    Coupled flag rel (Pure.pure x) (Pure.pure y) := by
  intro φ ψ _ h1
  rw [expectedValue_pure, expectedValue_pure]
  exact h1 x y h

/-- A blind computation all of whose outcomes are flagged is coupled with anything. -/
theorem Coupled.of_flag {B : ProbComp X} {R : ProbComp Y} (h : ∀ x ∈ support B, flag x) :
    Coupled flag rel B R := by
  intro φ ψ h0 _
  exact le_trans (expectedValue_le_of_support (c := 0) fun x hx => (h0 x (h x hx)).le) zero_le

/-- **The same sample on both sides.** -/
theorem Coupled.bind_both {σ : Type} (S : ProbComp σ) {fB : σ → ProbComp X}
    {fR : σ → ProbComp Y} (h : ∀ x, Coupled flag rel (fB x) (fR x)) :
    Coupled flag rel (S >>= fB) (S >>= fR) := by
  intro φ ψ h0 h1
  rw [expectedValue_bind, expectedValue_bind]
  exact expectedValue_mono _ fun x => h x φ ψ h0 h1

/-- A sample on the blind side only. -/
theorem Coupled.bind_left {σ : Type} (S : ProbComp σ) {fB : σ → ProbComp X} {R : ProbComp Y}
    (h : ∀ x, Coupled flag rel (fB x) R) : Coupled flag rel (S >>= fB) R := by
  intro φ ψ h0 h1
  rw [expectedValue_bind]
  exact expectedValue_le_of_le _ fun x => h x φ ψ h0 h1

/-- **Sequential composition.** A coupled first step, then continuations that are coupled from
every pair of related outcomes; the continuation of a flagged blind outcome stays flagged. -/
theorem Coupled.seq {X' Y' : Type} {flag' : X' → Prop} {rel' : X' → Y' → Prop}
    {B : ProbComp X} {R : ProbComp Y} {fB : X → ProbComp X'} {fR : Y → ProbComp Y'}
    (h : Coupled flag rel B R)
    (hflag : ∀ x, flag x → ∀ z ∈ support (fB x), flag' z)
    (hk : ∀ x y, rel x y → Coupled flag' rel' (fB x) (fR y)) :
    Coupled flag' rel' (B >>= fB) (R >>= fR) := by
  intro φ ψ h0 h1
  rw [expectedValue_bind, expectedValue_bind]
  refine h _ _ (fun x hx => ?_) (fun x y hxy => hk x y hxy φ ψ h0 h1)
  exact le_antisymm (expectedValue_le_of_support fun z hz => (h0 z (hflag x hx z hz)).le) zero_le

/-- The images of two coupled computations are coupled, if the maps respect flags and relations.
(How a step on a part of a larger state is lifted to the larger state.) -/
theorem Coupled.image {X' Y' : Type} {flag' : X' → Prop} {rel' : X' → Y' → Prop}
    {B : ProbComp X} {R : ProbComp Y} (h : Coupled flag rel B R) (f : X → X') (k : Y → Y')
    (hf : ∀ x, flag x → flag' (f x)) (hr : ∀ x y, rel x y → rel' (f x) (k y)) :
    Coupled flag' rel' (f <$> B) (k <$> R) := by
  intro φ ψ h0 h1
  rw [expectedValue_map, expectedValue_map]
  exact h _ _ (fun x hx => h0 _ (hf x hx)) (fun x y hxy => h1 _ _ (hr x y hxy))

/-- A coupling holds for every larger flag and every weaker relation. -/
theorem Coupled.weaken {flag' : X → Prop} {rel' : X → Y → Prop} {B : ProbComp X}
    {R : ProbComp Y} (h : Coupled flag rel B R) (hf : ∀ x, flag x → flag' x)
    (hr : ∀ x y, rel x y → rel' x y) : Coupled flag' rel' B R :=
  fun φ ψ h0 h1 => h φ ψ (fun x hx => h0 x (hf x hx)) (fun x y hxy => h1 x y (hr x y hxy))

/-- **Events.** If the blind event `EB` never holds on a flagged outcome and implies the real event
`ER` at every pair of related outcomes, then `EB` is at most as likely after the blind computation
as `ER` after the real one. -/
theorem Coupled.probEvent_le {B : ProbComp X} {R : ProbComp Y} (h : Coupled flag rel B R)
    (EB : X → Prop) (ER : Y → Prop) (hflag : ∀ x, flag x → ¬ EB x)
    (hE : ∀ x y, rel x y → EB x → ER y) : Pr[EB | B] ≤ Pr[ER | R] := by
  classical
  have hB := expectedValue_ite_one B EB
  have hR := expectedValue_ite_one R ER
  rw [← hB, ← hR]
  refine h _ _ (fun x hx => if_neg (hflag x hx)) (fun x y hxy => ?_)
  by_cases hx : EB x
  · rw [if_pos hx, if_pos (hE x y hxy hx)]
  · rw [if_neg hx]
    exact zero_le

end Coupling

/-! ### The fresh-sampling semantics, one operation at a time -/

section Monitor

variable {D : Type} [DecidableEq D]

/-- One operation of a blind program under `monitor`: its answer, then the rest of the program from
the record and flag that `next` gives. -/
theorem monitor_ask_bind {β : Type} (g : Table D) (op : Op D)
    (f : (BlindSpec D).Range op → OracleComp (BlindSpec D) β) (st : Record D × Bool) :
    (simulateQ (monitor g) (ask op >>= f)).run st =
      answer g op >>= fun y => (simulateQ (monitor g) (f y)).run (BlindRates.next g op st y) := by
  unfold ask
  rw [run_simulateQ_query_bind, monitor_run, bind_map_left]

/-- **The flag is sticky** in the fresh-sampling semantics: a run that starts flagged ends
flagged. -/
theorem monitor_sticky {β : Type} (g : Table D) (p : OracleComp (BlindSpec D) β)
    (st : Record D × Bool) (h : st.2 = true) :
    ∀ z ∈ support ((simulateQ (monitor g) p).run st), z.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind op k ih =>
    intro z hz
    rw [run_simulateQ_query_bind, monitor_run, bind_map_left, mem_support_bind_iff] at hz
    obtain ⟨y, _, hz⟩ := hz
    exact ih y _ (next_flag g op st y h) z hz

/-- The table that `readInto` returns: the planted answers at the listed sites, the old entries
elsewhere. -/
def readTable (g : Table D) : List D → Table D → Table D
  | [], t => t
  | u :: us, t => readTable g us (Function.update t u (g u))

/-- The record and flag after the listed sites have been read. -/
def readState (g : Table D) : List D → Record D × Bool → Record D × Bool
  | [], st => st
  | u :: us, st => readState g us (BlindRates.next g (.reveal u) st (g u))

theorem readTable_apply (g : Table D) (us : List D) (t : Table D) (u : D) :
    readTable g us t u = if u ∈ us then g u else t u := by
  induction us generalizing t with
  | nil => simp [readTable]
  | cons u' us ih =>
    rw [readTable, ih]
    by_cases he : u = u'
    · subst he
      by_cases hm : u ∈ us <;> simp [hm]
    · simp [he]

/-- Reading labels under `monitor` draws nothing: the program continues with the table
`readTable` from the record `readState`. -/
theorem monitor_readInto_bind {β : Type} (g : Table D) (us : List D) (t : Table D)
    (f : Table D → OracleComp (BlindSpec D) β) (st : Record D × Bool) :
    (simulateQ (monitor g) (readInto us t >>= f)).run st =
      (simulateQ (monitor g) (f (readTable g us t))).run (readState g us st) := by
  induction us generalizing t st with
  | nil => simp only [readInto, readTable, readState, pure_bind]
  | cons u us ih =>
    rw [readInto, bind_assoc, monitor_ask_bind]
    show (Pure.pure (g u) : ProbComp _) >>= _ = _
    rw [pure_bind]
    exact ih _ _

variable {β Y : Type} {flag : β × (Record D × Bool) → Prop}
  {rel : β × (Record D × Bool) → Y → Prop} {g : Table D}

/-- The blind program reads a label: no sample, the record grows. -/
theorem Coupled.reveal {d : D} {f : BitVec 256 → OracleComp (BlindSpec D) β}
    {st : Record D × Bool} {R : ProbComp Y}
    (h : Coupled flag rel ((simulateQ (monitor g) (f (g d))).run
      (BlindRates.next g (.reveal d) st (g d))) R) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.reveal d) >>= f)).run st) R := by
  rw [monitor_ask_bind]
  show Coupled flag rel ((Pure.pure (g d) : ProbComp _) >>= _) R
  rw [pure_bind]
  exact h

/-- The blind program's silent guess: no sample, only the flag may change. -/
theorem Coupled.guess {d : D} {wd : Width} {x : BitVec wd.bits}
    {f : Unit → OracleComp (BlindSpec D) β} {st : Record D × Bool} {R : ProbComp Y}
    (h : Coupled flag rel ((simulateQ (monitor g) (f ())).run
      (BlindRates.next g (.guess d wd x) st ())) R) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.guess d wd x) >>= f)).run st) R := by
  rw [monitor_ask_bind]
  show Coupled flag rel ((Pure.pure () : ProbComp _) >>= _) R
  rw [pure_bind]
  exact h

/-- The blind program's silent pair guess: no sample, only the flag may change. -/
theorem Coupled.guess2 {d₁ d₂ : D} {wd : Width} {x₁ x₂ : BitVec wd.bits}
    {f : Unit → OracleComp (BlindSpec D) β} {st : Record D × Bool} {R : ProbComp Y}
    (h : Coupled flag rel ((simulateQ (monitor g) (f ())).run
      (BlindRates.next g (.guess2 d₁ d₂ wd x₁ x₂) st ())) R) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.guess2 d₁ d₂ wd x₁ x₂) >>= f)).run st) R := by
  rw [monitor_ask_bind]
  show Coupled flag rel ((Pure.pure () : ProbComp _) >>= _) R
  rw [pure_bind]
  exact h

/-- A coin on both sides. -/
theorem Coupled.coin {n : ℕ} {f : unifSpec.Range n → OracleComp (BlindSpec D) β}
    {st : Record D × Bool} {fR : unifSpec.Range n → ProbComp Y}
    (h : ∀ y, Coupled flag rel ((simulateQ (monitor g) (f y)).run st) (fR y)) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.coin n) >>= f)).run st)
      ((query (spec := unifSpec) n : ProbComp _) >>= fR) := by
  rw [monitor_ask_bind]
  exact Coupled.bind_both _ h

/-- An untested residual answer of the blind program against a fresh answer on the real side: the
same uniform sample. -/
theorem Coupled.raw {q : Query} {f : BitVec 256 → OracleComp (BlindSpec D) β}
    {st : Record D × Bool} {fR : BitVec 256 → ProbComp Y}
    (h : ∀ y, Coupled flag rel ((simulateQ (monitor g) (f y)).run st) (fR y)) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.raw q) >>= f)).run st)
      (($ᵗ BitVec 256) >>= fR) := by
  rw [monitor_ask_bind]
  exact Coupled.bind_both _ h

/-- A residual answer of the blind program tested against a planted answer, against a fresh answer
on the real side: the same uniform sample. -/
theorem Coupled.test {q : Query} {d : D} {wd : Width}
    {f : BitVec 256 → OracleComp (BlindSpec D) β} {st : Record D × Bool}
    {fR : BitVec 256 → ProbComp Y}
    (h : ∀ y, Coupled flag rel ((simulateQ (monitor g) (f y)).run
      (BlindRates.next g (.test q d wd) st y)) (fR y)) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.test q d wd) >>= f)).run st)
      (($ᵗ BitVec 256) >>= fR) := by
  rw [monitor_ask_bind]
  exact Coupled.bind_both _ h

/-- A residual answer of the blind program tested against an explicit target, against a fresh
answer on the real side: the same uniform sample. -/
theorem Coupled.testv {q : Query} {wd : Width} {target : BitVec wd.bits}
    {f : BitVec 256 → OracleComp (BlindSpec D) β} {st : Record D × Bool}
    {fR : BitVec 256 → ProbComp Y}
    (h : ∀ y, Coupled flag rel ((simulateQ (monitor g) (f y)).run
      (BlindRates.next g (.testv q wd target) st y)) (fR y)) :
    Coupled flag rel ((simulateQ (monitor g) (ask (.testv q wd target) >>= f)).run st)
      (($ᵗ BitVec 256) >>= fR) := by
  rw [monitor_ask_bind]
  exact Coupled.bind_both _ h

end Monitor

variable {S : SiteSystem} {Disc : Type}

/-! ### The real game against the lazy oracle -/

/-- The planted answer at an oracle input: at the honest input of a site for the table `g` (the
input addresses the site `v` and is `S.wire v g`) the planted answer `g v`; `none` at every other
input. -/
def planted (S : SiteSystem) (g : Table S.Site) (q : Query) : Option (BitVec 256) :=
  match S.addr q with
  | some v => if q = S.wire v g then some (g v) else none
  | none => none

theorem planted_none {g : Table S.Site} {q : Query} (h : S.addr q = none) :
    planted S g q = none := by
  simp only [planted, h]

theorem planted_hit {g : Table S.Site} {q : Query} {v : S.Site} (h : S.addr q = some v)
    (hq : q = S.wire v g) : planted S g q = some (g v) := by
  simp only [planted, h, if_pos hq]

theorem planted_miss {g : Table S.Site} {q : Query} {v : S.Site} (h : S.addr q = some v)
    (hq : q ≠ S.wire v g) : planted S g q = none := by
  simp only [planted, h, if_neg hq]

/-- An input has a planted answer exactly when it addresses a site and is the honest input of that
site, and the answer is the planted answer of the site. -/
theorem planted_eq_some_iff {g : Table S.Site} {q : Query} {y : BitVec 256} :
    planted S g q = some y ↔ ∃ v, S.addr q = some v ∧ q = S.wire v g ∧ g v = y := by
  constructor
  · intro h
    cases ha : S.addr q with
    | none => rw [planted_none ha] at h; cases h
    | some v =>
      by_cases hq : q = S.wire v g
      · rw [planted_hit ha hq] at h
        exact ⟨v, rfl, hq, Option.some.inj h⟩
      · rw [planted_miss ha hq] at h; cases h
  · rintro ⟨v, ha, hq, rfl⟩
    exact planted_hit ha hq

/-- Under the laws, the planted inputs are exactly the honest inputs of the sites that are not
sources, each with the planted answer of its site. -/
theorem planted_wire (hS : S.Laws) (g : Table S.Site) {v : S.Site} (hk : S.kind v ≠ .source) :
    planted S g (S.wire v g) = some (g v) :=
  planted_hit (hS.addr_wire v g hk) rfl

/-- The real oracle of `Sec/BlindSitesSound` for a fixed residual function is the planted answer
where there is one and the residual function elsewhere: `realLazy` below is that game with the
residual function replaced by the lazy random oracle. -/
theorem overlay_eq_planted (S : SiteSystem) (g : Table S.Site) (base0 : Hash) (q : Query) :
    overlay S g base0 q = (planted S g q).getD (base0 q) := by
  cases ha : S.addr q with
  | none => rw [BlindSitesSound.overlay_none ha, planted_none ha]; rfl
  | some v =>
    by_cases hq : q = S.wire v g
    · rw [BlindSitesSound.overlay_hit ha hq, planted_hit ha hq]; rfl
    · rw [BlindSitesSound.overlay_miss ha hq, planted_miss ha hq]; rfl

/-- **The real game of a system of sites against the lazy random oracle**, for the planted table
`g`. Coins are coins (forwarded as in the contract's world oracle); a hash call at a planted input
is answered by the planted table and leaves the oracle's cache alone; every other hash call is
answered by the contract's lazy random oracle `HashSpec.randomOracle` (a cached answer, or a fresh
uniform one that is then cached); a disclosure returns the 129 kept bits of the table at the sites
it shows; a node-label read returns the 128 kept bits of the table (`0` at a site that is not a node
label). -/
def realLazy (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) :
    QueryImpl (AdvSpec S Disc) (StateT (QueryCache HashSpec) ProbComp)
  | .inl (.inl n) => unifFwdImpl HashSpec n
  | .inl (.inr q) =>
      match planted S g q with
      | some y => pure y
      | none => HashSpec.randomOracle q
  | .inr (.inl d) => pure (fun u => if u ∈ slots d then some (low .w129 (g u)) else none)
  | .inr (.inr v) => pure (if S.width v = .w128 then low .w128 (g v) else (0 : BitVec 128))

/-- The law of the adversary's result in the real game: a uniform planted table, the lazy random
oracle from the empty cache. -/
noncomputable def realLaw (S : SiteSystem) (slots : Disc → Finset S.Site)
    [SampleableType (Table S.Site)] {α : Type} (a : OracleComp (AdvSpec S Disc) α) : ProbComp α :=
  ($ᵗ Table S.Site) >>= fun g => (simulateQ (realLazy S slots g) a).run' ∅

variable {slots : Disc → Finset S.Site} {g : Table S.Site}

/-- A coin of the real game: a coin; the cache is untouched. -/
theorem realLazy_coin (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) (n : ℕ)
    (cache : QueryCache HashSpec) :
    (realLazy S slots g (.inl (.inl n))).run cache =
      (query (spec := unifSpec) n : ProbComp _) >>= fun y => pure (y, cache) := by
  show (unifFwdImpl HashSpec n).run cache = _
  simp [unifFwdImpl, StateT.run_monadLift, bind_pure_comp]

/-- A hash call at a planted input: the planted answer; the cache is untouched. -/
theorem realLazy_planted {q : Query} {y : BitVec 256} (h : planted S g q = some y)
    (cache : QueryCache HashSpec) :
    (realLazy S slots g (.inl (.inr q))).run cache = pure (y, cache) := by
  simp only [realLazy, h]
  rfl

/-- A hash call elsewhere, already cached: the cached answer. -/
theorem realLazy_hit {q : Query} {y : BitVec 256} {cache : QueryCache HashSpec}
    (h : planted S g q = none) (hc : cache q = some y) :
    (realLazy S slots g (.inl (.inr q))).run cache = pure (y, cache) := by
  simp only [realLazy, h]
  rw [randomOracle.run_eq, hc]

/-- A hash call elsewhere, not cached: a fresh uniform answer, stored in the cache. -/
theorem realLazy_miss {q : Query} {cache : QueryCache HashSpec} (h : planted S g q = none)
    (hc : cache q = none) :
    (realLazy S slots g (.inl (.inr q))).run cache =
      ($ᵗ BitVec 256) >>= fun y => pure (y, cache.cacheQuery q y) := by
  simp only [realLazy, h]
  rw [randomOracle.run_eq, hc]

/-- A disclosure of the real game: the 129 kept bits of the table at the sites it shows; the cache
is untouched. -/
theorem realLazy_disclose (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    (d : Disc) (cache : QueryCache HashSpec) :
    (realLazy S slots g (.inr (.inl d))).run cache =
      pure (fun u => if u ∈ slots d then some (low .w129 (g u)) else none, cache) := rfl

/-- A node-label read of the real game: the 128 kept bits of the table; the cache is untouched. -/
theorem realLazy_node (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    (v : S.Site) (cache : QueryCache HashSpec) :
    (realLazy S slots g (.inr (.inr v))).run cache =
      pure (if S.width v = .w128 then low .w128 (g v) else (0 : BitVec 128), cache) := rfl

/-- The real game, one query of the adversary at a time. -/
theorem real_query_bind (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    {α : Type} (t : (AdvSpec S Disc).Domain)
    (k : (AdvSpec S Disc).Range t → OracleComp (AdvSpec S Disc) α) (cache : QueryCache HashSpec) :
    (simulateQ (realLazy S slots g)
        ((liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) >>= k)).run cache =
      (realLazy S slots g t).run cache >>= fun z =>
        (simulateQ (realLazy S slots g) (k z.1)).run z.2 := by
  rw [run_simulateQ_query_bind]

/-- The blind game, one query of the adversary at a time. -/
theorem blind_query_bind (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    {α : Type} (t : (AdvSpec S Disc).Domain)
    (k : (AdvSpec S Disc).Range t → OracleComp (AdvSpec S Disc) α) (s : State S)
    (st : Record S.Site × Bool) :
    (simulateQ (monitor g) ((simulateQ (handler S slots)
        ((liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) >>= k)).run s)).run st =
      (simulateQ (monitor g) ((handler S slots t).run s)).run st >>= fun z =>
        (simulateQ (monitor g) ((simulateQ (handler S slots) (k z.1.1)).run z.1.2)).run z.2 := by
  rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind]

/-! ### The blind game where no label is involved

At a hash call that addresses no site the blind game is a lazy random oracle on the handler's own
cache: a stored answer is returned, a new input gets a fresh uniform answer that is stored; the
record of read labels and the flag do not change. (These two equations are what an argument about
the fresh answers of such calls needs, e.g. for the layer-digest and message-digest classes, which
are not sites.) -/

/-- A hash step at a cached input returns the stored answer and changes nothing. -/
theorem hashStep_cached_run (g : Table S.Site) {q : Query} {y : BitVec 256} (s : State S)
    (st : Record S.Site × Bool) (hc : s.cache q = some y) :
    (simulateQ (monitor g) (hashStep S q s)).run st = pure ((y, s), st) := by
  simp only [hashStep, hc, simulateQ_pure, StateT.run_pure]

/-- A hash step at an uncached input that addresses no site draws a fresh uniform answer and
stores it; the record of read labels and the flag do not change. -/
theorem hashStep_fresh_run (g : Table S.Site) {q : Query} (s : State S)
    (st : Record S.Site × Bool) (ha : S.addr q = none) (hc : s.cache q = none) :
    (simulateQ (monitor g) (hashStep S q s)).run st =
      ($ᵗ BitVec 256) >>= fun y => pure ((y, s.store q y), st) := by
  simp only [hashStep, hc, ha, rawStore]
  rw [monitor_ask_bind]
  simp only [answer, BlindRates.next, simulateQ_pure, StateT.run_pure]
  rfl

/-- A disclosure step returns the 129 kept bits of the table at the sites the disclosure shows,
adds these sites to the disclosed set, and records the reads; it draws nothing. -/
theorem disclose_run (slots : Disc → Finset S.Site) (g : Table S.Site) (d : Disc) (s : State S)
    (st : Record S.Site × Bool) :
    (simulateQ (monitor g) (disclose S slots d s)).run st =
      pure ((fun u => if u ∈ slots d then some (low .w129 (g u)) else none,
        { s with base := s.base ∪ slots d }), readState g (slots d).toList st) := by
  unfold disclose
  rw [monitor_readInto_bind, simulateQ_pure, StateT.run_pure]
  have hfun : (fun u => if u ∈ slots d then
        some (low .w129 (readTable g (slots d).toList (fun _ => 0) u)) else none) =
      (fun u => if u ∈ slots d then some (low .w129 (g u)) else none) := by
    funext u
    by_cases hu : u ∈ slots d
    · simp only [if_pos hu, readTable_apply, if_pos (Finset.mem_toList.mpr hu)]
    · simp only [if_neg hu]
  rw [hfun]

/-- Reading labels does not change the flag. -/
theorem readState_flag {D : Type} [DecidableEq D] (g : Table D) (us : List D)
    (st : Record D × Bool) : (readState g us st).2 = st.2 := by
  induction us generalizing st with
  | nil => rfl
  | cons u us ih =>
    rw [readState, ih]
    obtain ⟨st1, b⟩ := st
    rfl

/-! ### The invariant of the coupling -/

/-- What holds of the blind game's state and of the record of read labels along the coupling. The
real game runs on the oracle cache `s.cache`: the two caches are one object. -/
structure Valid (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) (s : State S)
    (st : Record S.Site × Bool) : Prop where
  /-- No stored answer sits at a planted input: the real game answers every cached input from the
  cache. -/
  cache : ∀ q, s.cache q ≠ none → planted S g q = none
  /-- The closure discipline of `Sec/BlindSites`: every slot site whose label has been read is in
  the closure of the disclosed set. -/
  disc : Disciplined S s st
  /-- The disclosed set is what a list of disclosures shows. -/
  hist : ∃ ds : List Disc, s.base = disclosed slots ds

variable {s : State S} {st : Record S.Site × Bool}

theorem valid_init (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) :
    Valid S slots g (State.init S) (fun _ => none, false) :=
  ⟨by simp [State.init], fun _ _ hne => absurd rfl hne, ⟨[], rfl⟩⟩

/-- Storing an answer at an input that is not planted. -/
theorem Valid.store (h : Valid S slots g s st) {q : Query} (hq : planted S g q = none)
    (y : BitVec 256) : Valid S slots g (s.store q y) st := by
  refine ⟨?_, h.disc, h.hist⟩
  intro q' hq'
  by_cases he : q' = q
  · subst he
    exact hq
  · exact h.cache q' (by simpa [State.store, QueryCache.cacheQuery_of_ne _ _ he] using hq')

/-- An operation that reads readable labels only keeps the invariant. -/
theorem Valid.next (h : Valid S slots g s st) (op : Op S.Site)
    (y : (BlindSpec S.Site).Range op) (hop : ∀ u, op = .reveal u → Readable S s.base u) :
    Valid S slots g s (BlindRates.next g op st y) :=
  ⟨h.cache, h.disc.next g op y hop, h.hist⟩

/-- Reading readable labels keeps the invariant. -/
theorem Valid.readState (h : Valid S slots g s st) (us : List S.Site)
    (hr : ∀ u ∈ us, Readable S s.base u) : Valid S slots g s (readState g us st) := by
  induction us generalizing st with
  | nil => exact h
  | cons u us ih =>
    exact ih (h.next (.reveal u) (g u) (fun u' he => by cases he; exact hr u List.mem_cons_self))
      (fun u' hu' => hr u' (List.mem_cons_of_mem _ hu'))

/-- A disclosure: the disclosed set grows by what it shows. -/
theorem Valid.disclose (h : Valid S slots g s st) (d : Disc) :
    Valid S slots g { s with base := s.base ∪ slots d } st := by
  refine ⟨h.cache,
    h.disc.mono (s' := { s with base := s.base ∪ slots d }) Finset.subset_union_left, ?_⟩
  obtain ⟨ds, hds⟩ := h.hist
  exact ⟨d :: ds, by
    show s.base ∪ slots d = disclosed slots ds ∪ slots d
    rw [hds]⟩

/-- Under all-or-nothing, in a valid state a tuple site does not have exactly one parent that is
not readable. -/
theorem Valid.hidden_ne_single (hS : S.Laws) (hA : AON S slots) (h : Valid S slots g s st)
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
    rw [← BlindSitesSound.hiddenParents_eq_filter (hS.tuple_parents v hk) p hp, ← hds, hh] at h2
    simp at h2
  exact key _ (hA ds v hk hnot) fun u' => by simp only [decide_eq_true_eq]

/-! ### Coupled steps of the site game -/

/-- A blind outcome (result and state, record and flag) is flagged. -/
abbrev Flagged {β σ D : Type} (z : (β × σ) × (Record D × Bool)) : Prop := z.2.2 = true

/-- The real outcome (result, oracle cache) that matches a blind outcome: the blind state satisfies
the invariant, the results are equal, and the oracle's cache is the handler's cache. -/
def Matches (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site) {β : Type}
    (z : (β × State S) × (Record S.Site × Bool)) (y : β × QueryCache HashSpec) : Prop :=
  Valid S slots g z.1.2 z.2 ∧ y = (z.1.1, z.1.2.cache)

/-- `Matches`, and a condition `F` on the final state of the blind game. (How a fact about the state
that every unflagged step preserves is carried along the coupling: `Terminal` below.) -/
def MatchesF (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    (F : State S → Prop) {β : Type} (z : (β × State S) × (Record S.Site × Bool))
    (y : β × QueryCache HashSpec) : Prop :=
  Matches S slots g z y ∧ F z.1.2

section Steps

variable {β : Type} {F : State S → Prop}

/-- The blind step is over: same result, same cache, valid state, and the condition on the final
state holds. -/
theorem coupled_doneF {x : β} (h : Valid S slots g s st) (hF : F s) :
    Coupled Flagged (MatchesF S slots g F)
      ((simulateQ (monitor g) (pure (x, s) : Prog S (β × State S))).run st)
      (pure (x, s.cache)) := by
  rw [simulateQ_pure, StateT.run_pure]
  exact Coupled.of_rel ⟨⟨h, rfl⟩, hF⟩

/-- A blind program that starts flagged is coupled with anything, for any relation. -/
theorem coupled_flagged {Y : Type} {rel : (β × State S) × (Record S.Site × Bool) → Y → Prop}
    {p : Prog S (β × State S)} {R : ProbComp Y} (h : st.2 = true) :
    Coupled Flagged rel ((simulateQ (monitor g) p).run st) R :=
  Coupled.of_flag fun z hz => monitor_sticky g p st h z hz

/-- An untested fresh answer at an uncached input that is not planted: the same sample in both
games, stored in both caches. -/
theorem rawStore_coupledF {q : Query} (h : Valid S slots g s st) (hp : planted S g q = none)
    (hc : s.cache q = none) (hF : ∀ y, F (s.store q y)) :
    Coupled Flagged (MatchesF S slots g F) ((simulateQ (monitor g) (rawStore q s)).run st)
      ((realLazy S slots g (.inl (.inr q))).run s.cache) := by
  unfold rawStore
  rw [realLazy_miss hp hc]
  exact Coupled.raw fun y => coupled_doneF (h.store hp y) (hF y)

/-- A tested fresh answer at an uncached input that is not planted: the same sample in both games,
stored in both caches. An answer with the kept bits of the label of `v` raises the flag; the
condition on the final state is asked for the other answers only. -/
theorem testStore_coupledF {q : Query} {v : S.Site} (h : Valid S slots g s st)
    (hp : planted S g q = none) (hc : s.cache q = none)
    (hF : ∀ y, low (S.width v) y ≠ low (S.width v) (g v) → F (s.store q y)) :
    Coupled Flagged (MatchesF S slots g F) ((simulateQ (monitor g) (testStore S q v s)).run st)
      ((realLazy S slots g (.inl (.inr q))).run s.cache) := by
  unfold testStore
  rw [realLazy_miss hp hc]
  refine Coupled.test fun y => ?_
  by_cases hit : low (S.width v) y = low (S.width v) (g v)
  · refine coupled_flagged ?_
    obtain ⟨st1, b⟩ := st
    simp [BlindRates.next, hit]
  · exact coupled_doneF ((h.store hp y).next _ _ (fun _ he => nomatch he)) (hF y hit)

/-- **Read and compare.** Under the laws of the system, at an uncached query addressed to a site
whose parents are all readable, from a valid state: the table the handler reads agrees with `g` on
the parents, so its comparison decides whether the input is planted (`wire_local`); on equality both
games answer the planted label (the site is in the closure by the closure rule), otherwise both draw
the same fresh answer. -/
theorem readCompare_coupledF (hS : S.Laws) {q : Query} {v : S.Site} (h : Valid S slots g s st)
    (ha : S.addr q = some v) (hr : ∀ u ∈ S.parents v, Readable S s.base u)
    (hc : s.cache q = none) (hF1 : q = S.wire v g → F s)
    (hF2 : q ≠ S.wire v g → ∀ y, low (S.width v) y ≠ low (S.width v) (g v) → F (s.store q y)) :
    Coupled Flagged (MatchesF S slots g F) ((simulateQ (monitor g) (readCompare S q v s)).run st)
      ((realLazy S slots g (.inl (.inr q))).run s.cache) := by
  unfold readCompare
  rw [monitor_readInto_bind]
  have hw : S.wire v (readTable g (S.parents v) (fun _ => 0)) = S.wire v g :=
    hS.wire_local v _ g fun u hu => by rw [readTable_apply, if_pos hu]
  have h1 : Valid S slots g s (readState g (S.parents v) st) := h.readState _ hr
  by_cases heq : q = S.wire v (readTable g (S.parents v) (fun _ => 0))
  · rw [if_pos heq, realLazy_planted (planted_hit ha (heq.trans hw))]
    refine Coupled.reveal (coupled_doneF (h1.next _ _ ?_) (hF1 (heq.trans hw)))
    intro u he
    cases he
    exact Readable.of_pub (Pub.of_readable (hS.addr_not_source q v ha) hr)
  · rw [if_neg heq]
    exact testStore_coupledF h1 (planted_miss ha fun hq => heq (hq.trans hw.symm)) hc
      (hF2 fun hq => heq (hq.trans hw.symm))

/-- **A hash call addressed to a site.** Under the laws of the system and all-or-nothing, from a
valid state, `siteStep` at an uncached query addressed to `v` is coupled with the real game's
answer. At a step or tuple site with a parent that is not readable the handler answers blind: if the
query is the honest input of the site, its value fields are the hidden labels (`field_wire`), the
guessed parents are unread (`Valid.disc`), at a tuple site there are two different ones (`AON`,
`parents_nodup`), and the silent guess raises the flag; otherwise the input is not planted and both
games draw the same fresh answer. So an unflagged outcome is one of two: the query is the honest
input of `v`, every parent of `v` is readable and the state is unchanged (`hF1`); or the query is
not the honest input and the stored answer does not have the kept bits of the label (`hF2`). -/
theorem siteStep_coupledF (hS : S.Laws) (hA : AON S slots) {q : Query} {v : S.Site}
    (h : Valid S slots g s st) (ha : S.addr q = some v) (hc : s.cache q = none)
    (hF1 : q = S.wire v g → (∀ u ∈ S.parents v, Readable S s.base u) → F s)
    (hF2 : q ≠ S.wire v g → ∀ y, low (S.width v) y ≠ low (S.width v) (g v) → F (s.store q y)) :
    Coupled Flagged (MatchesF S slots g F) ((simulateQ (monitor g) (siteStep S q v s)).run st)
      ((realLazy S slots g (.inl (.inr q))).run s.cache) := by
  unfold siteStep
  cases hk : S.kind v with
  | source => exact absurd hk (hS.addr_not_source q v ha)
  | node =>
    have hr : ∀ u ∈ S.parents v, Readable S s.base u :=
      fun u hu => Or.inl (hS.node_parents v hk u hu)
    exact readCompare_coupledF hS h ha hr hc (fun hq => hF1 hq hr) hF2
  | step =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil =>
      have hr := hiddenParents_eq_nil.mp hh
      exact readCompare_coupledF hS h ha hr hc (fun hq => hF1 hq hr) hF2
    | cons u rest =>
      dsimp only
      have hu : u ∈ hiddenParents S s.base v := by
        rw [hh]
        exact List.mem_cons_self
      obtain ⟨hw, hp⟩ := slot_of_mem_hiddenParents hu
      refine Coupled.guess ?_
      by_cases hq : q = S.wire v g
      · refine coupled_flagged ?_
        have hread : st.1 u = none := by
          by_contra hne
          exact hp (h.disc u hw hne)
        have hf : S.field q u = low .w129 (g u) := by
          rw [hq]
          exact hS.field_wire v g u (mem_hiddenParents.mp hu).1 hw
        obtain ⟨st1, b⟩ := st
        simp only at hread
        simp [BlindRates.next, hread, hf]
      · exact testStore_coupledF (h.next _ _ (fun _ he => nomatch he)) (planted_miss ha hq) hc
          (hF2 hq)
  | tuple =>
    dsimp only
    cases hh : hiddenParents S s.base v with
    | nil =>
      have hr := hiddenParents_eq_nil.mp hh
      exact readCompare_coupledF hS h ha hr hc (fun hq => hF1 hq hr) hF2
    | cons u₁ rest =>
      cases rest with
      | nil => exact absurd hh (h.hidden_ne_single hS hA hk u₁)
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
        refine Coupled.guess2 ?_
        by_cases hq : q = S.wire v g
        · refine coupled_flagged ?_
          have hread₁ : st.1 u₁ = none := by
            by_contra hne'
            exact hp₁ (h.disc u₁ hw₁ hne')
          have hread₂ : st.1 u₂ = none := by
            by_contra hne'
            exact hp₂ (h.disc u₂ hw₂ hne')
          have hf₁ : S.field q u₁ = low .w129 (g u₁) := by
            rw [hq]
            exact hS.field_wire v g u₁ (mem_hiddenParents.mp hu₁).1 hw₁
          have hf₂ : S.field q u₂ = low .w129 (g u₂) := by
            rw [hq]
            exact hS.field_wire v g u₂ (mem_hiddenParents.mp hu₂).1 hw₂
          obtain ⟨st1, b⟩ := st
          simp only at hread₁ hread₂
          simp [BlindRates.next, hread₁, hread₂, hf₁, hf₂, hne]
        · exact testStore_coupledF (h.next _ _ (fun _ he => nomatch he)) (planted_miss ha hq) hc
            (hF2 hq)

/-- **A hash step, with a condition on the final state.** Under the laws of the system and
all-or-nothing, from a valid state, one hash step of the blind handler in the fresh-sampling
semantics is coupled with the real game's answer from the lazy oracle on the handler's cache. An
unflagged outcome is one of four, and the condition `F` is asked of the final state in each:
* cached (`hFc`): both return the stored answer (a cached input is not planted); state unchanged;
* the query addresses no site (`hFn`): both draw the same fresh answer and store it;
* the query is the honest input of a site whose parents are all readable (`hF1`): both return the
  planted label; state unchanged;
* the query addresses a site and is not its honest input (`hF2`): both draw the same fresh answer,
  which does not have the kept bits of the label of the site, and store it. -/
theorem hash_coupledF (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) (q : Query)
    (s : State S) (st : Record S.Site × Bool) (h : Valid S slots g s st)
    (hFc : ∀ y, s.cache q = some y → F s) (hFn : S.addr q = none → ∀ y, F (s.store q y))
    (hF1 : ∀ v, S.addr q = some v → q = S.wire v g →
      (∀ u ∈ S.parents v, Readable S s.base u) → F s)
    (hF2 : ∀ v, S.addr q = some v → q ≠ S.wire v g →
      ∀ y, low (S.width v) y ≠ low (S.width v) (g v) → F (s.store q y)) :
    Coupled Flagged (MatchesF S slots g F) ((simulateQ (monitor g) (hashStep S q s)).run st)
      ((realLazy S slots g (.inl (.inr q))).run s.cache) := by
  unfold hashStep
  cases hc : s.cache q with
  | some y =>
    rw [realLazy_hit (h.cache q (by simp [hc])) hc]
    exact coupled_doneF h (hFc y hc)
  | none =>
    cases ha : S.addr q with
    | none => exact rawStore_coupledF h (planted_none ha) hc (hFn ha)
    | some v => exact siteStep_coupledF hS hA h ha hc (hF1 v ha) (hF2 v ha)

/-- **A disclosure step.** Both games return the 129 kept bits of the table at the sites the
disclosure shows; these sites join the disclosed set. -/
theorem disclose_coupledF (g : Table S.Site) (d : Disc) (s : State S)
    (st : Record S.Site × Bool) (h : Valid S slots g s st)
    (hF : F { s with base := s.base ∪ slots d }) :
    Coupled Flagged (MatchesF S slots g F)
      ((simulateQ (monitor g) (disclose S slots d s)).run st)
      ((realLazy S slots g (.inr (.inl d))).run s.cache) := by
  rw [disclose_run, realLazy_disclose]
  exact Coupled.of_rel ⟨⟨(h.disclose d).readState _ fun u hu =>
    Readable.of_pub (Pub.base (Finset.mem_union_right _ (Finset.mem_toList.mp hu))), rfl⟩, hF⟩

/-- **A node-label read.** Both games return the 128 kept bits of the table. -/
theorem nodeRead_coupledF (g : Table S.Site) (v : S.Site) (s : State S)
    (st : Record S.Site × Bool) (h : Valid S slots g s st) (hF : F s) :
    Coupled Flagged (MatchesF S slots g F) ((simulateQ (monitor g) (nodeRead S v s)).run st)
      ((realLazy S slots g (.inr (.inr v))).run s.cache) := by
  unfold nodeRead
  rw [realLazy_node]
  by_cases hw : S.width v = .w128
  · rw [if_pos hw, if_pos hw]
    exact Coupled.reveal
      (coupled_doneF (h.next _ _ (fun u he => by cases he; exact Or.inl hw)) hF)
  · rw [if_neg hw, if_neg hw]
    exact coupled_doneF h hF

/-- **A coin step.** The same coin in both games. -/
theorem coin_coupledF (g : Table S.Site) (n : ℕ) (s : State S) (st : Record S.Site × Bool)
    (h : Valid S slots g s st) (hF : F s) :
    Coupled Flagged (MatchesF S slots g F)
      ((simulateQ (monitor g) ((handler S slots (.inl (.inl n))).run s)).run st)
      ((realLazy S slots g (.inl (.inl n))).run s.cache) := by
  rw [realLazy_coin]
  exact Coupled.coin (f := fun y => pure (y, s)) fun y => coupled_doneF h hF

/-- **A hash step.** `hash_coupledF` with no condition on the final state. -/
theorem hash_coupled (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) (q : Query)
    (s : State S) (st : Record S.Site × Bool) (h : Valid S slots g s st) :
    Coupled Flagged (Matches S slots g) ((simulateQ (monitor g) (hashStep S q s)).run st)
      ((realLazy S slots g (.inl (.inr q))).run s.cache) :=
  (hash_coupledF (F := fun _ => True) hS hA g q s st h (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)).weaken
    (fun _ h => h) (fun _ _ h => h.1)

/-- **One step of the handler** is coupled with one step of the real game on the handler's cache,
under the laws of the system and all-or-nothing. -/
theorem step_coupled (hS : S.Laws) (hA : AON S slots) (g : Table S.Site)
    (t : (AdvSpec S Disc).Domain) (s : State S) (st : Record S.Site × Bool)
    (h : Valid S slots g s st) :
    Coupled Flagged (Matches S slots g)
      ((simulateQ (monitor g) ((handler S slots t).run s)).run st)
      ((realLazy S slots g t).run s.cache) := by
  rcases t with (n | q) | (d | v)
  · exact (coin_coupledF (F := fun _ => True) g n s st h trivial).weaken (fun _ h => h)
      (fun _ _ h => h.1)
  · exact hash_coupled hS hA g q { s with probes := q :: s.probes } st ⟨h.cache, h.disc, h.hist⟩
  · exact (disclose_coupledF (F := fun _ => True) g d s st h trivial).weaken (fun _ h => h)
      (fun _ _ h => h.1)
  · exact (nodeRead_coupledF (F := fun _ => True) g v s st h trivial).weaken (fun _ h => h)
      (fun _ _ h => h.1)

end Steps

/-! ### What an unflagged run leaves behind

Three facts about the state of the blind game that every unflagged step preserves. They are what the
terminal step needs of the hash calls of an unflagged run, for the site classes: no stored answer is
a second preimage, the honest input of a site was asked only while the parents of the site were
readable (no guess of a hidden label went unflagged), and every logged call has its answer in the
planted table or in the cache. -/

/-- No stored answer at an input addressed to a site has the kept bits of the label of the site. -/
def Tested (S : SiteSystem) (g : Table S.Site) (s : State S) : Prop :=
  ∀ q y v, s.cache q = some y → S.addr q = some v → low (S.width v) y ≠ low (S.width v) (g v)

/-- Every logged hash call that is the honest input of a site was made while every parent of the
site was readable (hence is readable now: the disclosed set only grows). -/
def Clean (S : SiteSystem) (g : Table S.Site) (s : State S) : Prop :=
  ∀ q ∈ s.probes, ∀ v, S.addr q = some v → q = S.wire v g → ∀ u ∈ S.parents v, Readable S s.base u

/-- Every logged hash call that is not at a planted input has a stored answer. -/
def Logged (S : SiteSystem) (g : Table S.Site) (s : State S) : Prop :=
  ∀ q ∈ s.probes, planted S g q = none → s.cache q ≠ none

/-- What an unflagged run leaves behind: `Tested`, `Clean` and `Logged`. -/
structure Terminal (S : SiteSystem) (g : Table S.Site) (s : State S) : Prop where
  /-- No stored answer is a second preimage. -/
  tested : Tested S g s
  /-- No honest input of a site was asked with a parent that was not readable. -/
  clean : Clean S g s
  /-- Every logged call has its answer in the planted table or in the cache. -/
  logged : Logged S g s

theorem terminal_init (S : SiteSystem) (g : Table S.Site) : Terminal S g (State.init S) :=
  ⟨fun q y v h => by simp [State.init] at h, fun q h => by simp [State.init] at h,
    fun q h => by simp [State.init] at h⟩

private theorem logged_store {s : State S} {q : Query} (y : BitVec 256)
    (hL : ∀ q' ∈ s.probes, q' ≠ q → planted S g q' = none → s.cache q' ≠ none) :
    Logged S g (s.store q y) := by
  intro q' hq' hp
  by_cases he : q' = q
  · subst he
    simp [State.store]
  · have h1 := hL q' hq' he hp
    simpa [State.store, QueryCache.cacheQuery_of_ne _ _ he] using h1

private theorem tested_store {s : State S} {q : Query} {y : BitVec 256} (hT : Tested S g s)
    (hy : ∀ v, S.addr q = some v → low (S.width v) y ≠ low (S.width v) (g v)) :
    Tested S g (s.store q y) := by
  intro q' y' v hc ha
  by_cases he : q' = q
  · subst he
    have hyy : y = y' := by simpa [State.store] using hc
    exact hyy ▸ hy v ha
  · exact hT q' y' v (by simpa [State.store, QueryCache.cacheQuery_of_ne _ _ he] using hc) ha

/-- **One step of the handler keeps `Terminal`** on its unflagged outcomes: `step_coupled` with the
three facts carried along. -/
theorem step_terminal (hS : S.Laws) (hA : AON S slots) (g : Table S.Site)
    (t : (AdvSpec S Disc).Domain) (s : State S) (st : Record S.Site × Bool)
    (h : Valid S slots g s st) (hT : Terminal S g s) :
    Coupled Flagged (MatchesF S slots g (Terminal S g))
      ((simulateQ (monitor g) ((handler S slots t).run s)).run st)
      ((realLazy S slots g t).run s.cache) := by
  rcases t with (n | q) | (d | v)
  · exact coin_coupledF g n s st h hT
  · have hlog : ∀ y, Logged S g (State.store { s with probes := q :: s.probes } q y) :=
      fun y => logged_store y fun q' hq' hne hp => by
        rcases List.mem_cons.mp hq' with he | hq'
        · exact absurd he hne
        · exact hT.logged q' hq' hp
    refine hash_coupledF hS hA g q { s with probes := q :: s.probes } st
      ⟨h.cache, h.disc, h.hist⟩ ?_ ?_ ?_ ?_
    · intro y hc
      refine ⟨hT.tested, fun q' hq' v ha hw => ?_, fun q' hq' hp => ?_⟩
      · rcases List.mem_cons.mp hq' with he | hq'
        · subst he
          have hpl := h.cache q' (by rw [hc]; simp)
          rw [planted_hit ha hw] at hpl
          cases hpl
        · exact hT.clean q' hq' v ha hw
      · rcases List.mem_cons.mp hq' with he | hq'
        · subst he
          rw [hc]
          simp
        · exact hT.logged q' hq' hp
    · intro ha y
      refine ⟨tested_store hT.tested (fun v ha' => by rw [ha] at ha'; cases ha'),
        fun q' hq' v ha' hw => ?_, hlog y⟩
      rcases List.mem_cons.mp hq' with he | hq'
      · subst he
        rw [ha] at ha'
        cases ha'
      · exact hT.clean q' hq' v ha' hw
    · intro v ha hw hr
      refine ⟨hT.tested, fun q' hq' v' ha' hw' => ?_, fun q' hq' hp => ?_⟩
      · rcases List.mem_cons.mp hq' with he | hq'
        · subst he
          rw [ha] at ha'
          cases ha'
          exact hr
        · exact hT.clean q' hq' v' ha' hw'
      · rcases List.mem_cons.mp hq' with he | hq'
        · subst he
          rw [planted_hit ha hw] at hp
          cases hp
        · exact hT.logged q' hq' hp
    · intro v ha hne y hy
      refine ⟨tested_store hT.tested (fun v' ha' => by rw [ha] at ha'; cases ha'; exact hy),
        fun q' hq' v' ha' hw' => ?_, hlog y⟩
      rcases List.mem_cons.mp hq' with he | hq'
      · subst he
        rw [ha] at ha'
        cases ha'
        exact absurd hw' hne
      · exact hT.clean q' hq' v' ha' hw'
  · refine disclose_coupledF g d s st h ⟨hT.tested, fun q hq v ha hw u hu => ?_, hT.logged⟩
    exact (hT.clean q hq v ha hw u hu).mono Finset.subset_union_left
  · exact nodeRead_coupledF g v s st h hT

/-! ### Identical until the flag -/

/-- **The two games are coupled.** Under the laws of the system and all-or-nothing, for a fixed
planted table, from every valid state: the blind game in the fresh-sampling semantics and the real
game against the lazy random oracle started on the handler's cache are identical until the silent
flag, with the invariant `Valid` and equal results and caches at the end of every unflagged run. -/
theorem run_coupled (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (s : State S) (st : Record S.Site × Bool)
    (h : Valid S slots g s st) :
    Coupled Flagged (Matches S slots g)
      ((simulateQ (monitor g) ((simulateQ (handler S slots) a).run s)).run st)
      ((simulateQ (realLazy S slots g) a).run s.cache) := by
  induction a using OracleComp.inductionOn generalizing s st with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact Coupled.of_rel ⟨h, rfl⟩
  | query_bind t k ih =>
    rw [blind_query_bind, real_query_bind]
    refine Coupled.seq (step_coupled hS hA g t s st h)
      (fun x hx z hz => monitor_sticky g _ x.2 hx z hz) ?_
    rintro x y ⟨hv, rfl⟩
    exact ih x.1.1 x.1.2 x.2 hv

/-- **The two games are coupled, and an unflagged run leaves `Terminal` behind.** `run_coupled`
with the three facts of `Terminal` carried along: at the end of every unflagged run of the blind
game, no stored answer is a second preimage, no honest input of a site was asked with a parent that
was not readable, and every logged call has its answer in the planted table or in the cache. -/
theorem run_terminal (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (s : State S) (st : Record S.Site × Bool)
    (h : Valid S slots g s st) (hT : Terminal S g s) :
    Coupled Flagged (MatchesF S slots g (Terminal S g))
      ((simulateQ (monitor g) ((simulateQ (handler S slots) a).run s)).run st)
      ((simulateQ (realLazy S slots g) a).run s.cache) := by
  induction a using OracleComp.inductionOn generalizing s st with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact Coupled.of_rel ⟨⟨h, rfl⟩, hT⟩
  | query_bind t k ih =>
    rw [blind_query_bind, real_query_bind]
    refine Coupled.seq (step_terminal hS hA g t s st h hT)
      (fun x hx z hz => monitor_sticky g _ x.2 hx z hz) ?_
    rintro x y ⟨⟨hv, rfl⟩, hT'⟩
    exact ih x.1.1 x.1.2 x.2 hv hT'

/-- The unflagged part of the blind game is dominated by the real game against the lazy oracle,
from every valid state (the lazy oracle starts on the handler's cache). -/
theorem blind_unflagged_le_lazy_from (hS : S.Laws) (hA : AON S slots) (g : Table S.Site)
    {α : Type} (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) (s : State S)
    (st : Record S.Site × Bool) (h : Valid S slots g s st) :
    Pr[fun z => E z.1.1 ∧ z.2.2 = false |
        (simulateQ (monitor g) ((simulateQ (handler S slots) a).run s)).run st] ≤
      Pr[E | (simulateQ (realLazy S slots g) a).run' s.cache] := by
  rw [StateT.run'_eq, probEvent_map]
  refine (run_coupled hS hA g a s st h).probEvent_le _ _ (fun x hx hE => ?_)
    (fun x y hxy hE => ?_)
  · have hx' : x.2.2 = true := hx
    rw [hx'] at hE
    exact absurd hE.2 (by simp)
  · obtain ⟨_, rfl⟩ := hxy
    exact hE.1

private theorem le_of_compl_le {a b c d : ℝ≥0∞} (hab : a + b = 1) (hcd : c + d = 1)
    (h : d ≤ b) : a ≤ c := by
  have hb : b ≠ ⊤ := fun hb => by simp [hb] at hab
  have hd : d ≠ ⊤ := fun hd => by simp [hd] at hcd
  rw [ENNReal.eq_sub_of_add_eq hb hab, ENNReal.eq_sub_of_add_eq hd hcd]
  exact tsub_le_tsub_left h 1

/-- Every event of the real game against the lazy oracle is, in the blind game, that event or the
silent flag, from every valid state. (The unflagged half applied to the complement of the event:
neither game fails.) -/
theorem lazy_le_blind_from (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) (s : State S)
    (st : Record S.Site × Bool) (h : Valid S slots g s st) :
    Pr[E | (simulateQ (realLazy S slots g) a).run' s.cache] ≤
      Pr[fun z => E z.1.1 ∨ z.2.2 = true |
        (simulateQ (monitor g) ((simulateQ (handler S slots) a).run s)).run st] := by
  have hR := probEvent_compl ((simulateQ (realLazy S slots g) a).run' s.cache) E
  have hB := probEvent_compl
    ((simulateQ (monitor g) ((simulateQ (handler S slots) a).run s)).run st)
    (fun z => E z.1.1 ∨ z.2.2 = true)
  rw [probFailure_eq_zero, tsub_zero] at hR hB
  refine le_of_compl_le hR hB ?_
  refine le_trans (le_of_eq (probEvent_ext fun z _ => ?_))
    (blind_unflagged_le_lazy_from hS hA g a (fun x => ¬ E x) s st h)
  simp

/-- **Identical until the flag, second half.** Under the laws of the system and all-or-nothing, for
a fixed planted table, an event of the adversary's result that occurs in the blind game
(fresh-sampling semantics) without the flag occurs in the real game against the lazy random oracle
at least as often. -/
theorem blind_unflagged_le_lazy (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[fun z => E z.1.1 ∧ z.2.2 = false |
        (simulateQ (monitor g) (run S slots a)).run (fun _ => none, false)] ≤
      Pr[E | (simulateQ (realLazy S slots g) a).run' ∅] :=
  blind_unflagged_le_lazy_from hS hA g a E (State.init S) (fun _ => none, false)
    (valid_init S slots g)

/-- **Identical until the flag, first half.** Under the laws of the system and all-or-nothing, for
a fixed planted table, every event of the adversary's result in the real game against the lazy
random oracle is, in the blind game (fresh-sampling semantics), that event or the silent flag. -/
theorem lazy_le_blind (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[E | (simulateQ (realLazy S slots g) a).run' ∅] ≤
      Pr[fun z => E z.1.1 ∨ z.2.2 = true |
        (simulateQ (monitor g) (run S slots a)).run (fun _ => none, false)] :=
  lazy_le_blind_from hS hA g a E (State.init S) (fun _ => none, false) (valid_init S slots g)

/-! ### The statement about the lazy oracle -/

section Law

variable [SampleableType (Table S.Site)]

/-- **The real game is the blind game or its flag** (uniform planted table). Under the laws of the
system and all-or-nothing, every event of the adversary's result in the real game against the lazy
random oracle is, in the blind game, that event or the silent flag. -/
theorem real_le_blind_law (hS : S.Laws) (hA : AON S slots) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[E | realLaw S slots a] ≤ Pr[fun z => E z.1.1 ∨ z.2.2 = true | law S slots a] := by
  unfold realLaw law
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  exact expectedValue_mono _ fun g => lazy_le_blind hS hA g a E

/-- The unflagged blind game is dominated by the real game (uniform planted table). -/
theorem blind_unflagged_le_real_law (hS : S.Laws) (hA : AON S slots) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] ≤ Pr[E | realLaw S slots a] := by
  unfold realLaw law
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  exact expectedValue_mono _ fun g => blind_unflagged_le_lazy hS hA g a E

/-- **A system of sites against the lazy random oracle.** Assume the laws of the system and
all-or-nothing of the disclosures, and let `rate` give every query addressed to a site `v` at least
`fee S v` (step: `2^-129 + 2^-(width v)`; tuple: `2^-258 + 2^-(width v)`; node-input:
`2^-(width v)`). For every adversary (coins, hash calls, adaptive disclosures and node-label reads)
and every event `E` of its result: the probability of `E` in the real game (uniform planted table
at the honest inputs of the sites, the contract's lazy random oracle everywhere else) is at most its
probability in the unflagged blind game plus the expected sum of `rate` over the adversary's hash
calls in the blind game, and at least its probability in the unflagged blind game. -/
theorem sites_lazy (hS : S.Laws) (hA : AON S slots) (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[E | realLaw S slots a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] +
          expectedValue (law S slots a) (fun z => (z.1.2.probes.map rate).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] ≤ Pr[E | realLaw S slots a] := by
  refine ⟨?_, blind_unflagged_le_real_law hS hA a E⟩
  calc Pr[E | realLaw S slots a]
      ≤ Pr[fun z => E z.1.1 ∨ z.2.2 = true | law S slots a] := real_le_blind_law hS hA a E
    _ ≤ Pr[fun z => (E z.1.1 ∧ z.2.2 = false) ∨ z.2.2 = true | law S slots a] := by
        refine probEvent_mono'' fun z hz => ?_
        rcases hz with hE | hf
        · cases hb : z.2.2
          · exact Or.inl ⟨hE, rfl⟩
          · exact Or.inr rfl
        · exact Or.inr hf
    _ ≤ Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] +
          Pr[fun z => z.2.2 = true | law S slots a] := probEvent_or_le _ _ _
    _ ≤ _ := add_le_add le_rfl (sites_charged S slots rate hrate a)

end Law

end ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

/-! ### The hypotheses can hold

The toy system of `Sec/BlindSitesSound` (two chain starts, a step site, a tuple site over both
starts, a node-input site; one disclosure that shows both starts) satisfies the laws and
all-or-nothing, so `sites_lazy` applies to it. This is a check that the hypotheses are satisfiable
together; it is not a model of the scheme. -/

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Toy

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites
open ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound.Toy (sys shown laws aon)

/-- A uniform table of the toy system can be drawn. -/
noncomputable local instance : SampleableType (Table sys.Site) := SampleableType.ofFintype _

/-- **The hypotheses can hold.** `sites_lazy` applies to the toy system, with the fee of the
addressed site as the rate of a call. -/
example {α : Type} (a : OracleComp (AdvSpec sys Unit) α) (E : α → Prop) :
    Pr[E | realLaw sys shown a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | law sys shown a] +
          expectedValue (law sys shown a) (fun z => (z.1.2.probes.map (callFee sys)).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | law sys shown a] ≤ Pr[E | realLaw sys shown a] :=
  sites_lazy laws aon (callFee sys) (fun q v h => by simp [callFee, h]) a E

end ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Toy

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Coupled.seq
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Coupled.probEvent_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.hashStep_fresh_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.disclose_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.hash_coupled
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.step_coupled
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.run_coupled
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.step_terminal
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.run_terminal
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.blind_unflagged_le_lazy
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.lazy_le_blind
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.real_le_blind_law
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.sites_lazy
