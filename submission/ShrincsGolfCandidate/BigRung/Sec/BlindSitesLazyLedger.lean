/-
GAME stream (blind side), hops H6 / H7 of `big/HOPS.md`, abstract over the scheme: the bounds of
`Sec/BlindSites` and `Sec/BlindSitesLazy` for an adversary that keeps its own ledger.

`BlindSites.sites_charged` and `BlindSitesLazy.sites_lazy` charge the silent flag to the hash calls
the blind handler logs (`State.probes`: every hash call of the adversary of the site game). When
the adversary of the site game is itself a wrapper around the real adversary (cut at a budget,
private tables, programmed digests, a label-reading signer whose layer searches make honest hash
calls), the handler's log also holds the wrapper's honest calls, and the calls that count are the
ones the wrapper logs. This file states the same bounds against any bill the wrapper computes in
its own result.

* `cost rate t`: what one query of the adversary costs: `rate q` for a hash call `q`, nothing for a
  coin, a disclosure or a node-label read.
* `Ledger rate Post p c`: on every path of the program `p` (whatever the answers), if a ledger
  starts at `c` and grows by `rate q` at every hash call `q`, then the result `x` and the final
  ledger `c'` satisfy `Post x c'`. It is a property of the program alone (no oracle semantics), with
  the rules `ledger_pure`, `ledger_query_bind`, `Ledger.bind`, `Ledger.mono`.
* `run_ledger`: on every path of the metered blind game, the risk of the probes issued is at most
  the final ledger, for every `rate` that gives a query addressed to a site at least the fee of the
  site.
* `sites_charged_ledger`: if the ledger of the adversary never exceeds `bill` of its result, the
  silent flag of the blind game has probability at most the mean of `bill`.
* `sites_lazy_ledger`: `BlindSitesLazy.sites_lazy` with the mean of `bill` as the charge.

A rate may vanish on the classes of the wrapper's honest calls: `fee` is asked only of queries that
address a site, and no honest call of a label-reading program addresses one.

What this file does NOT contain: any wrapper; the scheme instance (`Sec/CircuitScheme`).
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites
open ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound (AON)

set_option backward.isDefEq.respectTransparency false

variable {S : SiteSystem} {Disc : Type}

/-! ### The ledger of an adversary -/

/-- What one query of the adversary costs at `rate`: the rate of a hash call, nothing for a coin, a
disclosure or a node-label read. -/
noncomputable def cost (rate : Query → ℝ≥0∞) (t : (AdvSpec S Disc).Domain) : ℝ≥0∞ :=
  ((newProbes t).map rate).sum

theorem cost_hash (rate : Query → ℝ≥0∞) (q : Query) :
    cost (S := S) (Disc := Disc) rate (.inl (.inr q)) = rate q := by
  simp [cost, newProbes]

theorem cost_coin (rate : Query → ℝ≥0∞) (n : ℕ) :
    cost (S := S) (Disc := Disc) rate (.inl (.inl n)) = 0 := by
  simp [cost, newProbes]

theorem cost_disclose (rate : Query → ℝ≥0∞) (d : Disc) :
    cost (S := S) (Disc := Disc) rate (.inr (.inl d)) = 0 := by
  simp [cost, newProbes]

theorem cost_node (rate : Query → ℝ≥0∞) (v : S.Site) :
    cost (S := S) (Disc := Disc) rate (.inr (.inr v)) = 0 := by
  simp [cost, newProbes]

/-- **The ledger of a program.** On every path of `p` (whatever the answers to its queries), if a
ledger starts at `c` and grows by `cost rate t` at every query `t`, the result `x` and the final
ledger `c'` satisfy `Post x c'`. -/
def Ledger (rate : Query → ℝ≥0∞) {α : Type} (Post : α → ℝ≥0∞ → Prop)
    (p : OracleComp (AdvSpec S Disc) α) : ℝ≥0∞ → Prop :=
  OracleComp.construct (C := fun _ => ℝ≥0∞ → Prop) (fun x c => Post x c)
    (fun t _ rec c => ∀ y, rec y (c + cost rate t)) p

section Rules

variable {rate : Query → ℝ≥0∞} {α β : Type}

/-- A program that returns at once: the postcondition holds of its result and the ledger. -/
theorem ledger_pure {Post : α → ℝ≥0∞ → Prop} (x : α) (c : ℝ≥0∞) :
    Ledger rate Post (pure x : OracleComp (AdvSpec S Disc) α) c ↔ Post x c := Iff.rfl

/-- A program that starts with a query: the ledger grows by the cost of the query, whatever the
answer. -/
theorem ledger_query_bind {Post : α → ℝ≥0∞ → Prop} (t : (AdvSpec S Disc).Domain)
    (k : (AdvSpec S Disc).Range t → OracleComp (AdvSpec S Disc) α) (c : ℝ≥0∞) :
    Ledger rate Post ((liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) >>= k) c ↔
      ∀ y, Ledger rate Post (k y) (c + cost rate t) := Iff.rfl

/-- A weaker postcondition. -/
theorem Ledger.mono {Post Post' : α → ℝ≥0∞ → Prop} {p : OracleComp (AdvSpec S Disc) α}
    {c : ℝ≥0∞} (h : Ledger rate Post p c) (hP : ∀ x c', Post x c' → Post' x c') :
    Ledger rate Post' p c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => exact hP x c h
  | query_bind t k ih => exact fun y => ih y (h y)

/-- Sequencing: the ledger of the first program is handed to the second. -/
theorem Ledger.bind {Post : β → ℝ≥0∞ → Prop} {p : OracleComp (AdvSpec S Disc) α}
    {f : α → OracleComp (AdvSpec S Disc) β} {c : ℝ≥0∞}
    (h : Ledger rate (fun x c' => Ledger rate Post (f x) c') p c) :
    Ledger rate Post (p >>= f) c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x =>
    rw [pure_bind]
    exact h
  | query_bind t k ih =>
    rw [bind_assoc]
    exact fun y => ih y (h y)

/-- One query, as a program: the ledger grows by its cost. -/
theorem ledger_query {t : (AdvSpec S Disc).Domain}
    {Post : (AdvSpec S Disc).Range t → ℝ≥0∞ → Prop} {c : ℝ≥0∞}
    (h : ∀ y, Post y (c + cost rate t)) :
    Ledger rate Post (liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) c := by
  have h' : Ledger rate Post
      ((liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) >>= pure) c :=
    fun y => h y
  simpa using h'

end Rules

/-! ### The blind game pays what the ledger shows -/

/-- **The ledger covers the risks.** Let `rate` give every query addressed to a site `v` at least
`fee S v`. On every path of the metered blind game from the meter value `c`, if the ledger of the
adversary starts at `m ≥ c`, then there is a final ledger value above the final meter value that
satisfies the postcondition together with the adversary's result. -/
theorem run_ledger (slots : Disc → Finset S.Site) (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (Post : α → ℝ≥0∞ → Prop) (s : State S) (c m : ℝ≥0∞)
    (hc : c ≤ m) (h : Ledger rate Post a m) :
    ∀ z ∈ support ((simulateQ (meter g) ((simulateQ (handler S slots) a).run s)).run c),
      ∃ m', z.2 ≤ m' ∧ Post z.1.1 m' := by
  induction a using OracleComp.inductionOn generalizing s c m with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨m, hc, h⟩
  | query_bind t k ih =>
    intro z hz
    rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨hcost, _⟩ := handler_bounded slots rate hrate g t s c v hv
    exact ih v.1.1 v.1.2 v.2 (m + cost rate t) (hcost.trans (add_le_add hc le_rfl)) (h v.1.1) z hz

section Law

variable [SampleableType (Table S.Site)]

/-- **The blind game, charged to the adversary's own bill.** Let `rate` give every query addressed
to a site `v` at least `fee S v`, and let `bill` be a quantity of the adversary's result that its
ledger never exceeds (`Ledger rate (fun x c => c ≤ bill x) a 0`). Then the probability that the
blind game raises its silent flag is at most the mean of `bill`. No law of the system is
assumed. -/
theorem sites_charged_ledger (S : SiteSystem) (slots : Disc → Finset S.Site)
    [SampleableType (Table S.Site)] (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (bill : α → ℝ≥0∞)
    (hpay : Ledger rate (fun x c => c ≤ bill x) a 0) :
    Pr[fun z => z.2.2 = true | law S slots a] ≤
      expectedValue (law S slots a) (fun z => bill z.1.1) := by
  refine (from_empty (run S slots a)).trans ?_
  unfold law
  rw [expectedValue_bind, expectedValue_bind]
  apply expectedValue_mono
  intro g
  calc expectedValue (billed g (run S slots a)) (fun z => z.2)
      ≤ expectedValue (billed g (run S slots a)) (fun z => bill z.1.1) := by
        apply expectedValue_mono_of_support
        intro z hz
        obtain ⟨m', h1, h2⟩ := run_ledger slots rate hrate g a _ (State.init S) 0 0 le_rfl hpay z hz
        exact h1.trans h2
    _ = expectedValue (Prod.fst <$> billed g (run S slots a)) (fun x => bill x.1) := by
        rw [expectedValue_map]
    _ = expectedValue (Prod.fst <$> (simulateQ (monitor g) (run S slots a)).run
          (fun _ => none, false)) (fun x => bill x.1) := by
        rw [billed_value, monitor_value]
    _ = _ := by
        rw [expectedValue_map]

variable {slots : Disc → Finset S.Site}

/-- **A system of sites against the lazy random oracle, charged to the adversary's own bill.**
`sites_lazy` with the mean of `bill` as the charge: assume the laws of the system and
all-or-nothing, let `rate` give every query addressed to a site `v` at least `fee S v`, and let the
ledger of the adversary never exceed `bill` of its result. For every event `E` of the adversary's
result, its probability in the real game (uniform planted table, the contract's lazy random oracle
elsewhere) is at most its probability in the unflagged blind game plus the mean of `bill` in the
blind game, and at least its probability in the unflagged blind game. -/
theorem sites_lazy_ledger (hS : S.Laws) (hA : AON S slots) (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (bill : α → ℝ≥0∞)
    (hpay : Ledger rate (fun x c => c ≤ bill x) a 0) (E : α → Prop) :
    Pr[E | realLaw S slots a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] +
          expectedValue (law S slots a) (fun z => bill z.1.1) ∧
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
    _ ≤ _ := add_le_add le_rfl (sites_charged_ledger S slots rate hrate a bill hpay)

end Law

/-! ### An adversary that returns its own log -/

/-- The adversary's queries, forwarded unchanged, with its hash calls recorded (most recent
first). -/
def logImpl (S : SiteSystem) (Disc : Type) :
    QueryImpl (AdvSpec S Disc) (StateT (List Query) (OracleComp (AdvSpec S Disc))) :=
  fun t => StateT.mk fun l =>
    (liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) >>= fun y =>
      pure (y, newProbes t ++ l)

/-- **An adversary that returns its own log pays its log.** For every adversary `a`, the program
that also returns the list of its hash calls has a ledger that never exceeds the sum of `rate` over
the returned list. (A check that `Ledger` can hold. A wrapper that logs only some of its calls
needs `rate` to vanish on the others.) -/
theorem ledger_logged (rate : Query → ℝ≥0∞) {α : Type} (a : OracleComp (AdvSpec S Disc) α)
    (log : List Query) :
    Ledger rate (fun x c => c ≤ (x.2.map rate).sum) ((simulateQ (logImpl S Disc) a).run log)
      (log.map rate).sum := by
  induction a using OracleComp.inductionOn generalizing log with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact le_rfl
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind]
    show Ledger rate _ (((liftM ((AdvSpec S Disc).query t) : OracleComp (AdvSpec S Disc) _) >>=
      fun y => pure (y, newProbes t ++ log)) >>= _) _
    rw [bind_assoc]
    refine (ledger_query_bind t _ _).mpr fun y => ?_
    rw [pure_bind]
    have h := ih y (newProbes t ++ log)
    rw [List.map_append, List.sum_append, add_comm] at h
    exact h

end ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Ledger.bind
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.run_ledger
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.sites_charged_ledger
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.sites_lazy_ledger
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.ledger_logged
