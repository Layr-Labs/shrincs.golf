/-
GAME stream (blind side), hops H5, H6 and H7 of `big/HOPS.md` for the scheme's sites: the instances
of `Sec/Circuit` (planting), `Sec/BlindDisclosure` (signature disclosures, all-or-nothing) and
`Sec/BlindSitesLazy` (the lazy oracle) for the frozen design, with the hash calls charged at the
skeleton's `callRate`.

* `order`: the scheme's sites that are not sources, sorted by `Site.rank`; `order_spec`: it is an
  evaluation order (`Site.rank_lt_of_mem_parents`).
* `honestTable H start`: the honest labels of the hash function `H` over the start values `start`
  (the table `Circuit.eval` returns under `H`). `honestTable_source`: its entries at OSEED and
  FSEED sites are the start values; `honestTable_eq`: at every other site the label is `H` of the
  framed input of the site (`Site.input`) at `T129` / `T128` of the labels of its parents;
  `honestTable_unique`: it is the only table with these two properties (`Site.parents_wf`).
* `scheme_lazy`, `scheme_honest`: for every adversary with coins, hash calls, disclosures of whole
  signatures and node-label reads, and every event `E` of its result,

      Pr[E, no flag | blind] ≤ Pr[E | real]
                             ≤ Pr[E, no flag | blind] + E[sum of callRate W over the hash calls]

  where "real" is the planted game against the lazy random oracle (`scheme_lazy`), resp. the honest
  game in which every label is computed by a call to one lazy random oracle (`scheme_honest`), and
  `W` is any price (the site classes do not depend on it).
* `scheme_transfer`, `scheme_world_le_blind`, `scheme_world_lazy`: the same for ANY program over the
  contract's world that, for every fixed hash function `H` and every table of start values, has the
  law of the label-reading game on `honestTable H start`. `scheme_world_le_blind` is the form used
  on the way to `BlindFacts.winning` (the event or the flag); `scheme_world_lazy` has both
  directions and the charge.
* `scheme_charged_ledger`, `scheme_world_ledger`: the flag bound and `scheme_world_lazy` against any
  bill the label-reading game computes in its own result (`BlindSitesLazy.Ledger` at the site rates
  `siteCallRate`, which vanish on the classes that are not site classes).

What this file does NOT contain: a program `P` and a label-reading adversary `a` for the scheme with
the hypothesis of `scheme_transfer` (key generation and signing in label-reading form, `Sec/Labels`,
with the order of reads of `notes/VERIFY-HOPS.md` C4); the secret-key calls behind the start values
(hop H2); the classes ODIG and MDIG (a call of these classes is an ordinary residual call here: it
is logged, and charged `callRate W`, with no event attached in this file); `BlindExperiment` and
`BlindFacts`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Circuit
import ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazyLedger
import ShrincsGolfCandidate.BigRung.Sec.Rates

namespace ShrincsGolfCandidate.BigRung.Sec.CircuitScheme

open ShrincsGolf ENNReal OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Skeleton (callRate)
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
open ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots slots_aon)

/-! ### The evaluation order and the honest table -/

/-- The evaluation order of the scheme: the sites that are not sources, sorted by `Site.rank`
(chain values by position, then the compressions and the trees above them). -/
noncomputable def order : List sites.Site := Circuit.rankOrder sites Site.rank

/-- `order` is an evaluation order of the scheme's sites. -/
theorem order_spec : Circuit.Order sites order :=
  Circuit.rankOrder_order (S := sites) Site.rank fun _ _ h => Site.rank_lt_of_mem_parents h

/-- **The honest labels** of the hash function `H` over the start values `start`: what the honest
evaluation `Circuit.eval sites order start` returns when the oracle is `H`. -/
noncomputable def honestTable (H : Hash) (start : Table sites.Site) : Table sites.Site :=
  Circuit.evalFixed sites H order start

/-- The honest evaluation of the scheme under a fixed hash function returns the honest table. -/
theorem fixed_eval (H : Hash) (start : Table sites.Site) :
    simulateQ (SecBase.FiniteTable.fixed H) (Circuit.eval sites order start) =
      pure (honestTable H start) :=
  Circuit.fixed_eval H order start

/-- The honest table is honest: at every site that is not a source, the label is `H` of the honest
input of the site. -/
theorem honestTable_honest (H : Hash) (start : Table sites.Site) :
    Circuit.Honest sites H (honestTable H start) :=
  (Circuit.evalFixed_honest sites_laws order_spec H start).1

/-- At a chain start (OSEED, FSEED) the honest label is the start value. -/
theorem honestTable_source (H : Hash) (start : Table sites.Site) (v : Site)
    (hv : v.kind = .source) : honestTable H start v = start v :=
  (Circuit.evalFixed_honest sites_laws order_spec H start).2 v hv

/-- **The recursion of the honest labels.** At every site that is not a chain start, the honest
label is `H` of the framed input of the site (`Site.input`: the input of `big/SPEC.md` 3 at the
address of the site) at `T129` of the honest labels of its slot parents and `T128` of the honest
labels of its node parents. -/
theorem honestTable_eq (H : Hash) (start : Table sites.Site) (v : Site)
    (hv : v.kind ≠ .source) :
    honestTable H start v =
      H (v.input (fun u => T129 (honestTable H start u)) (fun u => T128 (honestTable H start u))) :=
  honestTable_honest H start v hv

/-- **The honest table is the only table with these properties**: a table that is honest for `H`
and has the start values at the chain starts is `honestTable H start`. -/
theorem honestTable_unique (H : Hash) (start : Table sites.Site) {T : Table sites.Site}
    (h : Circuit.Honest sites H T) (hsrc : ∀ v : Site, v.kind = .source → T v = start v) :
    T = honestTable H start :=
  Circuit.Honest.unique sites_laws Site.parents_wf h (honestTable_honest H start)
    fun v hv => (hsrc v hv).trans (honestTable_source H start v hv).symm

/-! ### The scheme's sites against the lazy oracle, at the skeleton's rates -/

variable {α : Type}

/-- **The scheme's sites, planted table, lazy random oracle, `callRate`.** For every adversary
(coins, hash calls, disclosures of whole signatures, node-label reads), every price `W` and every
event `E` of the adversary's result: the probability of `E` in the real game (a uniform table
planted at the honest inputs of the sites, the contract's lazy random oracle everywhere else) is at
most its probability in the unflagged blind game plus the expected sum of the skeleton's
`callRate W` over the adversary's hash calls in the blind game, and at least its probability in the
unflagged blind game. -/
theorem scheme_lazy (W : ℝ≥0∞) (a : OracleComp (BlindSites.AdvSpec sites Disc) α) (E : α → Prop) :
    Pr[E | BlindSitesLazy.realLaw sites slots a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] +
          expectedValue (BlindSites.law sites slots a)
            (fun z => (z.1.2.probes.map (callRate W)).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] ≤
        Pr[E | BlindSitesLazy.realLaw sites slots a] := by
  obtain ⟨h1, h2⟩ := BlindDisclosure.disclosure_lazy a E
  refine ⟨h1.trans (add_le_add le_rfl ?_), h2⟩
  apply expectedValue_mono
  intro z
  exact List.sum_le_sum fun q _ => Rates.siteRate_le_callRate W q

/-- **The scheme's sites, honest labels, one lazy random oracle, `callRate`.** The statement of
`scheme_lazy` for the honest game: every label is computed by a call to the contract's lazy random
oracle (`Circuit.honestGame` over the evaluation order `order`), which also answers the
adversary. -/
theorem scheme_honest (W : ℝ≥0∞) (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (E : α → Prop) :
    Pr[E | Circuit.honestLaw sites slots order a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] +
          expectedValue (BlindSites.law sites slots a)
            (fun z => (z.1.2.probes.map (callRate W)).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] ≤
        Pr[E | Circuit.honestLaw sites slots order a] := by
  rw [Circuit.honest_probEvent sites_laws order_spec]
  exact scheme_lazy W a E

/-! ### A program over the world that agrees with the label-reading game -/

/-- **Hop H5 for the scheme.** Let `P start` be any program over the contract's world, for every
table of start values. If for every fixed hash function `H` and every `start` it has the law of the
label-reading game `a` on the honest labels `honestTable H start` (coins and hash calls to the same
world, disclosures and node-label reads from the honest labels), then against the lazy random
oracle, with uniform start values, it has the law of the real game with a planted table. -/
theorem scheme_transfer (P : Table sites.Site → OracleComp World α)
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (h : ∀ (H : Hash) (start : Table sites.Site),
      𝒮[simulateQ (SecBase.FiniteTable.fixed H) (P start)] =
        𝒮[simulateQ (SecBase.FiniteTable.fixed H)
          (simulateQ (Circuit.honestImpl sites slots (honestTable H start)) a)]) :
    𝒮[($ᵗ Table sites.Site) >>= fun start => (simulateQ Circuit.lazyWorld (P start)).run' ∅] =
      𝒮[BlindSitesLazy.realLaw sites slots a] :=
  Circuit.honest_transfer sites_laws order_spec P a h

/-- **Hops H5 and H6 for the scheme, the direction of `BlindFacts.winning`.** Under the hypothesis
of `scheme_transfer`, every event of the result of the program over the world, run against the lazy
random oracle with uniform start values, is in the blind game that event or the silent flag. -/
theorem scheme_world_le_blind (P : Table sites.Site → OracleComp World α)
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (h : ∀ (H : Hash) (start : Table sites.Site),
      𝒮[simulateQ (SecBase.FiniteTable.fixed H) (P start)] =
        𝒮[simulateQ (SecBase.FiniteTable.fixed H)
          (simulateQ (Circuit.honestImpl sites slots (honestTable H start)) a)])
    (E : α → Prop) :
    Pr[E | ($ᵗ Table sites.Site) >>= fun start =>
        (simulateQ Circuit.lazyWorld (P start)).run' ∅] ≤
      Pr[fun z => E z.1.1 ∨ z.2.2 = true | BlindSites.law sites slots a] := by
  rw [probEvent_def, scheme_transfer P a h, ← probEvent_def]
  exact BlindDisclosure.disclosure_real_le_blind_law a E

/-- **Hops H5, H6 and H7 for the scheme's sites, both directions.** Under the hypothesis of
`scheme_transfer`, for every price `W` and every event `E` of the result: its probability for the
program over the world, run against the lazy random oracle with uniform start values, is at most
its probability in the unflagged blind game plus the expected sum of `callRate W` over the hash
calls of the label-reading game in the blind game, and at least its probability in the unflagged
blind game. -/
theorem scheme_world_lazy (W : ℝ≥0∞) (P : Table sites.Site → OracleComp World α)
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (h : ∀ (H : Hash) (start : Table sites.Site),
      𝒮[simulateQ (SecBase.FiniteTable.fixed H) (P start)] =
        𝒮[simulateQ (SecBase.FiniteTable.fixed H)
          (simulateQ (Circuit.honestImpl sites slots (honestTable H start)) a)])
    (E : α → Prop) :
    Pr[E | ($ᵗ Table sites.Site) >>= fun start =>
          (simulateQ Circuit.lazyWorld (P start)).run' ∅] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] +
          expectedValue (BlindSites.law sites slots a)
            (fun z => (z.1.2.probes.map (callRate W)).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] ≤
        Pr[E | ($ᵗ Table sites.Site) >>= fun start =>
          (simulateQ Circuit.lazyWorld (P start)).run' ∅] := by
  rw [probEvent_def, scheme_transfer P a h, ← probEvent_def]
  exact scheme_lazy W a E

/-! ### The same against the adversary's own bill

When the label-reading game is a wrapper that makes honest hash calls of its own (the layer
searches of the signer), the handler's log `State.probes` holds more than the calls that count.
The statements below charge the flag to any bill the wrapper computes in its result, provided its
ledger at the site rates never exceeds the bill (`BlindSitesLazy.Ledger`); the site rate of a call
of class ODIG, MDIG, OSEED, FSEED or RAND, or of no class, is 0. -/

/-- The site rate of a call: `Sites.siteRate` of its class, 0 for a call with no class. -/
noncomputable def siteCallRate (q : Query) : ℝ≥0∞ := (classOf q).elim 0 siteRate

/-- The site rate of a call is at most its `callRate`, for every price. -/
theorem siteCallRate_le_callRate (W : ℝ≥0∞) (q : Query) : siteCallRate q ≤ callRate W q :=
  Rates.siteRate_le_callRate W q

/-- A call that addresses no site class costs nothing at the site rates. -/
theorem siteCallRate_eq_zero {q : Query}
    (h : classOf q = none ∨ classOf q = some .oseed ∨ classOf q = some .odig ∨
      classOf q = some .fseed ∨ classOf q = some .rand ∨ classOf q = some .mdig) :
    siteCallRate q = 0 := by
  unfold siteCallRate
  rcases h with h | h | h | h | h | h <;> rw [h] <;> rfl

/-- **The flag of the blind game on the scheme's sites, charged to the adversary's own bill.** If
the ledger of the label-reading game at the site rates never exceeds `bill` of its result, the
silent flag has probability at most the mean of `bill`. -/
theorem scheme_charged_ledger (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (bill : α → ℝ≥0∞)
    (hpay : BlindSitesLazy.Ledger siteCallRate (fun x c => c ≤ bill x) a 0) :
    Pr[fun z => z.2.2 = true | BlindSites.law sites slots a] ≤
      expectedValue (BlindSites.law sites slots a) (fun z => bill z.1.1) :=
  BlindSitesLazy.sites_charged_ledger sites slots siteCallRate (fun _ _ h => addr_fee_le h) a bill
    hpay

/-- **Hops H5, H6 and H7 for the scheme's sites, against the adversary's own bill.** Under the
hypothesis of `scheme_transfer`, if the ledger of the label-reading game at the site rates never
exceeds `bill` of its result: the probability of an event `E` of the result of the program over the
world, run against the lazy random oracle with uniform start values, is at most its probability in
the unflagged blind game plus the mean of `bill` in the blind game, and at least its probability in
the unflagged blind game. -/
theorem scheme_world_ledger (P : Table sites.Site → OracleComp World α)
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (h : ∀ (H : Hash) (start : Table sites.Site),
      𝒮[simulateQ (SecBase.FiniteTable.fixed H) (P start)] =
        𝒮[simulateQ (SecBase.FiniteTable.fixed H)
          (simulateQ (Circuit.honestImpl sites slots (honestTable H start)) a)])
    (bill : α → ℝ≥0∞)
    (hpay : BlindSitesLazy.Ledger siteCallRate (fun x c => c ≤ bill x) a 0) (E : α → Prop) :
    Pr[E | ($ᵗ Table sites.Site) >>= fun start =>
          (simulateQ Circuit.lazyWorld (P start)).run' ∅] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] +
          expectedValue (BlindSites.law sites slots a) (fun z => bill z.1.1) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] ≤
        Pr[E | ($ᵗ Table sites.Site) >>= fun start =>
          (simulateQ Circuit.lazyWorld (P start)).run' ∅] := by
  rw [probEvent_def, scheme_transfer P a h, ← probEvent_def]
  exact BlindSitesLazy.sites_lazy_ledger sites_laws slots_aon siteCallRate
    (fun _ _ h => addr_fee_le h) a bill hpay E

/-- **The hypothesis of `scheme_transfer` can hold**: the honest game from given start values
(`Circuit.honestFrom`: every label computed by a hash call, then the adversary) agrees with the
label-reading game on the honest table under every fixed hash function. -/
theorem honestFrom_fixed (a : OracleComp (BlindSites.AdvSpec sites Disc) α) (H : Hash)
    (start : Table sites.Site) :
    simulateQ (SecBase.FiniteTable.fixed H) (Circuit.honestFrom sites slots order start a) =
      simulateQ (SecBase.FiniteTable.fixed H)
        (simulateQ (Circuit.honestImpl sites slots (honestTable H start)) a) := by
  unfold Circuit.honestFrom
  rw [simulateQ_bind, fixed_eval, pure_bind]

end ShrincsGolfCandidate.BigRung.Sec.CircuitScheme

#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.order_spec
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.honestTable_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.honestTable_unique
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_lazy
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_honest
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_transfer
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_world_le_blind
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_world_lazy
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_charged_ledger
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.scheme_world_ledger
#print axioms ShrincsGolfCandidate.BigRung.Sec.CircuitScheme.honestFrom_fixed
