/-
GAME-F stream (final assembly): resolution of mismatch M1 of `big/PROGRESS-GAMEF.md` on the assembly side.

The blind game of the scheme's sites (GAME-B: an adversary of `BlindSites.AdvSpec`, the blind handler, then
`BlindRates.monitor g` on a uniform table `g`) and the digest component (GAME-T: `TapeDigest.digest n` composed by
`parallelStateT` with any flat handler `hb` into `StateT _ ProbComp`) in ONE game:

* `flat g`: the blind handler under the monitor of the table `g`, flattened (`AssemblyCompose.stack`): a handler
  `hb` in GAME-T's sense, so every theorem of GAME-T applies to `(flat g).parallelStateT (digest n)`;
* `law_eq_flat`: `BlindSites.law` is the flat game, reassociated;
* `flat_lift`: `flat g` answers lifted coins as coins and leaves its state alone;
* `combined`: for a game `p` over `AdvSpec + DigestSpec`, the combined law
  `g ← $; (simulateQ ((flat g).parallelStateT (digest n)) p).run ((init, (∅, false)), init t)` mapped to the
  site-game shape IS `BlindSites.law` of the site adversary `inner p` in which the digest component runs inline;
* **`ghost_charged`**: the silent flag of the combined game is charged at `siteCallRate` over the hash calls the
  blind handler logged (GAME-B's `Sites.charged_by_class`, transported);
* **`digest_charged_combined`**: the two digest events of the combined game are charged at `digestRate` over the
  digest component's log (GAME-T's `DigestRates.digest_charged`, for each table, averaged).

So GAME-B and GAME-T need not restate anything for M1 (the request of 05:10Z is withdrawn).
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose
import ShrincsGolfCandidate.BigRung.Sec.SitesLaws

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblySites

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
open ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose

set_option backward.isDefEq.respectTransparency false

variable {Disc : Type} (slots : Disc → Finset sites.Site)

/-- The blind handler of the scheme's sites under the monitor of a fixed table, as one flat handler. -/
noncomputable def flat (g : Table sites.Site) :
    QueryImpl (BlindSites.AdvSpec sites Disc)
      (StateT (BlindSites.State sites × (Record sites.Site × Bool)) ProbComp) :=
  stack (BlindSites.handler sites slots) (monitor g)

/-- The initial state of the flat handler. -/
def init0 : BlindSites.State sites × (Record sites.Site × Bool) := (BlindSites.State.init sites, (fun _ => none, false))

theorem law_eq_flat {α : Type} (a : OracleComp (BlindSites.AdvSpec sites Disc) α) :
    BlindSites.law sites slots a =
      ($ᵗ Table sites.Site) >>= fun g =>
        (fun z : α × (BlindSites.State sites × (Record sites.Site × Bool)) => ((z.1, z.2.1), z.2.2)) <$>
          (simulateQ (flat slots g) a).run init0 := by
  unfold BlindSites.law BlindSites.run flat init0
  congr 1
  funext g
  exact run_stack _ _ a _ _

/-- Coins of a `ProbComp`, asked from the coin oracle of the site adversary. -/
def coinLift : QueryImpl unifSpec (OracleComp (BlindSites.AdvSpec sites Disc)) := fun n =>
  (liftM ((BlindSites.AdvSpec sites Disc).query (.inl (.inl n))) :
    OracleComp (BlindSites.AdvSpec sites Disc) (unifSpec.Range n))

theorem flat_coin (g : Table sites.Site) (n : ℕ) (s : BlindSites.State sites × (Record sites.Site × Bool)) :
    (flat slots g (.inl (.inl n))).run s =
      (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s) := by
  obtain ⟨s, r⟩ := s
  change (fun z : (unifSpec.Range n × BlindSites.State sites) × (Record sites.Site × Bool) =>
      (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (monitor g) (liftM ((BlindSpec sites.Site).query (.coin n)) >>= fun y =>
        (pure (y, s) : BlindSites.Prog sites _))).run r = _
  rw [run_simulateQ_query_bind, monitor_run]
  simp [answer, next]
  rfl

theorem flat_lift (g : Table sites.Site) {β : Type} (c : ProbComp β)
    (s : BlindSites.State sites × (Record sites.Site × Bool)) :
    (simulateQ (flat slots g) (simulateQ (coinLift (Disc := Disc)) c)).run s = (fun y => (y, s)) <$> c := by
  induction c using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, coinLift, simulateQ_spec_query,
      StateT.run_bind, flat_coin, bind_assoc, map_bind]
    refine bind_congr fun u => ?_
    rw [pure_bind]
    exact ih u

/-! ### The site game and the digest component in one game -/

open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)

/-- The site adversary of a game over `AdvSpec + DigestSpec`: the digest component runs inline, its coins asked
from the coin oracle. -/
noncomputable def inner (n : ℕ) {α : Type} (p : OracleComp (BlindSites.AdvSpec sites Disc + DigestSpec) α)
    (t : List Row) : OracleComp (BlindSites.AdvSpec sites Disc) (α × DState) :=
  (simulateQ (inside coinLift (digest n)) p).run (TapeDigest.init t)

/-- The combined game: a uniform table, then the flat site handler in product with the digest component. -/
noncomputable def combined (n : ℕ) {α : Type} (p : OracleComp (BlindSites.AdvSpec sites Disc + DigestSpec) α)
    (t : List Row) :
    ProbComp (α × ((BlindSites.State sites × (Record sites.Site × Bool)) × DState)) :=
  ($ᵗ Table sites.Site) >>= fun g =>
    (simulateQ ((flat slots g).parallelStateT (digest n)) p).run (init0, TapeDigest.init t)

/-- The reassociation from the combined game to the site game. -/
def toSite {α : Type} (z : α × ((BlindSites.State sites × (Record sites.Site × Bool)) × DState)) :
    ((α × DState) × BlindSites.State sites) × (Record sites.Site × Bool) :=
  (((z.1, z.2.2), z.2.1.1), z.2.1.2)

/-- **The combined game is the site game of the inlined adversary.** -/
theorem law_inner (n : ℕ) {α : Type} (p : OracleComp (BlindSites.AdvSpec sites Disc + DigestSpec) α)
    (t : List Row) :
    BlindSites.law sites slots (inner n p t) = toSite <$> combined slots n p t := by
  rw [law_eq_flat, combined, map_bind]
  congr 1
  funext g
  unfold inner
  rw [run_parallel_lift (flat slots g) coinLift (fun c s => flat_lift slots g c s) (digest n) p, Functor.map_map]
  rfl

/-- **(B1), (B2) in the combined game**, at the site rates over the hash calls the blind handler logged. -/
theorem ghost_charged (n : ℕ) {α : Type} (p : OracleComp (BlindSites.AdvSpec sites Disc + DigestSpec) α)
    (t : List Row) :
    Pr[fun z => z.2.1.2.2 = true | combined slots n p t] ≤
      expectedValue (combined slots n p t)
        (fun z => (z.2.1.1.probes.map fun q => (classOf q).elim 0 siteRate).sum) := by
  have h := charged_by_class slots (inner n p t)
  rw [law_inner, probEvent_map, expectedValue_map] at h
  exact h

/-- **(B4a), (B4b) in the combined game**, at `digestRate` over the digest component's log. -/
theorem digest_charged_combined (n : ℕ) {α : Type}
    (p : OracleComp (BlindSites.AdvSpec sites Disc + DigestSpec) α) (t : List Row) (T : List (BitVec 256)) :
    Pr[fun z => z.2.2.advance = true ∨ DigestRates.FreshCovered T z.2.2 | combined slots n p t] ≤
      expectedValue (combined slots n p t)
        (fun z => (z.2.2.probes.map (DigestRates.digestRate (Cover.price T))).sum) := by
  unfold combined
  rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
  exact expectedValue_mono _ fun g => DigestRates.digest_charged n (flat slots g) p init0 t T

end ShrincsGolfCandidate.BigRung.Sec.AssemblySites

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblySites.law_eq_flat
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblySites.flat_lift
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblySites.law_inner
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblySites.ghost_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblySites.digest_charged_combined
