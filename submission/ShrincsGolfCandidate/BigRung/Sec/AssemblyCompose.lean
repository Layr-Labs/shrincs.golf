/-
GAME-F stream (final assembly): two generic commutations of simulation layers, the glue for mismatch M1 of
`big/PROGRESS-GAMEF.md` (no scheme, no probability).

GAME-T states the digest side for a game run with `hb.parallelStateT (digest n)` (`hb` any handler into
`StateT S ProbComp`); GAME-B states the site side for an adversary of `BlindSites.AdvSpec`, run by the blind
handler (into `StateT State (Prog sites)`) and then by `BlindRates.monitor g` (into `StateT (Record × Bool)
ProbComp`). The blind experiment has both components. These lemmas move between the two forms:

* `run_stack`: a handler `h` into `StateT σ (OracleComp B)` followed by a handler `m` of `B` into
  `StateT ρ ProbComp` is ONE handler `stack h m` into `StateT (σ × ρ) ProbComp` (for a fixed table, the blind
  handler under the monitor is a handler `hb` in GAME-T's sense);
* `run_parallel_lift`: a game over `A + X` run by `implA.parallelStateT dx` is the game in which the component
  `dx` runs INSIDE the adversary of `A` (its sampling through a coin embedding `lift`), then `implA`, provided
  `implA` answers lifted coins as coins and leaves its state alone (`hlift`).
-/
import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.OracleComp.SimSemantics.SimulateQ
import VCVio.EvalDist.Defs.Basic
import ShrincsGolfCandidate.BigRung.Sec.Assembly

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose

open OracleComp OracleSpec

section Stack

variable {ι κ : Type} {A : OracleSpec ι} {B : OracleSpec κ} {σ ρ : Type}

/-- Two stacked state handlers as one handler on the product state. -/
def stack (h : QueryImpl A (StateT σ (OracleComp B))) (m : QueryImpl B (StateT ρ ProbComp)) :
    QueryImpl A (StateT (σ × ρ) ProbComp) := fun a =>
  StateT.mk fun sr =>
    (fun z : (A.Range a × σ) × ρ => (z.1.1, (z.1.2, z.2))) <$> (simulateQ m ((h a).run sr.1)).run sr.2

theorem run_stack (h : QueryImpl A (StateT σ (OracleComp B))) (m : QueryImpl B (StateT ρ ProbComp))
    {α : Type} (p : OracleComp A α) (s : σ) (r : ρ) :
    (simulateQ m ((simulateQ h p).run s)).run r =
      (fun z : α × (σ × ρ) => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (stack h m) p).run (s, r) := by
  induction p using OracleComp.inductionOn generalizing s r with
  | pure x => simp
  | query_bind a k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, map_bind]
    simp only [stack, StateT.run_mk, bind_map_left]
    congr 1
    funext z
    exact ih z.1.1 z.1.2 z.2

end Stack

section Parallel

variable {ι κ : Type} {A : OracleSpec ι} {X : OracleSpec κ} {σ δ : Type}

/-- The component `dx` run inside the adversary of `A`: its sampling goes through `lift`. -/
def inside (lift : QueryImpl unifSpec (OracleComp A)) (dx : QueryImpl X (StateT δ ProbComp)) :
    QueryImpl (A + X) (StateT δ (OracleComp A))
  | .inl a => StateT.mk fun d => (fun y => (y, d)) <$> (query a : OracleComp A (A.Range a))
  | .inr x => StateT.mk fun d => simulateQ lift ((dx x).run d)

theorem run_parallel_lift (implA : QueryImpl A (StateT σ ProbComp)) (lift : QueryImpl unifSpec (OracleComp A))
    (hlift : ∀ {β : Type} (c : ProbComp β) (s : σ),
      (simulateQ implA (simulateQ lift c)).run s = (fun y => (y, s)) <$> c)
    (dx : QueryImpl X (StateT δ ProbComp)) {α : Type} (p : OracleComp (A + X) α) (s : σ) (d : δ) :
    (simulateQ implA ((simulateQ (inside lift dx) p).run d)).run s =
      (fun z : α × (σ × δ) => ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ (implA.parallelStateT dx) p).run (s, d) := by
  induction p using OracleComp.inductionOn generalizing s d with
  | pure x => simp
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, map_bind]
    cases t with
    | inl a =>
      simp only [inside, QueryImpl.parallelStateT, StateT.run_mk, simulateQ_map, StateT.run_map,
        bind_map_left, Prod.map]
      rw [show (query a : OracleComp A (A.Range a)) = liftM (A.query a) >>= pure from (bind_pure _).symm,
        run_simulateQ_query_bind]
      simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, map_bind, bind_map_left]
      congr 1
      funext z
      simpa using ih z.1 z.2 d
    | inr x =>
      simp only [inside, QueryImpl.parallelStateT, StateT.run_mk, hlift, bind_map_left, Prod.map]
      congr 1
      funext z
      simpa using ih z.1 s z.2

end Parallel

end ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose.run_stack
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose.run_parallel_lift
