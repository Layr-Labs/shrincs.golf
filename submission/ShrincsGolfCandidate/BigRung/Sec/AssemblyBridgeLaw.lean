import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeLog

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Sites BlindRates AssemblyGame PrivateCoupling
open BlindDisclosure (slots)
open LayerDigest (LState)
open TapeDigest (DState Row)

set_option backward.isDefEq.respectTransparency false

abbrev Observed (α : Type) := ((α × DState) × LState) × Bool

def observeSplit {α : Type} (z : α × SplitState) : Observed α :=
  (((z.1, z.2.2), z.2.1.2), z.2.1.1.2)

def observeLog {α : Type} (sk : SecretKey) (z : ((α × DState) × LState) × List Query) : Observed α :=
  (z.1, PrivateRate.hit sk z.2)

private noncomputable def tailLaw {α : Type} (sk : SecretKey) (p : LProg3 α) (val : Table sites.Site)
    (s : Visible) : ProbComp (Observed α) :=
  (fun r => (r.1, s.1.1.2 || PrivateRate.hit sk r.2)) <$>
    honestLogged val (inner3 p s.1.2 s.2) [] s.1.1.1

private theorem after_circuit {α : Type} (sk : SecretKey) (p : LProg3 α) (val : Table sites.Site)
    (s : SplitState) :
    observeSplit <$> (simulateQ (splitHandler sk) (simulateQ (J3 val) p)).run s =
      tailLaw sk p val (visible s) := by
  rcases s with ⟨⟨⟨cache, bad⟩, ls⟩, ds⟩
  have h := flag_eq_logged sk val (inner3 p ls ds) cache [] bad
  rw [PrivateRate.hit_nil, Bool.or_false, components_inline, Functor.map_map] at h
  exact h

private noncomputable def startLaw {α : Type} (sk : SecretKey) (p : LProg3 α) (start : Table sites.Site)
    (s : Visible) : ProbComp (Observed α) :=
  (simulateQ Circuit.lazyWorld (Circuit.eval sites CircuitScheme.order start)).run s.1.1.1 >>= fun z =>
    tailLaw sk p z.1 (((z.2, s.1.1.2), s.1.2), s.2)

private theorem after_sources {α : Type} (sk : SecretKey) (p : LProg3 α) (start : Table sites.Site)
    (s : SplitState) :
    observeSplit <$> (simulateQ (splitHandler sk) (Psplit p start)).run s =
      startLaw sk p start (visible s) := by
  rcases s with ⟨⟨⟨cache, bad⟩, ls⟩, ds⟩
  rw [Psplit, simulateQ_bind, StateT.run_bind, map_bind]
  simp only [after_circuit]
  have h := eval_public sk CircuitScheme.order CircuitScheme.order_spec.not_source start cache bad ls ds
  simpa only [bind_map_left, Prod.map, id_eq, Function.comp_apply, startLaw, visible] using
    congrArg (fun law => law >>= fun z => tailLaw sk p z.1 z.2) h

theorem bridgeLaw {α : Type} (p : LProg3 α) (sk : SecretKey) (tape : List Row) :
    𝒮[observeSplit <$> (simulateQ (splitHandler sk) (Pfull p)).run (((∅, false), LState.init), TapeDigest.init tape)] =
      𝒮[observeLog sk <$> Circuit.honestLaw sites slots CircuitScheme.order (a3 p tape)] := by
  rw [Pfull, simulateQ_bind, StateT.run_bind, map_bind]
  simp only [after_sources]
  rw [sources_uniform sk false LState.init (TapeDigest.init tape) (startLaw sk p)]
  unfold Circuit.honestLaw Circuit.honestGame
  rw [simulateQ_bind, roSim.run'_liftM_bind, map_bind]
  apply congrArg evalSPMF
  apply bind_congr
  intro start
  unfold startLaw Circuit.honestFrom
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, map_bind]
  apply bind_congr
  intro z
  simp only [tailLaw, honestLogged, Bool.false_or, a3, inner3, StateT.run'_eq]
  rfl

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.bridgeLaw
