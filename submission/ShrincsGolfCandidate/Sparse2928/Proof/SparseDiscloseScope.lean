import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPublicRun
namespace ShrincsGolfCandidate.V3.SparseBlindGame
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BlindCore
set_option maxHeartbeats 210000
set_option maxRecDepth 6400
variable {D : Type} [DecidableEq D]

/-- Make a finite collection of authenticated labels available to both the
    simulated verifier and the monitor, charging no random-oracle requests. -/
def discloseAll : List D→Record D→OracleComp (Blind D) (Record D)
  | [],r=>pure r
  | d::ds,r=>do
      let label←disclose d
      discloseAll ds (Function.update r d (some label))

def filled (g : Table D) (prior : Record D) : List D→Record D
  | []=>prior
  | d::ds=>filled g (Function.update prior d (some (g d))) ds

theorem filled_at (g : Table D) (ds : List D) (r : Record D) (d : D) :
    filled g r ds d=(if d∈ds then some (g d) else r d) := by
  induction ds generalizing r with
  | nil=>simp [filled]
  | cons s ss ih=>
    simp only [filled,ih,List.mem_cons]
    by_cases member:d∈ss <;> by_cases same:d=s <;> simp [member,same,Function.update]

theorem discloseAll_fixed (g : Table D) (residual : Hash) (ds : List D)
    (r : Record D) (bad : Bool) :
    (simulateQ (fixedMonitor g residual) (discloseAll ds r)).run (r,bad)=
      pure (filled g r ds,filled g r ds,bad) := by
  induction ds generalizing r with
  | nil=>rfl
  | cons d ds ih=>
    simp only [discloseAll,simulateQ_bind,StateT.run_bind,disclose,simulateQ_spec_query,
      fixedMonitor,records,StateT.run,pure_bind,filled]
    exact ih _

theorem discloseAll_bill (g : Table D) (ds : List D) (r : Record D) :
    billed g (discloseAll ds r)=pure (filled g r ds,0) := by
  induction ds generalizing r with
  | nil=>rfl
  | cons d ds ih=>
    change billed g (disclose d >>= _) = _
    simp only [disclose,billed,construct_query_bind,filled]
    exact ih _

noncomputable def scopeSites [Fintype D] (scope : D→Prop) : List D := by
  classical
  exact (Finset.univ.filter scope).toList

theorem in_scope [Fintype D] (scope : D→Prop) (d : D) : d∈scopeSites scope ↔ scope d := by
  classical
  simp [scopeSites]

noncomputable def exposedValues (g : Table D) (scope : D→Prop) : Record D := by
  classical
  exact fun d=>if scope d then some (g d) else none

theorem scope_sound (g : Table D) (scope : D→Prop) : Sound g (exposedValues g scope) := by
  classical
  intro d v stored
  unfold exposedValues at stored
  split at stored
  next=>exact (Option.some.inj stored).symm
  next=>cases stored

theorem scope_update [Fintype D] (g : Table D) (old next : D→Prop)
    (grows : ∀d,old d→next d) :
    filled g (exposedValues g old) (scopeSites next)=exposedValues g next := by
  classical
  funext d
  rw [filled_at]
  by_cases hn:next d
  · simp [exposedValues,in_scope,hn]
  · have ho:¬old d:=fun a=>hn (grows d a)
    simp [exposedValues,in_scope,hn,ho]

end ShrincsGolfCandidate.V3.SparseBlindGame
#print axioms ShrincsGolfCandidate.V3.SparseBlindGame.discloseAll_fixed
#print axioms ShrincsGolfCandidate.V3.SparseBlindGame.discloseAll_bill
