import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCoupling
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSticky
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests JointSecurity JointIdeal
open V3.SecPlanting (Words)
open scoped ENNReal
set_option maxHeartbeats 260000
set_option maxRecDepth 8500
variable {E : Finset Query}
abbrev Outcome (α : Type) := ((Option α × Running) × Monitor) × JointForward.Driver
def Includes {α : Type} (t : Tables E) (event : Outcome α→Prop) :=
  ∀z,Sticky.Hit t.key z.1.1.2 (z.1.2,z.2)→event z

noncomputable def eager {α : Type} (t : Tables E) (memo : QueryCache HashSpec) (p : OracleComp Play α)
    (u : Nat) (s : Running) (trace : List Query) :=
  ($ᵗ Words E) >>= fun w=>idealRun (t.complete memo w) t.key p u s.log trace

abbrev startAt (s : Running) (d : SparseAdvance.State) : JointForward.Combined :=
  ((s.shadow.seen,false),d,false)

noncomputable def exec {α : Type} (t : Tables E) (p : OracleComp Play α) (s : Running) (d : SparseAdvance.State) :=
  JointForward.run t.lo t.normal (play t.hi p s) (startAt s d)

def Comparison {α : Type} (t : Tables E) (Q : Nat) (P : α→GameLog→Prop) (event : Outcome α→Prop)
    (p : OracleComp Play α) : Prop :=
  ∀ (memo : QueryCache HashSpec) (d : SparseAdvance.State) (u : Nat) (s : Running) (tr : List Query),
  Links t memo d s → Q≤u+s.credit.left →
  Pr[CutWin P Q | eager t memo p u s tr]≤Pr[event | exec t p s d]

theorem over_budget {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp Play α) (u Q : Nat)
    (log : GameLog) (trace : List Query) (P : α→GameLog→Prop) (over : Q<u) :
    Pr[CutWin P Q | idealRun h sk p u log trace]=0 := by
  apply probEvent_eq_zero_iff.mpr
  intro z zhit prize
  exact (not_le_of_gt over) ((idealRun_monotone h sk p u log trace z zhit).1.trans prize.1)

theorem over_lifetime {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp Play α) (u Q : Nat)
    (log : GameLog) (trace : List Query) (P : α→GameLog→Prop) (over : LIFETIME<log.length) :
    Pr[CutWin P Q | idealRun h sk p u log trace]=0 := by
  apply probEvent_eq_zero_iff.mpr
  intro z zhit prize
  exact (not_le_of_gt over) ((idealRun_monotone h sk p u log trace z zhit).2.trans prize.2.1)
end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.over_budget
