import ShrincsGolfCandidate.Caps2833.Security.NarrowTerminal
import ShrincsGolfCandidate.Caps2833.Security.CappedEvent

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer F5_2871.SecPlanting GameLog
open F5Caps2833.OracleSites F5Caps2833.PublicOracle
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def uncapped (a:Adversary sizes) (z:JointCells.Seeds) (f:Family) := game (staged verifier z f) a

private def enlarged {T:Type} [Fintype T] (existing hidden:Finset Query) (branches:T→Finset Query) : Finset Query := by
  classical
  exact existing∪hidden∪Finset.univ.biUnion branches

private theorem enlargement {T:Type} [Fintype T] (A B:Finset Query) (f:T→Finset Query) :
  A⊆enlarged A B f ∧ B⊆enlarged A B f ∧ ∀t,f t⊆enlarged A B f := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro q h;apply Finset.mem_union.mpr;left;exact Finset.mem_union_left _ h
  · intro q h;apply Finset.mem_union.mpr;left;exact Finset.mem_union_right _ h
  · intro t q h;apply Finset.mem_union.mpr;right;exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,h⟩

/-- The eager hash is random on every structured SHA address, every secret seed,
all physical paths, and every public address of every independent-labelled path. -/
def domain (a:Adversary sizes) := enlarged (JointCells.gameDomain a).val structuredQueries
  (fun t:JointCells.Seeds×Family=>footprint (uncapped a t.1 t.2))

attribute [local irreducible] enlarged JointCells.gameDomain structuredQueries footprint

theorem domain_spec (a:Adversary sizes):
   footprint (count (submission.game a) 0)⊆domain a ∧
   (∀k x,JointCells.loc k x∈domain a) ∧ structuredQueries⊆domain a ∧
   ∀z f,footprint (uncapped a z f)⊆domain a := by
  have t:=enlargement (JointCells.gameDomain a).val structuredQueries (fun t:JointCells.Seeds×Family=>footprint (uncapped a t.1 t.2))
  have i:=JointCells.domain_contains a
  unfold domain
  refine ⟨fun q h=>@t.1 q (@i.1 q h),?_,t.2.1,fun z f=>t.2.2 (z,f)⟩
  intro k x;exact @t.1 (JointCells.loc k x) (i.2 k x)

/-- Aborting at the first unaffordable SHA query preserves the measured win.
The private probes in every branch, including losing branches, are now bounded by Q. -/
theorem counted_limited (cert:Runs) (a:Adversary sizes) (Q:Nat) :
  Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
    expectedValue (CoinFamily.draw (uncapped a)) (fun g=>CoinFamily.liftRate (CoinFamily.ideal (domain a)
      (QueryLimit.capped g Q) QueryLimit.answer+invoice)) := by
  have ok:=domain_spec a
  let cut:=QueryLimit.adaptive_bound (domain a) ok.2.1 (uncapped a) Q
  change CoinFamily.tableEvent (domain a) ok.2.1 (response verifier a) (win Q) ≤ _ at cut
  exact (physical_table verifier verified (entries_real cert) a Q (domain a) ok.1 ok.2.1).trans
     cut

#print axioms domain_spec
#print axioms counted_limited
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
