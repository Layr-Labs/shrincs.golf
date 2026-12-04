import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSecret
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTerminal
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore
set_option maxHeartbeats 300000
set_option maxRecDepth 5300

/-- A blind public request can consult only the residual cell at its own address. -/
theorem request_cell (g : Table Site) (hi : HighTable Site) (a b : Hash) (q : Query)
    (same : @Eq (BitVec 256) (a q) (b q)) (s : State Site) (flag : Bool) :
    (simulateQ (fixedMonitor g a) (request registered hi q s)).run (s.seen,flag)=
    (simulateQ (fixedMonitor g b) (request registered hi q s)).run (s.seen,flag) := by
  have read (dest : Option Site) (bad : Bool) :
      (simulateQ (fixedMonitor g a) (readResidual q dest s)).run (s.seen,bad)=
      (simulateQ (fixedMonitor g b) (readResidual q dest s)).run (s.seen,bad) := by
    cases dest <;>
      simp only [readResidual,raw,test,simulateQ_bind,simulateQ_spec_query,
        simulateQ_pure,fixedMonitor,records,StateT.run_bind,StateT.run_pure,StateT.run,pure_bind,same]
  cases hc:s.cache q with
  | some y => simp only [request,hc,simulateQ_pure]
  | none =>
    cases hf:registered q with
    | none => simpa only [request,hc,hf] using read none flag
    | some f =>
      cases he:inspect s.seen f.inputs with
      | different => exact (by simpa only [request,hc,hf,he] using read (some f.site) flag)
      | known =>
        simp only [request,hc,hf,he,disclose,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
          fixedMonitor,records,StateT.run]
      | guess d x =>
        simp only [request,hc,hf,he,probe,simulateQ_bind,simulateQ_spec_query,
          fixedMonitor,records,StateT.run_bind,StateT.run,pure_bind]
        apply read

/-- Public tag-three cache entries already read by the blind interpreter also
    occur in the tracked tape cache. -/
def DigestCache (s : State Site) (st : V3.SparseAdvance.State) : Prop :=
  ∀ q y, _root_.Sparse2928.tag q=3 → s.cache q=some y → st.cache q=some y

theorem replace_residual (g : Table Site) (a b : Hash) (s : State Site)
    (ok : Coherent registered g a s)
    (same : ∀ q y,s.cache q=some y → @Eq (BitVec 256) (a q) (b q)) :
    Coherent registered g b s := ⟨ok.seen,fun q y h=>(ok.cache q y h).trans (same q y h),ok.separated⟩

theorem cache_extension (g : Table Site) (normal dig : Hash) (s : State Site)
    (old new : V3.SparseAdvance.State) (ext : V3.SparseAdvance.Extends old new)
    (matchCache : DigestCache s old) (ok : Coherent registered g (plainResidual normal dig old) s) :
    DigestCache s new ∧ Coherent registered g (plainResidual normal dig new) s := by
  constructor
  · exact fun q y tag hit=>ext q y (matchCache q y tag hit)
  · apply replace_residual g _ _ s ok
    intro q y hit
    by_cases t:_root_.Sparse2928.tag q=3
    · have a:=matchCache q y t hit
      simp only [plainResidual,if_pos t,a,ext q y a]
    · simp only [plainResidual,if_neg t]

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.request_cell
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.cache_extension
