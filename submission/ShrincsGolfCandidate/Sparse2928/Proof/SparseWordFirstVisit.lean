import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperRawWord
import ShrincsGolfCandidate.V3.SecTransfer

namespace ShrincsGolfCandidate.Sparse2928.WordSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests
open scoped ENNReal
set_option maxHeartbeats 300000
set_option maxRecDepth 6400

def prepend {α : Type} (q : World.Domain) (z : α×List Query) : α×List Query :=
  match q with
  | .inl _=>z
  | .inr v=>(z.1,v::z.2)

/-- Evaluate the actual world program with independent private coin draws and keep every
raw SHA input in evaluation order. A caller can expand its signing and verifying algorithms
through their real `HashSpec` programs. -/
noncomputable def trace {α : Type} (h : Hash) (p : OracleComp World α) : ProbComp (α×List Query) :=
  OracleComp.construct (fun a=>pure (a,[])) (fun q _ cont=>do
    let x←V3.SecTransfer.fixed h q
    prepend q <$> cont x) p

theorem forget_trace {α : Type} (h : Hash) (p : OracleComp World α) :
    Prod.fst <$> trace h p=simulateQ (V3.SecTransfer.fixed h) p := by
  induction p using OracleComp.inductionOn with
  | pure a=>rfl
  | query_bind q f ih=>
    simp only [trace,construct_query_bind,map_bind,simulateQ_bind,simulateQ_spec_query,Functor.map_map]
    apply bind_congr
    intro x
    cases q <;> exact ih x

noncomputable def visit {α : Type} (h : Hash) (p : OracleComp World α) (q : Query) : ENNReal :=
  Pr[fun z=>q∈z.2 | trace h p]

/-- Replacing the answer at a fixed input cannot affect whether the program ever reaches
that input. At the instant of the first request it has yet to inspect the changed value. -/
theorem unchanged_first_visit {α : Type} (h : Hash) (p : OracleComp World α) (q : Query) (v : BitVec 256) :
    visit (Function.update h q v) p q=visit h p q := by
  induction p using OracleComp.inductionOn with
  | pure a=>rfl
  | query_bind next f ih=>
    rcases next with coin|read
    · simp only [visit,trace,construct_query_bind,V3.SecTransfer.fixed,probEvent_bind_eq_expectedValue,probEvent_map]
      apply congrArg (expectedValue _)
      funext x
      exact ih x
    · simp only [visit,trace,construct_query_bind,V3.SecTransfer.fixed,pure_bind,probEvent_map,Function.comp_def,prepend]
      by_cases eq:q=read
      · subst read;simp
      · simp only [List.mem_cons,eq,false_or,Function.update_of_ne (Ne.symm eq)]
        exact ih (h read)

theorem eager_update (E : Finset Query) (q : E) (w : E→BitVec 256) (v : BitVec 256) :
    V3.SecTransfer.extend E ∅ (Function.update w q v)=Function.update (V3.SecTransfer.extend E ∅ w) q.val v := by
  classical
  funext x
  by_cases yes:x=q.val
  · subst x;simp [V3.SecTransfer.extend,q.property]
  · by_cases inside:x∈E
    · have ne:(⟨x,inside⟩:E)≠q:=fun e=>yes (congrArg Subtype.val e)
      simp [V3.SecTransfer.extend,inside,Function.update_of_ne ne,Function.update_of_ne yes]
    · simp [V3.SecTransfer.extend,inside,Function.update_of_ne yes]

private theorem novel_finite {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D→BitVec 256)]
    {α : Type} (q : D) (f : (D→BitVec 256)→ProbComp α) :
    𝒮[($ᵗ (D→BitVec 256)) >>= f]=
      𝒮[do let g←$ᵗ (D→BitVec 256);let v←$ᵗ (BitVec 256);f (Function.update g q v)] := by
  have eq:=evalSPMF_uniformSample_bind_update (R:=BitVec 256) q
  have transport:=congrArg (fun m=>m >>= fun t=>𝒮[f t]) eq
  simp only [evalSPMF_bind,evalSPMF_pure,bind_assoc,pure_bind] at transport ⊢
  have swap:=evalSPMF_bind_bind_swap ($ᵗ (D→BitVec 256)) ($ᵗ BitVec 256) (fun g v=>f (Function.update g q v))
  simp only [evalSPMF_bind] at swap
  exact transport.symm.trans swap.symm

theorem mean_repaint {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D→BitVec 256)]
    (q : D) (F : (D→BitVec 256)→ENNReal) :
    expectedValue ($ᵗ (D→BitVec 256)) F =
      expectedValue ($ᵗ (D→BitVec 256)) (fun g=>expectedValue ($ᵗ BitVec 256) (fun v=>F (Function.update g q v))) := by
  have law:=novel_finite q (fun g=>pure g)
  have ex : expectedValue (($ᵗ (D→BitVec 256)) >>= fun g=>pure g) F =
      expectedValue (do let g←$ᵗ (D→BitVec 256);let v←$ᵗ BitVec 256;pure (Function.update g q v)) F := by
    unfold expectedValue
    apply tsum_congr;intro z
    simp only [probOutput_def,law]
  simpa only [expectedValue_bind,expectedValue_pure] using ex

end ShrincsGolfCandidate.Sparse2928.WordSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.unchanged_first_visit
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.mean_repaint
