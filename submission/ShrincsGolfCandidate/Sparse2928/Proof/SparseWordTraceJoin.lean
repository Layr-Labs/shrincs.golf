import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordBudget
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifier

namespace ShrincsGolfCandidate.Sparse2928.WordSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests PublicSign PublicVerify
open scoped ENNReal
set_option maxHeartbeats 370000
set_option maxRecDepth 7800

theorem trace_bind {α β : Type} (h : Hash) (p : OracleComp World α) (k : α→OracleComp World β) :
    trace h (p >>= k)=(do let v←trace h p;let z←trace h (k v.1);pure (z.1,v.2++z.2)) := by
  induction p using OracleComp.inductionOn with
  | pure a=>simp only [pure_bind,trace,construct_pure,List.nil_append];simp
  | query_bind q f ih=>
    simp only [bind_assoc,trace,construct_query_bind,bind_map_left]
    apply bind_congr
    intro v
    change prepend q <$> trace h (f v >>= k)=_
    rw [ih,map_bind]
    apply bind_congr
    intro x
    simp only [map_bind,map_pure]
    cases q <;> rfl

theorem trace_hash {α : Type} (h : Hash) (p : M α) :
    trace h (liftM p : OracleComp World α)=pure (run h p,V3.SecFinish.queryTrace h p) := by
  induction p using OracleComp.inductionOn with
  | pure a=>rfl
  | query_bind q f ih=>
    rw [liftM_bind]
    change trace h ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun x=>liftM (f x))=_
    simp only [trace,construct_query_bind,V3.SecTransfer.fixed,pure_bind]
    change prepend (.inr q) <$> trace h (liftM (f (h q)))=_
    rw [ih,map_pure];rfl

theorem traced_verifier {α : Type} (h : Hash) (before : OracleComp World α) (m : α→Message)
    (pk : α→PublicKey) (sig : α→Wire.Signature) :
    trace h (before >>= fun a=>liftM (verify (m a) (pk a) (sig a))) =
      (fun v=>(run h (verify (m v.1) (pk v.1) (sig v.1)),
        v.2++V3.SecFinish.queryTrace h (verify (m v.1) (pk v.1) (sig v.1)))) <$> trace h before := by
  rw [trace_bind]
  simp only [trace_hash,pure_bind,map_eq_pure_bind]

theorem trace_count {α : Type} (h : Hash) (p : OracleComp World α) (n : Nat) :
    (fun z=>(z.1,n+z.2.length)) <$> trace h p= (V3.SecTransfer.fixedRun h p).run n := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a=>simp only [trace,construct_pure,map_pure,V3.SecTransfer.fixedRun_pure,Nat.add_zero];rfl
  | query_bind q f ih=>
    rw [V3.SecTransfer.fixedRun_query]
    simp only [trace,construct_query_bind,map_bind,Functor.map_map]
    apply bind_congr
    intro v
    cases q with
    | inl coin=>exact ih v n
    | inr r=>
      have eq : (fun z : α×List Query=>(z.1,n+(prepend (.inr r) z).2.length))=
          fun z=>(z.1,(n+1)+z.2.length) := by
        funext z;simp [prepend,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      change (fun z : α×List Query=>(z.1,n+(prepend (.inr r) z).2.length)) <$> trace h (f v)=_
      rw [eq]
      exact ih v (n+1)

end ShrincsGolfCandidate.Sparse2928.WordSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.traced_verifier
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.trace_count
