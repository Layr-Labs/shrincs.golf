import ShrincsGolfCandidate.ShrincsSecurityLabelAccess
/-! Interpret the finite signing query program with any lawful label-reading monad. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelInterpreter
open ShrincsGolf SLHDSA OracleComp OracleSpec ShrincsSecurityDigestSignature ShrincsSecurityLabelSign ShrincsSecurityHashSites
open ShrincsSecurityLabelAccess (Spec Program ask)
open ShrincsSecurityXmssPayload (Pos)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {M : Type → Type} [Monad M] [LawfulMonad M] (impl : QueryImpl Spec M)

private theorem collect {n : Nat} {X : Type} (f : Fin n → Program X) : simulateQ impl (Vector.ofFnM f) = Vector.ofFnM (fun i => simulateQ impl (f i)) := by
  induction n with
  | zero => simp only [Vector.ofFnM_zero,simulateQ_pure]
  | succ n ih => rw [Vector.ofFnM_succ,Vector.ofFnM_succ,simulateQ_bind,ih]; simp only [simulateQ_bind,simulateQ_pure]

private theorem fors_map (p : Parts) : simulateQ impl (fors ask p) = fors impl p := by
  simp only [fors,collect,simulateQ_bind,simulateQ_pure,ask,simulateQ_HasQuery_query]

private theorem xmss_map (pos : Pos) (m : Node) : simulateQ impl (xmss ask pos m) = xmss impl pos m := by
  simp only [xmss,collect,simulateQ_bind,simulateQ_pure,ask,simulateQ_HasQuery_query]

private theorem layers_map (pos : Pos) (n : Nat) (h : pos.layer.val+n=5) (m : Node) : simulateQ impl (layers ask pos n h m) = layers impl pos n h m := by
  induction n using Nat.twoStepInduction generalizing pos m with
  | zero => simp only [layers,simulateQ_pure]
  | one => simp only [layers,simulateQ_bind,simulateQ_pure,xmss_map]
  | more n _ ih => simp only [layers,simulateQ_bind,simulateQ_pure,ask,simulateQ_HasQuery_query,xmss_map,ih]

theorem signature (r d : BitVec 256) : simulateQ impl (labelSign ask r d) = labelSign impl r d := by
  simp only [labelSign,simulateQ_bind,simulateQ_pure,fors_map,layers_map,ask,simulateQ_HasQuery_query]
theorem evaluate (g : Source → Node) (r d : BitVec 256) : evalWithAnswerFn g (labelSign ask r d) = (labelSign (M:=Id) g r d).run := signature (M:=Id) g r d
end ShrincsGolfCandidate.ShrincsSecurityLabelInterpreter
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelInterpreter.signature
