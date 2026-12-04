import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnFlags
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnInputs
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputGame

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 290000
set_option maxRecDepth 8100
attribute [local irreducible] drawn live jointGame

theorem drawn_frame (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat)
    (inside : wordFootprint a Q⊆E) :
    Pr[bindingHit | drawn E a Q]≤expectedValue (drawn E a Q) (fun z=>((calls z).map UpperSecurity.circuitRate).sum) := by
  apply rates_binding E a Q inside
  exact drawn_input E a Q

/-- All bad events in the actual 2,928-byte finite-tape game have been charged:
    secret key, prior digest, upper word, binding circuit, and fresh coverage. -/
theorem all_flags (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat)
    (enough : 364031≤Q) (small : Q<2^127) (digest : Hash) (inside : wordFootprint a Q⊆E) :
    Pr[fun z=>(((keyHit z ∨ z.1.2.2=true) ∨ wordHit digest z) ∨ bindingHit z) ∨ z.1.2.1.hit=true | drawn E a Q]
      ≤(Q:ENNReal)/2^127 :=
  drawn_bad E a Q enough small digest (drawn_word E a Q digest inside) (drawn_frame E a Q inside)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.drawn_frame
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.all_flags
