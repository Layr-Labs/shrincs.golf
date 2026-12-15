import ShrincsGolfCandidate.S2795.RedCircuit
import ShrincsGolfCandidate.S2795.WotsProof

/-! # Active hypertree ordering helper -/

namespace ShrincsGolfCandidate.S2795.Correct

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Red

theorem order_nodes (f : Nat → Node) (idx : Nat) : order idx (f idx) (f (idx ^^^ 1)) = (f (2 * (idx / 2)), f (2 * (idx / 2) + 1)) := by
  unfold order
  rw [xor_one_eq]
  split_ifs with h0
  · rw [show 2 * (idx / 2) = idx by omega]
  · rw [show 2 * (idx / 2) + 1 = idx by omega, show 2 * (idx / 2) = idx - 1 by omega]

end ShrincsGolfCandidate.S2795.Correct
