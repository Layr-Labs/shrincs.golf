import ShrincsGolfCandidate.Sparse2928.Proof.SparseProgramReceipt
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWorkBound
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePackage

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist PublicVerify
open scoped ENNReal

theorem roots_agree (h : Hash) (sk : SecretKey) (m : Message) : SignCost.RootsAgree roots h sk m where
  position := ft_position h sk m
  before_layer _ t _ left l right split a reached := actual_before h sk t left l right split a reached

theorem signing_work (h : Hash) (sk : SecretKey) (m : Message) :
    SignCost.cost (KeygenCost.weight true) h (sign sk m)≤_root_.Sparse2928.signWork roots h sk m :=
  SignCost.sign_cost_le roots h sk m (roots_agree h sk m)

theorem signing_moment (sk : SecretKey) (m : Message) :
    expectedValue _root_.Sparse2928.drawTable (fun F => (2 : ENNReal) ^ _root_.Sparse2928.signExponent
      (SignCost.cost (KeygenCost.weight true) (_root_.Sparse2928.extend ∅ F) (sign sk m))) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  refine (expectedValue_mono _root_.Sparse2928.drawTable (fun F=>?_)).trans (_root_.Sparse2928.signing_moment roots sk m)
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold _root_.Sparse2928.signExponent
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast signing_work (_root_.Sparse2928.extend ∅ F) sk m

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.signing_moment
