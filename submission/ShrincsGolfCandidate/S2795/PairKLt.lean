import ShrincsGolfCandidate.S2795.PairKGen
import ShrincsGolfCandidate.S2795.PairET1
import ShrincsGolfCandidate.S2795.PairET3
import ShrincsGolfCandidate.S2795.PairET4
import ShrincsGolfCandidate.S2795.PairES2
set_option Elab.async false
/-! # Local tables of round 1 for two leaves, 15 leaves at once (`PairKLt.lean`) -/
namespace P512K
open P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit T14r := r4 [(4, uT4), (2, uT2), (1, uT1), (4, uT12), (2, uT10), (1, uT9)]
theorem T14r_eq : r4 [(4, uT4), (2, uT2), (1, uT1), (4, uT12), (2, uT10), (1, uT9)] = T14r := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit T8r := r4 [(1, uT8)]
theorem T8r_eq : r4 [(1, uT8)] = T8r := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit S14r := r4 [(4, uS4), (2, uS2), (1, uS1), (4, uS12), (2, uS10), (1, uS9)]
theorem S14r_eq : r4 [(4, uS4), (2, uS2), (1, uS1), (4, uS12), (2, uS10), (1, uS9)] = S14r := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit S8r := r4 [(1, uS8)]
theorem S8r_eq : r4 [(1, uS8)] = S8r := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
end P512K
