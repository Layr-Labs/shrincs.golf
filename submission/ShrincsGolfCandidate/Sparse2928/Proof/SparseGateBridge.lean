import ShrincsGolfCandidate.Sparse2928.Proof.SparseModel
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigestGate

namespace Sparse2928
open ShrincsGolfCandidate.Sparse2928

theorem digest_limit : DigestGate.limit = acceptCountF := by decide +kernel

theorem gate_agrees (x : BitVec 256) : (DigestGate.decode x).isSome = hmsgAccept x := by
  apply Bool.eq_iff_iff.mpr
  rw [DigestGate.accept,digest_limit,hmsgAccept,decide_eq_true_eq,
    Nat.div_lt_iff_lt_mul (by decide : 0 < population)]
  exact (Nat.mul_comm copies population) ▸ Iff.rfl

end Sparse2928
