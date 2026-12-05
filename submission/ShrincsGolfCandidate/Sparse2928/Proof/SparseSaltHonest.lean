/- Honest signatures are normalized: the two bytes above their 112-bit nonce are zero, so the
   transmitted 2,926-byte form loses nothing. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperHonestWire
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltWire

namespace ShrincsGolfCandidate.Sparse2928.Wire
open ShrincsGolf
set_option exponentiation.threshold 30000
set_option maxRecDepth 12000

theorem view_nonce (w : Signature) : (view w).1.nonce = w.extractLsb' 0 128 := rfl

theorem pack_nonce (p : Parts) : (pack p).extractLsb' 0 128 = p.nonce := by
  rw [← view_nonce]
  simp only [pack, Equiv.apply_symm_apply]

theorem normalized_encode (p : Decoded) (zero : p.nonce.extractLsb' 112 16 = 0) :
    normalized (encodeNodes p) := by
  have lo : (encodeNodes p).extractLsb' 0 128 = p.nonce := pack_nonce (nodesToParts p)
  unfold normalized
  rw [← zero, ← lo]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have a : 112 + i < 128 := by omega
  simp only [BitVec.getLsbD_extractLsb', hi, a, decide_true, Bool.true_and, Nat.zero_add]

end ShrincsGolfCandidate.Sparse2928.Wire

namespace Sparse2928
open ShrincsGolf ShrincsGolfCandidate.V3 Requests

/-- The two bytes above the 112-bit nonce are zero. -/
theorem nonceOf_top (seed : BitVec 256) : (nonceOf seed).extractLsb' 112 16 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have a : ¬ 112 + i < 64 := by omega
  have b : ¬ 16 + (112 + i - 64) < 64 := by omega
  simp only [nonceOf, Spec.packNode16, saltNode, loNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, a, b, if_false,
    decide_true, decide_false, Bool.true_and, Bool.false_and]
  simp

end Sparse2928

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp PublicVerify

/-- Every signature the specification produces is normalized. -/
theorem normalized_of_sign (h : Hash) (sk : SecretKey) (m : Message) (w : Wire.Signature)
    (signed : run h (sign sk m) = some w) : Wire.normalized w := by
  simp only [run, sign, evalWithAnswerFn_map] at signed
  obtain ⟨p, e, eq⟩ := Option.map_eq_some_iff.mp signed
  subst w
  obtain ⟨c, t, a, _, _, rfl⟩ := UpperSecurity.authentic_sign_data h sk m p e
  exact Wire.normalized_encode _ (_root_.Sparse2928.nonceOf_top _)

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.normalized_of_sign
