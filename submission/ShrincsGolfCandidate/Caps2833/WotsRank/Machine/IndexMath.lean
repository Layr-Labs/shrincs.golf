import Init
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 800000
/-- The compiler narrows a limb index to 32 bits and scales it by four. -/
theorem limb_byte_offset (index width : Nat) (small : index*width<2^32) :
    (((BitVec.ofNat 64 index * BitVec.ofNat 64 width) <<< 32) >>> 30) =
      BitVec.ofNat 64 (4*width*index) := by
  let k:=index*width
  have prod : BitVec.ofNat 64 index * BitVec.ofNat 64 width=BitVec.ofNat 64 k := by
    exact (BitVec.ofNat_mul ..).symm
  rw [prod,show 4*width*index=4*k by unfold k; rw [Nat.mul_assoc,Nat.mul_comm width index]]
  apply BitVec.eq_of_toNat_eq
  have kb : k<4294967296 := small
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem width_count (width : Nat) (small : width≤4) :
    (BitVec.ofNat 64 width <<< 5) = BitVec.ofNat 64 (32*width) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega
#print axioms limb_byte_offset
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbBits

theorem clear32 (x : BitVec 32) : x.setWidth 64 >>> 32 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have hx:=x.isLt
  simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem clear64 (x : BitVec 32) : x.setWidth 64 >>> 64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have hx:=x.isLt
  simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem mask64 (x : BitVec 64) : 18446744073709551615#64 &&& x=x := BitVec.allOnes_and
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbBits
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem boundedPair (x y : U64) : pairNat x y<2^128 := by
  have a:=x.isLt; have b:=y.isLt; unfold pairNat; omega

theorem pair_sub_mod (a b c d : U64) :
    pairNat (a-c) (b-d-borrow a c) = (2^128 + pairNat a b - pairNat c d)%(2^128) := by
  have A:=a.isLt; have B:=b.isLt; have C:=c.isLt; have D:=d.isLt
  unfold pairNat borrow
  split <;> simp only [BitVec.toNat_sub,show (1:U64).toNat=1 from rfl,show (0:U64).toNat=0 from rfl] <;> omega

theorem rearrangeHigh (x y z f : U64) : x-y-(z-f)=(x-y-z)+f := by
  apply BitVec.eq_of_toNat_eq
  have X:=x.isLt; have Y:=y.isLt; have Z:=z.isLt; have F:=f.isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_add]; omega

/-- The compiler subtracts the old CDF before it adds the new one. The intermediate pair may wrap. -/
theorem rerank (a b c d e f : U64)
    (ordered : pairNat e f ≤ pairNat c d) (inside : pairNat c d-pairNat e f≤pairNat a b) :
    pairNat ((a-c)+e) (b-d-(borrow a c - f)+borrow ((a-c)+e) (a-c))=
      pairNat a b-(pairNat c d-pairNat e f) := by
  rw [rearrangeHigh,pair_add_mod,pair_sub_mod]
  have A:=boundedPair a b; have B:=boundedPair c d; have C:=boundedPair e f
  omega

#print axioms rerank
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end
