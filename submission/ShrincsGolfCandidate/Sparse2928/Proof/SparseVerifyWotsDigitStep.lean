import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsDigitStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
abbrev W := BitVec.ofNat 64
shrincs_block lowStep := symRunAux {} (Images.verifyCode.drop 369) 0x15c4 8 SymState.init
shrincs_block highStep := symRunAux {} (Images.verifyCode.drop 411) 0x166c 13 SymState.init

abbrev W32 := BitVec.ofNat 32
private theorem shrink (v : Nat) : (W v).setWidth 32 = W32 v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd,show 2^32 ∣ 2^64 by decide]

private theorem positive (v : Nat) (h : v<2^31) : (W32 v).signExtend 64 = W v := by
  have ms : (W32 v).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v<2^32)]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false ms,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : v<2^32)]

private theorem subrem (z d : Nat) (dz : 0<d) (dr : d<2^31) :
    (((W z).truncate 32-(W (z/d)*W d).truncate 32)).signExtend 64=W (z%d) := by
  rw [BitVec.ofNat_mul_ofNat]
  change ((W z).setWidth 32-(W ((z/d)*d)).setWidth 32).signExtend 64=_
  rw [shrink,shrink]
  have e : W32 z=W32 (z%d)+W32 (z/d*d) := by
    rw [BitVec.ofNat_add_ofNat,Nat.mul_comm (z/d) d,Nat.mod_add_div]
  rw [e,BitVec.add_sub_cancel,positive _ ((Nat.mod_lt _ dz).trans dr)]

theorem one_digit (z d : Nat) (r : 0<d) (small : d<2^31) (fit : z<2^64) :
    let q := rv64_divu (W z) (W d)
    q=W (z/d) ∧ (((W z).truncate 32)-((q*W d).truncate 32)).signExtend 64 = W (z%d) := by
  intro q
  have eq : q=W (z/d) := VerifyDecodeDivWord.divide _ _ r small fit
  exact ⟨eq,eq ▸ subrem z d r small⟩

theorem add_digit (total delta : Nat) (small : total+delta<2^31) :
    (((W total).truncate 32)+((W delta).truncate 32)).signExtend 64 = W (total+delta) := by
  change (((W total).setWidth 32)+((W delta).setWidth 32)).signExtend 64=_
  rw [shrink,shrink,BitVec.ofNat_add_ofNat]
  exact positive _ small

end ShrincsGolfCandidate.Sparse2928.VerifyWotsDigitStep
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsDigitStep.one_digit
