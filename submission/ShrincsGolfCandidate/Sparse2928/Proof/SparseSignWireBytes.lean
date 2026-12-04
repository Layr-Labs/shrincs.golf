import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignClear
namespace ShrincsGolfCandidate.Sparse2928.SignWireBytes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxRecDepth 14000
set_option maxHeartbeats 900000
/-- Each bit of byte replacement belongs either to the new byte or to the surviving word. -/
theorem replace_bit (w : Word) (v : BitVec 8) (j n : Nat) (hn : n<64) :
    (replaceByte w j v).getLsbD n=if 8*j≤n ∧ n<8*j+8 then v.getLsbD (n-8*j) else w.getLsbD n := by
  have mask (i : Nat) : (255#64).getLsbD i = decide (i<8) := by
    by_cases h:i<64
    · interval_cases i <;> rfl
    · exact (BitVec.getLsbD_of_ge (255#64) i (Nat.le_of_not_lt h)).trans (by simp [show ¬i<8 by omega])

  simp only [replaceByte,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend,BitVec.getLsbD_setWidth,mask,hn,decide_true,Bool.true_and,Nat.mul_comm j 8]
  by_cases b:n<8*j
  · simp [b,show ¬8*j≤n by omega]
  · have lower:8*j≤n := by omega
    by_cases u:n<8*j+8
    · simp [b,lower,u,show n-8*j<8 by omega,show n-8*j<64 by omega]
    · have gone : v.getLsbD (n-8*j)=false := BitVec.getLsbD_of_ge v _ (by omega)
      simp [b,lower,u,show ¬n-8*j<8 by omega,gone]

theorem byte_at (s : MachineState) (dst a : Word) (v : BitVec 8) :
    (s.setByte dst v).getByte a=if a=dst then v else s.getByte a := by
  have one (w : Word) (i j : Nat) (hi : i<8) (hj : j<8) :
      extractByte (replaceByte w j v) i=if i=j then v else extractByte w i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases eq:i=j
    · subst j;rw [if_pos rfl]
      simp only [extractByte,BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hk,decide_true,Bool.true_and]
      rw [replace_bit _ _ _ _ (by omega),if_pos (by omega)]
      congr 1 <;> omega
    · rw [if_neg eq]
      simp only [extractByte,BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hk,decide_true,Bool.true_and]
      rw [replace_bit _ _ _ _ (by omega),if_neg (by omega)]
  change extractByte ((s.setMem (alignToDword dst) _).getMem (alignToDword a)) (byteOffset a)=_
  rw [getMem_setMem]
  by_cases same:alignToDword a=alignToDword dst
  · rw [if_pos same,one _ _ _ (by rw [byteOffset_eq];omega) (by rw [byteOffset_eq];omega)]
    have same' : byteOffset a=byteOffset dst ↔ a=dst := by
      constructor
      · intro eq;apply BitVec.eq_of_toNat_eq
        have h:=congrArg BitVec.toNat same
        rw [alignToDword_toNat,alignToDword_toNat] at h
        rw [byteOffset_eq,byteOffset_eq] at eq;omega
      · rintro rfl;rfl
    by_cases h:a=dst
    · rw [if_pos (same'.mpr h),if_pos h]
    · rw [if_neg (fun h' => h (same'.mp h')),if_neg h];simp [MachineState.getByte,same]
  · rw [if_neg same,if_neg (fun e=>same (congrArg alignToDword e))]
    rfl

theorem byte_valid {n : Nat} (hn:n<2^24) : accessValid (BitVec.ofNat 64 n) 1 := by
  unfold accessValid rangeValid
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.mod_one,decide_true,Bool.and_true,decide_eq_true_eq]
  change n+1≤2^24;omega
end ShrincsGolfCandidate.Sparse2928.SignWireBytes
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireBytes.byte_at
