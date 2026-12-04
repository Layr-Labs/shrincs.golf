import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectStep
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectHash
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base Wire
theorem field_value (w sh mask val : Word) (r b v : Nat) (hr : sh.toNat % 64=r)
    (hb : mask.toNat=2^b-1) (hv : val.toNat=v) :
    testValue w sh mask val=0 ↔ w.toNat/2^r%2^b=v := by
  unfold testValue
  rw [add_neg_eq_zero,BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_ushiftRight,
    hr,hb,hv,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

theorem hdr_facts (s : MachineState) (h : hashArgumentsValid s=true) :
    unpackWord (hashInput s).2 0 = s.getMem (s.getReg .x10) ∧
    queryTag (hashInput s) = (s.getMem (s.getReg .x10)).toNat%256 ∧
    accessValid (s.getReg .x10) 8=true ∧ accessValid (s.getReg .x12+16) 8=true := by
  unfold hashArgumentsValid rangeValid at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨al,⟨np,mod⟩⟩,bound⟩,outal⟩,outbound⟩ := h
  let b := (s.getReg .x11).toNat/64
  have size : 64*b=(s.getReg .x11).toNat := by dsimp [b];omega
  have cap : 1 ≤ b := by omega
  have eq := hashInput_eq_mkQuery s _ b cap rfl (by rw [size];simp) al
    (by rw [size];unfold MEMORY_BYTES at bound;omega)
  rw [eq, query_word _ _ _ (by omega : 0<8*b),queryTag_mkQuery]
  simp only [Nat.mul_zero]
  have addr : s.getReg .x10 + BitVec.ofNat 64 0 = s.getReg .x10 := add_zero _
  rw [addr]
  refine ⟨rfl,rfl,accessValid_of_nat _ _ (by omega) al,?_⟩
  have out : (s.getReg .x12+16).toNat=(s.getReg .x12).toNat+16 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · unfold MEMORY_BYTES at outbound;change (s.getReg .x12).toNat+16<2^64;omega
  apply accessValid_of_nat <;> rw [out] <;> omega
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
