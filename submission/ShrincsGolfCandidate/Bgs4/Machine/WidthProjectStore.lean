import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectStep
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectHash
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base

theorem clear_ordinary (a : BitVec 256) (k : Nat) (hk : k=0 ∨ k=64 ∨ k=192) :
    (clear a).extractLsb' k 64 = a.extractLsb' k 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [bit_clear _ _ (by omega),if_neg (by omega)]

theorem clear_third (a : BitVec 256) :
    (clear a).extractLsb' 128 64 = a.extractLsb' 128 64 &&& (~~~1#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,BitVec.getLsbD_not,hi,
    decide_true,Bool.true_and,BitVec.getLsbD_one]
  rw [bit_clear _ _ (by omega)]
  by_cases e : i=0 <;> simp_all

theorem placed (s : MachineState) (a : BitVec 256) :
    (writeHash s a).setMem (s.getReg .x12+16)
      ((writeHash s a).getMem (s.getReg .x12+16) &&& (~~~1#64))=writeHash s (clear a) := by
  let w := s.getReg .x12
  have read := (writeHash_getMem_words s a).2.2.1
  change (writeHash s a).getMem (w+16)=a.extractLsb' 128 64 at read
  change (writeHash s a).setMem (w+16) ((writeHash s a).getMem (w+16) &&& _) = _
  rw [read,←clear_third]
  simp only [writeHash,MachineState.writeWords,MachineState.setMem,MachineState.setPC,
    clear_ordinary _ 0 (.inl rfl),clear_ordinary _ 64 (.inr (.inl rfl)),clear_ordinary _ 192 (.inr (.inr rfl)),
    BitVec.add_assoc]
  congr 1;funext x
  change (if x==w+16 then _ else if x==w+24 then _ else if x==w+16 then _ else _) =
          (if x==w+24 then _ else if x==w+16 then _ else _)
  by_cases e : x=w+16
  · have ne : x≠w+24 := by
      rw [e];intro hh
      have h : (16:Word)=24 := add_left_cancel hh
      exact (by decide : (16:Word)≠24) h
    simp [e,show w+16≠w+24 from e ▸ ne]
  · have e2 : x≠w+16#64 := e
    simp [e2]

theorem hash_pc (s : MachineState) (p : Word) (a : BitVec 256) :
    writeHash (s.setPC p) a=(writeHash s a).setPC (p+4) := rfl
theorem input_pc (s : MachineState) (p : Word) : hashInput (s.setPC p)=hashInput s := rfl
theorem valid_pc (s : MachineState) (p : Word) : hashArgumentsValid (s.setPC p)=hashArgumentsValid s := rfl
#print axioms placed
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
