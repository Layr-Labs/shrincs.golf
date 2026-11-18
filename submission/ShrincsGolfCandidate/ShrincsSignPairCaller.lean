import ShrincsGolfCandidate.ShrincsSignPairMemory

/-! Internal-node epilogues restore the caller from the preserved stack frame. -/
namespace ShrincsGolfCandidate.ShrincsSignPairCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignPairHelper (stack)
open ShrincsSignXmssEpilogue (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem slot_address (depth : Fin 10) (i : Fin 10) :
    BitVec.ofNat 64 (stack depth) + BitVec.ofNat 64 (640+8*i.val) =
      BitVec.ofNat 64 (stack depth+640+8*i.val) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem restored_register (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 10) :
    (ShrincsSignPairExecution.result hash depth s).getReg (savedReg i) =
      s.getMem (BitVec.ofNat 64 (stack depth+640+8*i.val)) := by
  rw [ShrincsSignPairExecution.result,
    ShrincsSignXmssEpilogue.register _ _ (ShrincsSignPairExecution.hashed_stack hash depth s) i, slot_address]
  exact ShrincsSignPairMemory.hashed_saved hash depth s _ (by fin_cases depth <;> fin_cases i <;> decide)

theorem return_pc (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignPairExecution.result hash depth s).pc =
      s.getMem (BitVec.ofNat 64 (stack depth+712)) &&& 18446744073709551614#64 := by
  rw [ShrincsSignPairExecution.result,
    ShrincsSignXmssEpilogue.return_pc _ _ (ShrincsSignPairExecution.hashed_stack hash depth s)]
  have ha : BitVec.ofNat 64 (stack depth) + 712 = BitVec.ofNat 64 (stack depth+712) := by
    rw [BitVec.ofNat_add]
    rfl
  rw [ha, ShrincsSignPairMemory.hashed_saved hash depth s _ (by fin_cases depth <;> decide)]

theorem return_stack (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignPairExecution.result hash depth s).getReg .x2 =
      BitVec.ofNat 64 (stack depth+720) := by
  change (ShrincsSignPairExecution.hashed hash depth s).getReg .x2 + 720#64 = _
  rw [ShrincsSignPairExecution.hashed_stack, BitVec.ofNat_add]

end ShrincsGolfCandidate.ShrincsSignPairCaller
#print axioms ShrincsGolfCandidate.ShrincsSignPairCaller.restored_register
#print axioms ShrincsGolfCandidate.ShrincsSignPairCaller.return_pc
