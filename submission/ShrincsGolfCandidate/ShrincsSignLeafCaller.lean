import ShrincsGolfCandidate.ShrincsSignLeafMemory
import ShrincsGolfCandidate.ShrincsSignPairCaller

/-! Complete signing leaves restore the caller's registers and return address. -/
namespace ShrincsGolfCandidate.ShrincsSignLeafCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignXmssEpilogue (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem setup_saved (depth : Fin 10) (s : MachineState) (i : Fin 10) :
    ((ShrincsSignLeafEntry.setup depth).toState s).getMem
      (BitVec.ofNat 64 (stack depth+640+8*i.val)) = s.getReg (savedReg i) := by
  fin_cases depth <;> fin_cases i <;> rfl

theorem compressed_stack (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignLeafExecution.compressed hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) :=
  ShrincsSignLeafExecution.compress_stack hash depth (ShrincsSignLeafChains.result hash depth s)

theorem restored_register (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 10) :
    (ShrincsSignLeafExecution.result hash depth s).getReg (savedReg i) = s.getReg (savedReg i) := by
  rw [ShrincsSignLeafExecution.result,
    ShrincsSignXmssEpilogue.register _ _ (compressed_stack hash depth s) i,
    ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact (ShrincsSignLeafMemory.compressed hash depth s _
    (by fin_cases depth <;> fin_cases i <;> decide)).trans (setup_saved depth s i)

theorem return_pc (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignLeafExecution.result hash depth s).pc =
      s.getReg .x1 &&& 18446744073709551614#64 := by
  rw [ShrincsSignLeafExecution.result,
    ShrincsSignXmssEpilogue.return_pc _ _ (compressed_stack hash depth s)]
  have ha : BitVec.ofNat 64 (stack depth) + 712 = BitVec.ofNat 64 (stack depth+712) := by
    rw [BitVec.ofNat_add]
    rfl
  rw [ha, ShrincsSignLeafMemory.compressed hash depth s _ (by fin_cases depth <;> decide)]
  have hs : ((ShrincsSignLeafEntry.setup depth).toState s).getMem
      (BitVec.ofNat 64 (stack depth+712)) = s.getReg .x1 := by
    simpa only [savedReg, Nat.add_assoc] using setup_saved depth s ⟨9,by decide⟩
  rw [hs]

theorem return_stack (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignLeafExecution.result hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth+720) := by
  change (ShrincsSignLeafExecution.compressed hash depth s).getReg .x2 + 720#64 = _
  rw [compressed_stack, BitVec.ofNat_add]

end ShrincsGolfCandidate.ShrincsSignLeafCaller
#print axioms ShrincsGolfCandidate.ShrincsSignLeafCaller.restored_register
#print axioms ShrincsGolfCandidate.ShrincsSignLeafCaller.return_pc
#print axioms ShrincsGolfCandidate.ShrincsSignLeafCaller.return_stack
