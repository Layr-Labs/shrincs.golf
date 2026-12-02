import ShrincsGolfCandidate.ShrincsSignSecretCall

/-! Saved outer-loop registers survive signing secret-node generation. -/
namespace ShrincsGolfCandidate.ShrincsSignSecretPreserved
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainPreserved (reg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem return_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignSecretHelper.returnNode depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases depth <;> rfl

private theorem frame_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignSecretHelper.frame depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases depth <;> rfl

private theorem hash_reg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := by
  simp [writeHash, MachineState.writeWords]
  rfl

theorem helper_preserved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 8) :
    (ShrincsSignSecretHelper.returned depth s a).getReg (reg r) = s.getReg (reg r) := by
  rw [ShrincsSignSecretHelper.returned, return_preserved depth _ r,
    ShrincsSignSecretHelper.afterHash, hash_reg, frame_preserved depth s r]

theorem helper_x8 (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (ShrincsSignSecretHelper.returned depth s a).getReg .x8 = s.getReg .x8 :=
  helper_preserved depth s a 0

theorem call_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignSecretCall.callHash depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

theorem returned_preserved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 8) :
    (ShrincsSignSecretCall.returned depth s a).getReg (reg r) = s.getReg (reg r) :=
  (helper_preserved depth _ a r).trans (call_preserved depth s r)

end ShrincsGolfCandidate.ShrincsSignSecretPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignSecretPreserved.returned_preserved
