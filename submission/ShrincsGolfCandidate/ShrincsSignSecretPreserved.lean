import ShrincsGolfCandidate.ShrincsSignSecretCall

/-! Saved outer-loop registers survive signing secret-node generation. -/
namespace ShrincsGolfCandidate.ShrincsSignSecretPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainPreserved (reg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem return_x8 (depth : Fin 10) (s : MachineState) :
    ((ShrincsSignSecretHelper.returnNode depth).toState s).getReg .x8 =
      s.getMem (BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth-8)) := by
  fin_cases depth <;> rfl

private theorem frame_x8 (depth : Fin 10) (s : MachineState) :
    ((ShrincsSignSecretHelper.frame depth).toState s).getMem
      (BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth-8)) = s.getReg .x8 := by
  fin_cases depth <;> rfl

private theorem hash_x8 (depth : Fin 10) (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth-680)) :
    (writeHash s a).getMem (BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth-8)) =
      s.getMem (BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth-8)) := by
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  fin_cases depth <;> simp [ShrincsSignSecretHelper.stack, MachineState.getMem_setMem_ne]

theorem helper_x8 (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (ShrincsSignSecretHelper.returned depth s a).getReg .x8 = s.getReg .x8 := by
  rw [ShrincsSignSecretHelper.returned, return_x8]
  have hout : ((ShrincsSignSecretHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth-680) := by fin_cases depth <;> rfl
  exact (hash_x8 depth _ a hout).trans (frame_x8 depth s)

private theorem return_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) (hr : r.val ≠ 0) :
    ((ShrincsSignSecretHelper.returnNode depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> try contradiction
  all_goals fin_cases depth <;> rfl

private theorem frame_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) (hr : r.val ≠ 0) :
    ((ShrincsSignSecretHelper.frame depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> try contradiction
  all_goals fin_cases depth <;> rfl

private theorem hash_reg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := by
  simp [writeHash, MachineState.writeWords]
  rfl

theorem helper_preserved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 8) :
    (ShrincsSignSecretHelper.returned depth s a).getReg (reg r) = s.getReg (reg r) := by
  by_cases hr : r.val = 0
  · have he : r = 0 := Fin.ext hr
    subst r
    exact helper_x8 depth s a
  · rw [ShrincsSignSecretHelper.returned, return_preserved depth _ r hr,
      ShrincsSignSecretHelper.afterHash, hash_reg, frame_preserved depth s r hr]

theorem call_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignSecretCall.callHash depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

theorem returned_preserved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 8) :
    (ShrincsSignSecretCall.returned depth s a).getReg (reg r) = s.getReg (reg r) :=
  (helper_preserved depth _ a r).trans (call_preserved depth s r)

end ShrincsGolfCandidate.ShrincsSignSecretPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignSecretPreserved.returned_preserved
