import ShrincsGolfCandidate.ShrincsSignForsSecretContext
/-! Tree, keypair, and counter values survive the first signing FORS hash. -/
namespace ShrincsGolfCandidate.ShrincsSignForsFirstValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack secretFrame afterFirst firstAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem hash_reg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := rfl

theorem tree (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (afterFirst hash depth s).getReg .x18 = s.getReg .x10 := by
  rw [afterFirst, hash_reg]
  fin_cases depth <;> rfl

theorem leaf (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (afterFirst hash depth s).getReg .x9 = s.getReg .x11 := by
  rw [afterFirst, hash_reg]
  fin_cases depth <;> rfl

shrincs_expr counterExpr :=
  ((readMem {} ⟨none, 16775912⟩ (secretFrame 0).st.mem).getD (.c 0, [])).1

def offset (depth : Fin 13) : Word := BitVec.ofNat 64 (stack depth)-16775920

theorem counter_read (depth : Fin 13) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-8)⟩ (secretFrame depth).st.mem =
      some (ShrincsRelocatedReads.relocate (offset depth) counterExpr.res, []) := by
  fin_cases depth <;> shrincs_kernel_rfl

theorem counter_eval (s : MachineState) : counterExpr.res.eval s = s.getReg .x13 := by rfl

theorem frame_counter (depth : Fin 13) (s : MachineState) :
    ((secretFrame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-8)) = s.getReg .x13 := by
  have h := Result.toState_getMem_of_read (secretFrame depth) s (counter_read depth) (by simp [Oblig.all])
  exact h.trans ((ShrincsRelocatedReads.relocate_eval counterExpr.res s (offset depth) (by rfl)).trans
    (counter_eval (ShrincsRelocatedReads.shifted s (offset depth))))

theorem hash_counter (depth : Fin 13) (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem (BitVec.ofNat 64 (stack depth-8)) =
      s.getMem (BitVec.ofNat 64 (stack depth-8)) := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases depth <;> simp (disch := decide) only [MachineState.getMem_setMem_ne]

theorem counter (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (afterFirst hash depth s).getMem (BitVec.ofNat 64 (stack depth-8)) = s.getReg .x13 :=
  (hash_counter depth ((secretFrame depth).toState s) (firstAnswer hash depth s)
    (by fin_cases depth <;> rfl)).trans (frame_counter depth s)

end ShrincsGolfCandidate.ShrincsSignForsFirstValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstValues.tree
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstValues.counter
