import ShrincsGolfCandidate.ShrincsSignForsDescent
import ShrincsGolfCandidate.ShrincsSignForsMemory

/-! Recursive FORS calls save the parent registers above their working area. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDescentMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack savedReg)
open ShrincsSignForsDescent (left)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem memory_height (depth : Fin 13) (height : Fin 12) :
    (left depth height).st.mem = (left depth 0).st.mem := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem saved_zero (depth : Fin 13) (s : MachineState) (i : Fin 9) :
    ((left depth 0).toState s).getMem
      (BitVec.ofNat 64 (stack depth+136+8*i.val)) = s.getReg (savedReg i) := by
  fin_cases depth <;> fin_cases i <;> rfl

private theorem memory_congr (r q : Result) (h : r.st.mem = q.st.mem)
    (s : MachineState) (addr : Word) :
    (r.toState s).getMem addr = (q.toState s).getMem addr := by
  rw [Result.toState_getMem, Result.toState_getMem, h]

theorem saved (depth : Fin 13) (height : Fin 12) (s : MachineState) (i : Fin 9) :
    ((left depth height).toState s).getMem
      (BitVec.ofNat 64 (stack depth+136+8*i.val)) = s.getReg (savedReg i) :=
  (memory_congr (left depth height) (left depth 0) (memory_height depth height) s _).trans
    (saved_zero depth s i)

theorem ancestor (depth : Fin 13) (height : Fin 12) (s : MachineState) (addr : Word)
    (ha : stack depth+208 ≤ addr.toNat) :
    ((left depth height).toState s).getMem addr = s.getMem addr := by
  have hz : ((left depth 0).toState s).getMem addr = s.getMem addr := by
    apply ShrincsKeygenMemoryFrames.preserves (stack depth+208) _ _ s addr ha
    fin_cases depth <;> shrincs_eval
  exact (memory_congr (left depth height) (left depth 0) (memory_height depth height) s addr).trans hz

end ShrincsGolfCandidate.ShrincsSignForsDescentMemory
#print axioms ShrincsGolfCandidate.ShrincsSignForsDescentMemory.ancestor
