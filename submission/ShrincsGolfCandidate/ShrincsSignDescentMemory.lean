import ShrincsGolfCandidate.ShrincsSignMemoryFrames

/-! Recursive signing calls save the parent registers above their working area. -/
namespace ShrincsGolfCandidate.ShrincsSignDescentMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignXmssEpilogue (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem memory_height (depth : Fin 10) (height : Fin 9) :
    (ShrincsSignXmssDescent.left depth height).st.mem =
      (ShrincsSignXmssDescent.left depth 0).st.mem := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem saved_zero (depth : Fin 10) (s : MachineState) (i : Fin 10) :
    ((ShrincsSignXmssDescent.left depth 0).toState s).getMem
      (BitVec.ofNat 64 (stack depth+640+8*i.val)) = s.getReg (savedReg i) := by
  fin_cases depth <;> fin_cases i <;> rfl

private theorem memory_congr (r q : Result) (h : r.st.mem = q.st.mem)
    (s : MachineState) (addr : Word) :
    (r.toState s).getMem addr = (q.toState s).getMem addr := by
  rw [Result.toState_getMem, Result.toState_getMem, h]

theorem saved (depth : Fin 10) (height : Fin 9) (s : MachineState) (i : Fin 10) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getMem
      (BitVec.ofNat 64 (stack depth+640+8*i.val)) = s.getReg (savedReg i) :=
  (memory_congr (ShrincsSignXmssDescent.left depth height) (ShrincsSignXmssDescent.left depth 0)
    (memory_height depth height) s _).trans (saved_zero depth s i)

end ShrincsGolfCandidate.ShrincsSignDescentMemory
#print axioms ShrincsGolfCandidate.ShrincsSignDescentMemory.saved
