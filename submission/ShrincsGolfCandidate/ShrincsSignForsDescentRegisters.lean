import ShrincsGolfCandidate.ShrincsSignForsDescent
import ShrincsGolfCandidate.ShrincsSignForsPairCaller

/-! Recursive FORS dispatch preserves the outer signing loop registers. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDescentRegisters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsPairCaller (passthroughReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem left_x24 (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x24 = s.getReg .x24 := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem left_x25 (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x25 = s.getReg .x25 := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem left_x26 (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x26 = s.getReg .x26 := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem left_x27 (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem preserved (depth : Fin 13) (height : Fin 12) (s : MachineState) (i : Fin 4) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg (passthroughReg i) =
      s.getReg (passthroughReg i) := by
  fin_cases i
  · exact left_x24 depth height s
  · exact left_x25 depth height s
  · exact left_x26 depth height s
  · exact left_x27 depth height s

end ShrincsGolfCandidate.ShrincsSignForsDescentRegisters
#print axioms ShrincsGolfCandidate.ShrincsSignForsDescentRegisters.preserved
