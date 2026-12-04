import ShrincsGolfCandidate.ShrincsSignForsPair
/-! The FORS parent caller before the common two-node hash helper. -/
namespace ShrincsGolfCandidate.ShrincsSignForsPairCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsPair (entry)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block call0 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 0)
shrincs_block call1 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 1)
shrincs_block call2 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 2)
shrincs_block call3 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 3)
shrincs_block call4 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 4)
shrincs_block call5 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 5)
shrincs_block call6 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 6)
shrincs_block call7 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 7)
shrincs_block call8 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 8)
shrincs_block call9 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 9)
shrincs_block call10 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 10)
shrincs_block call11 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 11)
shrincs_block call12 := pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry 12)
shrincs_block call13 := pathRun {} ShrincsMachine.signImage 6340 120 6124 (entry 13)
shrincs_block call14 := pathRun {} ShrincsMachine.signImage 6340 120 6124 (entry 14)
shrincs_block call15 := pathRun {} ShrincsMachine.signImage 6340 120 6124 (entry 15)
def callHash (depth : Fin 16) : Result :=
  match depth.val with
  | 0 => call0.res
  | 1 => call1.res
  | 2 => call2.res
  | 3 => call3.res
  | 4 => call4.res
  | 5 => call5.res
  | 6 => call6.res
  | 7 => call7.res
  | 8 => call8.res
  | 9 => call9.res
  | 10 => call10.res
  | 11 => call11.res
  | 12 => call12.res
  | 13 => call13.res
  | 14 => call14.res
  | _ => call15.res

theorem computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 6180 120 5964 (entry depth) = some (callHash depth) := by
  fin_cases depth
  · exact call0
  · exact call1
  · exact call2
  · exact call3
  · exact call4
  · exact call5
  · exact call6
  · exact call7
  · exact call8
  · exact call9
  · exact call10
  · exact call11
  · exact call12
  · exact call13
  · exact call14
  · exact call15

theorem helper_arguments (s : MachineState) (depth : Fin 16) :
    ((callHash depth).toState s).pc = 6180 ∧
    ((callHash depth).toState s).getReg .x2 = BitVec.ofNat 64 (stack depth) ∧
    ((callHash depth).toState s).getReg .x1 = 6136 ∧
    ((callHash depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth+72) ∧
    ((callHash depth).toState s).getReg .x11 = BitVec.ofNat 64 (stack depth+104) ∧
    ((callHash depth).toState s).getReg .x12 = 32 ∧
    ((callHash depth).toState s).getReg .x13 = 0 := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignForsPairCall
#print axioms ShrincsGolfCandidate.ShrincsSignForsPairCall.helper_arguments
