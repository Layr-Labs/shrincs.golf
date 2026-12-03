import ShrincsGolfCandidate.ShrincsSignForsLeaf
/-! The FORS leaf's public-hash caller after its secret PRF returns. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeafCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack secondEntry)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block firstCall0 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 0)
shrincs_block firstCall1 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 1)
shrincs_block firstCall2 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 2)
shrincs_block firstCall3 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 3)
shrincs_block firstCall4 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 4)
shrincs_block firstCall5 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 5)
shrincs_block firstCall6 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 6)
shrincs_block firstCall7 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 7)
shrincs_block firstCall8 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 8)
shrincs_block firstCall9 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 9)
shrincs_block firstCall10 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 10)
shrincs_block firstCall11 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 11)
shrincs_block firstCall12 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 12)
shrincs_block firstCall13 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 13)
shrincs_block firstCall14 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 14)
shrincs_block firstCall15 := pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry 15)
def callHash (depth : Fin 16) : Result :=
  match depth.val with
  | 0 => firstCall0.res
  | 1 => firstCall1.res
  | 2 => firstCall2.res
  | 3 => firstCall3.res
  | 4 => firstCall4.res
  | 5 => firstCall5.res
  | 6 => firstCall6.res
  | 7 => firstCall7.res
  | 8 => firstCall8.res
  | 9 => firstCall9.res
  | 10 => firstCall10.res
  | 11 => firstCall11.res
  | 12 => firstCall12.res
  | 13 => firstCall13.res
  | 14 => firstCall14.res
  | _ => firstCall15.res

theorem computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 6180 300 6456 (secondEntry depth) = some (callHash depth) := by
  fin_cases depth
  · exact firstCall0
  · exact firstCall1
  · exact firstCall2
  · exact firstCall3
  · exact firstCall4
  · exact firstCall5
  · exact firstCall6
  · exact firstCall7
  · exact firstCall8
  · exact firstCall9
  · exact firstCall10
  · exact firstCall11
  · exact firstCall12
  · exact firstCall13
  · exact firstCall14
  · exact firstCall15

theorem helper_arguments (s : MachineState) (depth : Fin 16) :
    ((callHash depth).toState s).pc = 6180 ∧
    ((callHash depth).toState s).getReg .x2 = BitVec.ofNat 64 (stack depth) ∧
    ((callHash depth).toState s).getReg .x1 = 6136 ∧
    ((callHash depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth+8) ∧
    ((callHash depth).toState s).getReg .x11 = BitVec.ofNat 64 (stack depth+104) ∧
    ((callHash depth).toState s).getReg .x12 = 16 ∧
    ((callHash depth).toState s).getReg .x13 = 0 := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignForsLeafCall
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeafCall.helper_arguments
