import ShrincsGolfCandidate.ShrincsForsRootsCall
import ShrincsGolfCandidate.ShrincsSignCompressHelper

/-! The compiled helper prepares the 160-byte FORS roots hash. -/
namespace ShrincsGolfCandidate.ShrincsForsRootsHelper
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776288)
  let regs := regs.set .x1 (.c 4784)
  let regs := regs.set .x10 (.c 16777064)
  let regs := regs.set .x11 (.c 16776424)
  let regs := regs.set .x12 (.c 128)
  { SymState.init with regs := regs }

shrincs_block frame := pathRun {} ShrincsMachine.verifyImage 0 5000 6156 entry
theorem obligations (s : MachineState) : frame.res.obligs s := by
  exact True.intro

theorem frame_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 6156) 764 764 (frame.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _ frame
    ((Oblig.all_iff s _).mp (obligations s))).1

theorem execute_frame_hash (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+765) (entry.toState s 6156) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 1664 3) <$>
        execute ShrincsMachine.verifyImage fuel (writeHash (frame.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _ frame
    ((Oblig.all_iff s _).mp (obligations s))).2.2 rfl
  have h0 : (frame.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (frame.res.toState s) = true := by
    have h10 : (frame.res.toState s).getReg .x10 = 16775640#64 := rfl
    have h11 : (frame.res.toState s).getReg .x11 = 192#64 := rfl
    have h12 : (frame.res.toState s).getReg .x12 = 16775608#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  have hb : (hashInput (frame.res.toState s)).blocks = 3 := by
    have h11 : (frame.res.toState s).getReg .x11 = 192#64 := rfl
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+765 = (fuel+1)+764 by omega, (frame_steps s).execute,
    execute_hash _ hf h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

end ShrincsGolfCandidate.ShrincsForsRootsHelper

#print axioms ShrincsGolfCandidate.ShrincsForsRootsHelper.execute_frame_hash
