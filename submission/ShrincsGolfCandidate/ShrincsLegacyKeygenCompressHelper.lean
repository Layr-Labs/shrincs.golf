import ShrincsGolfCandidate.ShrincsKeygenOuterLoop
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage
import ShrincsGolfCandidate.ShrincsKeygenCompressHelper


/-! Compression of all 35 key-generation WOTS endpoints. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenCompressHelper
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def helperEntry : SymState :=
  { SymState.init with regs := (((((RegFile.init.set .x2 (.c 16770000)).set .x1 (.c 4992)).set
    .x10 (.c 16770616)).set .x11 (.c 16770040)).set .x12 (.c 560)).set .x13 (.c 0) }
shrincs_block frame := pathRun {} ShrincsLegacyKeygenImage.image 0 9000 5036 helperEntry

theorem frame_steps (s : MachineState) :
    Steps ShrincsLegacyKeygenImage.image (helperEntry.toState s 5036)
      7748 7748 (frame.res.toState s) :=
  (pathRun_sound {} ShrincsLegacyKeygenImage.image 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).1

theorem execute_frame_hash (s : MachineState) (fuel : Nat) :
    execute ShrincsLegacyKeygenImage.image (fuel+7749) (helperEntry.toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 10748 10) <$>
        execute ShrincsLegacyKeygenImage.image fuel (writeHash (frame.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsLegacyKeygenImage.image 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).2.2 rfl
  have h0 : (frame.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (frame.res.toState s) = true := by
    have h10 : (frame.res.toState s).getReg .x10 = 16769352#64 := rfl
    have h11 : (frame.res.toState s).getReg .x11 = 640#64 := rfl
    have h12 : (frame.res.toState s).getReg .x12 = 16769320#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  have hb : (hashInput (frame.res.toState s)).blocks = 10 := by
    have h11 : (frame.res.toState s).getReg .x11 = 640#64 := rfl
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+7749 = (fuel+1)+7748 by omega, (frame_steps s).execute,
    execute_hash _ hf h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def returnEntry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16768688)).set .x1 (.c 4992) }
shrincs_block returnNode := pathRun {} ShrincsLegacyKeygenImage.image 4992 300 5496 returnEntry

def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (frame.res.toState s) a

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  returnNode.res.toState (afterHash s a)

theorem after_entry (s : MachineState) (a : BitVec 256) :
    returnEntry.toState (afterHash s a) 5496 = afterHash s a := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_return (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsLegacyKeygenImage.image (fuel+210) (afterHash s a) =
      (fun r : Execution => r.charge 210 0) <$>
        execute ShrincsLegacyKeygenImage.image fuel (returned s a) := by
  have h : Steps ShrincsLegacyKeygenImage.image (returnEntry.toState (afterHash s a) 5496)
      210 210 (returned s a) :=
    (pathRun_sound {} ShrincsLegacyKeygenImage.image 4992 (afterHash s a) _ _ _ _ returnNode
      (by simp [returnNode.res, Oblig.holds])).1
  rw [after_entry] at h
  exact h.execute fuel

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsLegacyKeygenImage.image (fuel+7959) (helperEntry.toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 10958 10) <$>
        execute ShrincsLegacyKeygenImage.image fuel (returned s answer)) := by
  rw [show fuel+7959 = (fuel+210)+7749 by omega, execute_frame_hash]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
    (fun r : Execution => r.charge 10748 10) <$>
      execute ShrincsLegacyKeygenImage.image (fuel+210) (afterHash s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

theorem returned_stack (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x2 = 16770000 := rfl

theorem returned_counter (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x23 = s.getReg .x23 := rfl

theorem returned_limit (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x20 = s.getReg .x20 := rfl

end ShrincsGolfCandidate.ShrincsLegacyKeygenCompressHelper
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenCompressHelper.execute_helper
