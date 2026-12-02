import ShrincsGolfCandidate.ShrincsKeygenDescent
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage


/-! The key generator's first leaf secret hash, with arbitrary secret-key bytes. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenLeafHash
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

shrincs_block callSecret := pathRun {} ShrincsLegacyKeygenImage.image 5036 30 4656
  ShrincsKeygenDescent.leaf.res.st

theorem call_steps (s : MachineState) :
    Steps ShrincsLegacyKeygenImage.image (ShrincsKeygenDescent.leaf.res.toState s) 18 18
      (callSecret.res.toState s) :=
  (pathRun_sound {} ShrincsLegacyKeygenImage.image 5036 s _ _ _ _ callSecret
    (by simp [callSecret.res, Oblig.holds])).1

def helperEntry : SymState :=
  { SymState.init with regs := (((((RegFile.init.set .x2 (.c 16770000)).set .x1 (.c 4728)).set
    .x10 (.c 16770008)).set .x11 (.c 128)).set .x12 (.c 16)).set .x13 (.c 1) }
shrincs_block frame := pathRun {} ShrincsLegacyKeygenImage.image 0 2000 5036 helperEntry

theorem frame_steps (s : MachineState) :
    Steps ShrincsLegacyKeygenImage.image (helperEntry.toState s 5036)
      580 580 (frame.res.toState s) :=
  (pathRun_sound {} ShrincsLegacyKeygenImage.image 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).1

theorem helper_entry (s : MachineState) :
    helperEntry.toState (callSecret.res.toState s) 5036 = callSecret.res.toState s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_frame_hash (s : MachineState) (fuel : Nat) :
    execute ShrincsLegacyKeygenImage.image (fuel+581) (helperEntry.toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 880 1) <$>
        execute ShrincsLegacyKeygenImage.image fuel (writeHash (frame.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsLegacyKeygenImage.image 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).2.2 rfl
  have h0 : (frame.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (frame.res.toState s) = true := by
    have h10 : (frame.res.toState s).getReg .x10 = 16769352#64 := rfl
    have h11 : (frame.res.toState s).getReg .x11 = 64#64 := rfl
    have h12 : (frame.res.toState s).getReg .x12 = 16769320#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  have hb : (hashInput (frame.res.toState s)).blocks = 1 := by
    have h11 : (frame.res.toState s).getReg .x11 = 64#64 := rfl
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+581 = (fuel+1)+580 by omega, (frame_steps s).execute,
    execute_hash _ hf h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def returnEntry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16768688)).set .x1 (.c 4728) }
shrincs_block returnNode := pathRun {} ShrincsLegacyKeygenImage.image 4728 300 5496 returnEntry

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
    (pathRun_sound {} ShrincsLegacyKeygenImage.image 4728 (afterHash s a) _ _ _ _ returnNode
      (by simp [returnNode.res, Oblig.holds])).1
  rw [after_entry] at h
  exact h.execute fuel

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsLegacyKeygenImage.image (fuel+791) (helperEntry.toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 1090 1) <$>
        execute ShrincsLegacyKeygenImage.image fuel (returned s answer)) := by
  rw [show fuel+791 = (fuel+210)+581 by omega, execute_frame_hash]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
    (fun r : Execution => r.charge 880 1) <$>
      execute ShrincsLegacyKeygenImage.image (fuel+210) (afterHash s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]



end ShrincsGolfCandidate.ShrincsLegacyKeygenLeafHash
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenLeafHash.execute_helper

