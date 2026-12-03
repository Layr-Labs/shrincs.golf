import ShrincsGolfCandidate.ShrincsKeygenDescent

/-! The key generator's first leaf secret hash, with arbitrary secret-key bytes. -/
namespace ShrincsGolfCandidate.ShrincsKeygenLeafHash
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

shrincs_block callSecret := pathRun {} ShrincsMachine.keygenImage 4560 30 4292
  ShrincsKeygenDescent.leaf.res.st

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (ShrincsKeygenDescent.leaf.res.toState s) 18 18
      (callSecret.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 4560 s _ _ _ _ callSecret
    (by simp [callSecret.res, Oblig.holds])).1

def helperEntry : SymState :=
  { SymState.init with regs := (((((RegFile.init.set .x2 (.c 16770000)).set .x1 (.c 4364)).set
    .x10 (.c 16770008)).set .x11 (.c 128)).set .x12 (.c 16)).set .x13 (.c 1) }
shrincs_block frame := pathRun {} ShrincsMachine.keygenImage 0 2000 4560 helperEntry

theorem frame_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (helperEntry.toState s 4560)
      157 157 (frame.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).1

theorem helper_entry (s : MachineState) :
    helperEntry.toState (callSecret.res.toState s) 4560 = callSecret.res.toState s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_frame_hash (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+158) (helperEntry.toState s 4560) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 457 1) <$>
        execute ShrincsMachine.keygenImage fuel (writeHash (frame.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame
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
  rw [show fuel+158 = (fuel+1)+157 by omega, (frame_steps s).execute,
    execute_hash _ hf h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def returnEntry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16770000)).set .x1 (.c 4364) }
shrincs_block returnNode := pathRun {} ShrincsMachine.keygenImage 4364 300 4808 returnEntry

def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (frame.res.toState s) a

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  returnNode.res.toState (afterHash s a)

theorem after_entry (s : MachineState) (a : BitVec 256) :
    returnEntry.toState (afterHash s a) 4808 = afterHash s a := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_return (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+3) (afterHash s a) =
      (fun r : Execution => r.charge 3 0) <$>
        execute ShrincsMachine.keygenImage fuel (returned s a) := by
  have h : Steps ShrincsMachine.keygenImage (returnEntry.toState (afterHash s a) 4808)
      3 3 (returned s a) :=
    (pathRun_sound {} ShrincsMachine.keygenImage 4364 (afterHash s a) _ _ _ _ returnNode
      (by simp [returnNode.res, Oblig.holds])).1
  rw [after_entry] at h
  exact h.execute fuel

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+161) (helperEntry.toState s 4560) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 460 1) <$>
        execute ShrincsMachine.keygenImage fuel (returned s answer)) := by
  rw [show fuel+161 = (fuel+3)+158 by omega, execute_frame_hash]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
    (fun r : Execution => r.charge 457 1) <$>
      execute ShrincsMachine.keygenImage (fuel+3) (afterHash s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

theorem execute_first_secret (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+191)
      ((ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩).toState s 4132) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput (frame.res.toState (callSecret.res.toState s)))
      (fun r : Execution => r.charge 490 1) <$>
        execute ShrincsMachine.keygenImage fuel (returned (callSecret.res.toState s) answer)) := by
  have hp : Steps ShrincsMachine.keygenImage
      ((ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩).toState s 4132) 30 30
      (callSecret.res.toState s) := (ShrincsKeygenDescent.leaf_steps s).trans (call_steps s)
  have he := execute_helper (callSecret.res.toState s) fuel
  rw [helper_entry] at he
  rw [show fuel+191 = (fuel+161)+30 by omega, hp.execute, he]
  simp only [map_bind, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsKeygenLeafHash
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafHash.execute_helper

#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafHash.execute_first_secret
