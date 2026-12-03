import ShrincsGolfCandidate.ShrincsWotsChainReturn

/-! Address construction and the call to the WOTS chain hash helper. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776288) }
shrincs_block callHash := pathRun {} ShrincsMachine.verifyImage 5268 20 4960 entry

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4960) 10 10 (callHash.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5268 s _ _ _ _ callHash
    (by simp [callHash.res, Oblig.holds])).1

theorem arguments (s : MachineState) :
    (callHash.res.toState s).pc = 5268 ∧
    (callHash.res.toState s).getReg .x1 = 5000 ∧
    (callHash.res.toState s).getReg .x2 = 16776288 ∧
    (callHash.res.toState s).getReg .x10 = 16777064 ∧
    (callHash.res.toState s).getReg .x11 = 16777096 ∧
    (callHash.res.toState s).getReg .x12 = 16 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem helper_entry (s : MachineState) :
    ShrincsWotsChainHelper.entry.toState (callHash.res.toState s) 5268 =
      callHash.res.toState s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_call (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+170) (entry.toState s 4960) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput (ShrincsWotsChainHelper.frame.res.toState (callHash.res.toState s)))
      (fun r : Execution => r.charge 469 1) <$>
        execute ShrincsMachine.verifyImage fuel
          (ShrincsWotsChainReturn.returned (callHash.res.toState s) answer)) := by
  rw [show fuel+170 = (fuel+160)+10 by omega, (call_steps s).execute]
  rw [← helper_entry s, ShrincsWotsChainReturn.execute_helper]
  simp only [map_bind, Functor.map_map, charge_charge, helper_entry]
  rfl

end ShrincsGolfCandidate.ShrincsWotsChainCall
#print axioms ShrincsGolfCandidate.ShrincsWotsChainCall.execute_call
