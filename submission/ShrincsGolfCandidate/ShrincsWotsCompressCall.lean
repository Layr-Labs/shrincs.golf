import ShrincsGolfCandidate.ShrincsWotsFirstLayerChains

/-! Call to compress the 35 recovered WOTS endpoints. -/
namespace ShrincsGolfCandidate.ShrincsWotsCompressCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776288)).set .x25 (.c 16776424) }
shrincs_block callHash := pathRun {} ShrincsMachine.verifyImage 5304 30 4700 entry
theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4700) 11 11 (callHash.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5304 s _ _ _ _ callHash
    (by simp [callHash.res, Oblig.holds])).1

theorem arguments (s : MachineState) :
    (callHash.res.toState s).pc = 5304 ∧
    (callHash.res.toState s).getReg .x1 = 4744 ∧
    (callHash.res.toState s).getReg .x2 = 16776288 ∧
    (callHash.res.toState s).getReg .x10 = 16777064 ∧
    (callHash.res.toState s).getReg .x11 = 16776424 ∧
    (callHash.res.toState s).getReg .x12 = 560 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end ShrincsGolfCandidate.ShrincsWotsCompressCall
#print axioms ShrincsGolfCandidate.ShrincsWotsCompressCall.call_steps
