import ShrincsGolfCandidate.ShrincsSignForsLeaf
/-! The FORS leaf caller's address and secret payload before the common hash helper. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSecretCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack entry)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block firstCall := pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry 0)
-- Each case of `callHash` is executed once; `callHash` only looks the results up.
shrincs_block callHash_run_0 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨0, by decide⟩)
shrincs_block callHash_run_1 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨1, by decide⟩)
shrincs_block callHash_run_2 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨2, by decide⟩)
shrincs_block callHash_run_3 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨3, by decide⟩)
shrincs_block callHash_run_4 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨4, by decide⟩)
shrincs_block callHash_run_5 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨5, by decide⟩)
shrincs_block callHash_run_6 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨6, by decide⟩)
shrincs_block callHash_run_7 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨7, by decide⟩)
shrincs_block callHash_run_8 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨8, by decide⟩)
shrincs_block callHash_run_9 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨9, by decide⟩)
shrincs_block callHash_run_10 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨10, by decide⟩)
shrincs_block callHash_run_11 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨11, by decide⟩)
shrincs_block callHash_run_12 :=
  pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry ⟨12, by decide⟩)

def callHash_results : List Result := [
  callHash_run_0.res,
  callHash_run_1.res,
  callHash_run_2.res,
  callHash_run_3.res,
  callHash_run_4.res,
  callHash_run_5.res,
  callHash_run_6.res,
  callHash_run_7.res,
  callHash_run_8.res,
  callHash_run_9.res,
  callHash_run_10.res,
  callHash_run_11.res,
  callHash_run_12.res]

def callHash (depth : Fin 13) : Result :=
  callHash_results.getD (depth.val) firstCall.res

theorem computed (depth : Fin 13) :
    pathRun {} ShrincsMachine.signImage 7832 40 7268 (entry depth) = some (callHash depth) := by
  fin_cases depth
  · exact callHash_run_0
  · exact callHash_run_1
  · exact callHash_run_2
  · exact callHash_run_3
  · exact callHash_run_4
  · exact callHash_run_5
  · exact callHash_run_6
  · exact callHash_run_7
  · exact callHash_run_8
  · exact callHash_run_9
  · exact callHash_run_10
  · exact callHash_run_11
  · exact callHash_run_12

theorem helper_arguments (s : MachineState) (depth : Fin 13) :
    ((callHash depth).toState s).pc = 7832 ∧
    ((callHash depth).toState s).getReg .x2 = BitVec.ofNat 64 (stack depth) ∧
    ((callHash depth).toState s).getReg .x1 = 7728 ∧
    ((callHash depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth+40) ∧
    ((callHash depth).toState s).getReg .x11 = 128 ∧
    ((callHash depth).toState s).getReg .x12 = 16 ∧
    ((callHash depth).toState s).getReg .x13 = 1 := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.ShrincsSignForsSecretCall
#print axioms ShrincsGolfCandidate.ShrincsSignForsSecretCall.helper_arguments
