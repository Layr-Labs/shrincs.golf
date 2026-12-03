import ShrincsGolfCandidate.ShrincsFirstXmssLayer
import ShrincsGolfCandidate.ShrincsLayerAdvance

/-! WOTS digit preparation at any of the five hypertree layers. -/
namespace ShrincsGolfCandidate.ShrincsLayerPrepare
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 5) : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776288)
  let regs := regs.set .x15 (.c 16776377)
  let regs := regs.set .x16 (.c (BitVec.ofNat 64 (2256+704*i.val)))
  let regs := regs.set .x18 (.c (BitVec.ofNat 64 i.val))
  let regs := regs.set .x22 (.c 16776344)
  let regs := regs.set .x23 (.c 14)
  let regs := regs.set .x24 (.c 15)
  let regs := regs.set .x25 (.c 16776424)
  let regs := regs.set .x26 (.c 35)
  { SymState.init with regs := regs }
shrincs_block firstPrepare := pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry ⟨4, by decide⟩)

def result_results : List Result := [
  result_run_0.res,
  result_run_1.res,
  result_run_2.res,
  result_run_3.res,
  result_run_4.res]

def result (i : Fin 5) : Result :=
  result_results.getD (i.val) firstPrepare.res

theorem computed (i : Fin 5) :
    pathRun {} ShrincsMachine.verifyImage 5588 1000 5348 (entry i) = some (result i) := by
  fin_cases i
  · exact result_run_0
  · exact result_run_1
  · exact result_run_2
  · exact result_run_3
  · exact result_run_4

theorem prepare_steps (s : MachineState) (i : Fin 5) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5348) 192 192 ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage 5588 s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = 192 ∧ (result i).cycles = 192 := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

def digitWord (j : Fin 5) : E :=
  ((readMem {} ⟨none, ShrincsWotsDigitMemory.addr j⟩ ShrincsWotsDecode.prepare.res.st.mem).getD (.c 0, [])).1

private theorem old_read (j : Fin 5) :
    readMem {} ⟨none, ShrincsWotsDigitMemory.addr j⟩ ShrincsWotsDecode.prepare.res.st.mem =
      some (digitWord j, []) := by fin_cases j <;> rfl

private theorem new_read (i j : Fin 5) :
    readMem {} ⟨none, ShrincsWotsDigitMemory.addr j⟩ (result i).st.mem =
      some (digitWord j, []) := by fin_cases i <;> fin_cases j <;> rfl

theorem same_digits (s : MachineState) (i : Fin 5) :
    ShrincsWotsDigitMemory.Preserved (ShrincsWotsDecode.prepare.res.toState s) ((result i).toState s) := by
  intro j
  have ho := Result.toState_getMem_of_read ShrincsWotsDecode.prepare.res s (old_read j) (by simp [Oblig.all])
  have hn := Result.toState_getMem_of_read (result i) s (new_read i j) (by simp [Oblig.all])
  exact hn.trans ho.symm

theorem digits_bound (s : MachineState) (i : Fin 5) (j : Fin 35) :
    (((result i).toState s).getByte (BitVec.ofNat 64 (16776344+j.val))).toNat ≤ 15 := by
  rw [ShrincsWotsDigitMemory.bytes_preserved _ _ (same_digits s i) j]
  exact ShrincsWotsChecksumDigits.all_digits_bound s j

theorem parameters (s : MachineState) (i : Fin 5) :
    ((result i).toState s).pc = 5588 ∧
    ((result i).toState s).getReg .x18 = BitVec.ofNat 64 i.val ∧
    ((result i).toState s).getReg .x27 = BitVec.ofNat 64 (2480+704*i.val) ∧
    ((result i).toState s).getMem 16776296#64 = BitVec.ofNat 64 (2256+704*i.val) := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem outer_invariant (s : MachineState) (i : Fin 5) :
    ShrincsWotsOuterInvariant.Invariant 0 ((result i).toState s) := by
  constructor
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rw [(parameters s i).2.2.1]
    fin_cases i <;> decide
  · rw [(parameters s i).2.2.1]
    fin_cases i <;> decide
  · exact digits_bound s i

end ShrincsGolfCandidate.ShrincsLayerPrepare
#print axioms ShrincsGolfCandidate.ShrincsLayerPrepare.prepare_steps
#print axioms ShrincsGolfCandidate.ShrincsLayerPrepare.outer_invariant
