import ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
import ShrincsGolfCandidate.F139_2846.Machine.RvTactic

namespace ShrincsGolfCandidate.F139_2846.Machine.EntryProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout

private def callCode : List (BitVec 32) := [0x00000013#32, 0x00c000ef#32]
private def haltCode : List (BitVec 32) := [0x00100293#32, 0x00000073#32]

private theorem callCodeAt (p : Program) : CodeAt (submission.image p) 0x1000#64 callCode := by
  cases p
  · exact codeAt_keygen_block_1000
  · exact codeAt_sign_block_1000
  · exact codeAt_verify_block_1000

private theorem haltCodeAt (p : Program) : CodeAt (submission.image p) 0x1008#64 haltCode := by
  cases p
  · exact codeAt_keygen_block_1008
  · exact codeAt_sign_block_1008
  · exact codeAt_verify_block_1008

shrincs_block callBlock := symRun {} callCode 0x1000#64 3
shrincs_block haltBlock := symRun {} haltCode 0x1008#64 3

/-- The wrapper enters the implementation with the contest stack pointer
    and memory intact, and puts the HALT wrapper in the return register. -/
theorem enter (p : Program) (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ t, Steps (submission.image p) s 2 2 t ∧
      t.pc = 0x1010#64 ∧ t.getReg .x1 = 0x1008#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  have hobl : callBlock.res.obligs s := by simp [Result.obligs, callBlock.res, Oblig.all]
  refine ⟨callBlock.res.toState s, symRun_sound callBlock (callCodeAt p) s hpc hobl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- At the shared return address, the wrapper maps the implementation's a0
    return code to the machine's success or failure result in two cycles. -/
theorem halt (p : Program) (s : MachineState) (hpc : s.pc = 0x1008#64) (fuel : Nat) :
    Riscv.execute (submission.image p) (fuel + 2) s =
      pure ⟨if s.getReg .x10 = 0 then .success else .failure, haltBlock.res.toState s, 2, 0⟩ := by
  have hobl : haltBlock.res.obligs s := by simp [Result.obligs, haltBlock.res, Oblig.all]
  have hstep := symRun_sound haltBlock (haltCodeAt p) s hpc hobl
  have hf := symRun_ecall haltBlock (haltCodeAt p) s hobl rfl
  change Steps (submission.image p) s 1 1 (haltBlock.res.toState s) at hstep
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, hstep.execute]
  have hr : (haltBlock.res.toState s).getReg .x5 = 1 := rfl
  have ha : (haltBlock.res.toState s).getReg .x10 = s.getReg .x10 := rfl
  simp [Riscv.execute, hf, hr, ha, Execution.charge]

end ShrincsGolfCandidate.F139_2846.Machine.EntryProof
