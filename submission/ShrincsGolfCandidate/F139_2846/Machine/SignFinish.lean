import ShrincsGolfCandidate.F139_2846.Machine.SignStart

namespace ShrincsGolfCandidate.F139_2846.Machine.SignFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignStart (stack)

set_option maxRecDepth 8000

shrincs_block epilogue := pathRun {} signImage 0x15a4#64 16 0x1568#64 SymState.init
shrincs_block rejectBlock := symRun {} sign_block_1564 0x1564#64 2

/-- Restore the caller's frame and carry the selected return code to the HALT wrapper. -/
theorem finish (s : MachineState) (code : Word) (hp : s.pc = 0x1568#64)
    (hsp : s.getReg .x2 = stack) (hra : s.getMem 0xfff718#64 = 0x1008#64)
    (hc : s.getReg .x9 = code) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = 0x1008#64 ∧ t.getReg .x10 = code ∧
      t.mem = s.mem := by
  have ho : ∀ o ∈ epilogue.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [epilogue.res, Oblig.holds, E.eval, Addr.eval, hsp, stack]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} signImage 0x15a4#64 s 16 0x1568#64 SymState.init epilogue.res epilogue ho
  rw [← hp, SymState.init_toState] at hs
  let u := epilogue.res.toState s
  have hur : u.getReg .x1 = 0x1008#64 := by
    change s.getMem (s.getReg .x2 + 312#64) = _
    rw [hsp]; exact hra
  have ht := Steps.of_ret codeAt_sign_block_1568 15 rfl u rfl
  refine ⟨_, hs.trans ht, ?_, hc, rfl⟩
  change u.getReg .x1 &&& ~~~1#64 = _
  rw [hur]
  rfl

/-- An exhausted search enters the common rejection exit. -/
theorem reject (s : MachineState) (hp : s.pc = 0x1564#64) (hsp : s.getReg .x2 = stack)
    (hra : s.getMem 0xfff718#64 = 0x1008#64) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = 0x1008#64 ∧ t.getReg .x10 = 1#64 ∧
      t.mem = s.mem := by
  have ho : rejectBlock.res.obligs s := by simp [Result.obligs, rejectBlock.res, Oblig.all]
  have hs := symRun_sound rejectBlock codeAt_sign_block_1564 s hp ho
  obtain ⟨t, ht, hpc, ha, hm⟩ :=
    finish (rejectBlock.res.toState s) 1#64 rfl hsp hra rfl
  exact ⟨t, hs.trans ht, hpc, ha, hm⟩

shrincs_block haltBlock := symRun {} sign_block_1008 0x1008#64 3

/-- The wrapper selects HALT after the C entry point returns its status. -/
theorem enter_halt (s : MachineState) (hp : s.pc = 0x1008#64) :
    ∃ t, Steps signImage s 1 1 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ t.mem = s.mem := by
  have ho : haltBlock.res.obligs s := by simp [Result.obligs, haltBlock.res, Oblig.all]
  exact ⟨_, symRun_sound haltBlock codeAt_sign_block_1008 s hp ho,
    symRun_ecall haltBlock codeAt_sign_block_1008 s ho rfl, rfl, rfl, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignFinish
