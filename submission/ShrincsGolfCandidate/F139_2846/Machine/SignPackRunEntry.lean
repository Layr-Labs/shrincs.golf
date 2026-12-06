import ShrincsGolfCandidate.F139_2846.Machine.SignStart
import ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

abbrev limbsBase : Word := 0xfff4d0#64
abbrev stackRange : List (Nat × Nat) := [(0xfff4d0, 0xfff5e0)]

private def entryState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c SignStart.stack) }

-- The image calls its own memset to clear limbs 1 through 43.
shrincs_block initBlock := pathRun {} signImage 0x2620#64 800 sign_pc_pack_signature entryState
shrincs_block restoreBlock := symRun {} sign_block_2a50 0x2a50#64 15

private theorem init_frame (s : MachineState) :
    MemEqOutside stackRange s (initBlock.res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hkv a ha he
  have hc : initBlock.res.st.mem.all (fun kv =>
      kv.1.base.isNone &&
        decide (0xfff4d0 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0xfff5e0)) = true := rfl
  have ht := List.all_eq_true.mp hc kv hkv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have hnil := Option.isNone_iff_eq_none.mp ht.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hnil] using he
  rw [he'] at ha
  have ho := ha (0xfff4d0, 0xfff5e0) (by simp [stackRange])
  omega

theorem enter (s : MachineState) (hp : s.pc = sign_pc_pack_signature)
    (hsp : s.getReg .x2 = SignStart.stack) :
    let t := initBlock.res.toState s
    Steps signImage s initBlock.res.steps initBlock.res.cycles t ∧
      t.pc = 0x2620#64 ∧ t.getReg .x2 = limbsBase ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x16 = 0#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x11 = 4#64 ∧ t.getReg .x12 = 0x3000#64 ∧
      t.getReg .x8 = 0xffffffff#64 ∧ t.getReg .x9 = 0xfff7c8#64 ∧
      t.getMem 0xfff5d8#64 = s.getReg .x1 ∧ MemEqOutside stackRange s t := by
  have hInit : entryState.toState s sign_pc_pack_signature = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hs := (pathRun_sound {} signImage 0x2620#64 s 800 sign_pc_pack_signature
    entryState initBlock.res initBlock (by simp [initBlock.res])).1
  rw [hInit] at hs
  exact ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, init_frame s⟩

theorem init_cost : initBlock.res.steps = 722 ∧ initBlock.res.cycles = 722 := by decide

theorem restore (s : MachineState) (ra : Word)
    (hp : s.pc = 0x2a50#64) (hsp : s.getReg .x2 = limbsBase)
    (hra : s.getMem 0xfff5d8#64 = ra) (hal : ra &&& (~~~1#64) = ra) :
    let t := restoreBlock.res.toState s
    Steps signImage s 14 14 t ∧ t.pc = ra ∧ t.getReg .x1 = ra ∧
      t.getReg .x2 = SignStart.stack ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : restoreBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, restoreBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hsp]
  refine ⟨symRun_sound restoreBlock codeAt_sign_block_2a50 s hp ho, ?_, ?_, ?_, fun _ => rfl⟩
  · change s.getMem (s.getReg .x2 + 264#64) &&& (~~~1#64) = ra
    rw [hsp, show limbsBase + 264#64 = 0xfff5d8#64 by rfl, hra]
    exact hal
  · change s.getMem (s.getReg .x2 + 264#64) = ra
    rwa [hsp]
  · change s.getReg .x2 + 272#64 = SignStart.stack
    rw [hsp]; rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry
