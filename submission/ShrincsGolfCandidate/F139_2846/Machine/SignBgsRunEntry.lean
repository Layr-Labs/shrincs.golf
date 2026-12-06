import ShrincsGolfCandidate.F139_2846.Machine.SignStart
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev digest : Word := 0xfff650#64
abbrev signStack : Word := 0xfff440#64
abbrev treeStack : Word := 0xfff170#64
abbrev rootBuffer : Word := 0xfff478#64

private def signInit : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c SignStart.stack)).set .x10 (.c digest) }

private def treeInit : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c signStack) }

shrincs_block signEntry := pathRun {} signImage 0x1ae4#64 40 sign_pc_bgs_sign signInit
shrincs_block treeEntry := symRunAux {} (sign_block_2b04.take 26) sign_pc_bgs_tree 27 treeInit
shrincs_block treeCall := pathRun {} signImage sign_pc_bgs_tree 9 0x1b34#64 SymState.init

private theorem fixedStoresFrame {r : Result} (s : MachineState) (lo hi : Nat)
    (h : r.st.mem.all (fun kv => kv.1.base.isNone &&
        decide (lo ≤ kv.1.off.toNat ∧ kv.1.off.toNat < hi)) = true) :
    MemEqOutside [(lo, hi)] s (r.toState s) := by
  apply SymState.memEqOutside s
  intro kv hkv a ha he
  have hh := List.all_eq_true.mp h kv hkv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hnil := Option.isNone_iff_eq_none.mp hh.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hnil] using he
  rw [he'] at ha
  have hOut := ha (lo, hi) (by simp)
  omega

theorem enter_sign (s : MachineState) (hp : s.pc = sign_pc_bgs_sign)
    (hsp : s.getReg .x2 = SignStart.stack) (ha : s.getReg .x10 = digest) :
    let t := signEntry.res.toState s
    Steps signImage s 27 27 t ∧ t.pc = 0x1ae4#64 ∧ t.getReg .x2 = signStack ∧
      t.getReg .x8 = digest ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x18 = 11#64 ∧
      t.getReg .x22 = 1#64 ∧ t.getReg .x23 = 256#64 ∧
      t.getReg .x26 = 0x5000#64 ∧ t.getReg .x27 = 0x2000#64 ∧
      t.getMem 0xfff5d8#64 = s.getReg .x1 ∧ MemEqOutside [(0xfff440, 0xfff5e0)] s t := by
  have hInit : signInit.toState s sign_pc_bgs_sign = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact ha.symm
  have hs := (pathRun_sound {} signImage 0x1ae4#64 s 40 sign_pc_bgs_sign signInit
    signEntry.res signEntry (by simp [signEntry.res])).1
  rw [hInit] at hs
  exact ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fixedStoresFrame s 0xfff440 0xfff5e0 rfl⟩

/-- RV64 passes the pointer to the 24-byte return object before the explicit
arguments of `bgs_tree`. -/
theorem call_tree (s : MachineState) (hp : s.pc = 0x1b34#64)
    (hsp : s.getReg .x2 = signStack) :
    let t := treeCall.res.toState s
    Steps signImage s 8 8 t ∧ t.pc = sign_pc_bgs_tree ∧
      t.getReg .x1 = 0x1b54#64 ∧ t.getReg .x2 = signStack ∧
      t.getReg .x10 = rootBuffer ∧ t.getReg .x11 = s.getReg .x18 ∧
      t.getReg .x12 = s.getReg .x19 ∧ t.getReg .x13 = s.getReg .x8 ∧
      t.getReg .x14 = s.getReg .x9 ∧ t.getReg .x15 = s.getReg .x20 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hs := (pathRun_sound {} signImage sign_pc_bgs_tree s 9 0x1b34#64 SymState.init
    treeCall.res treeCall (by simp [treeCall.res])).1
  rw [← hp, SymState.init_toState] at hs
  refine ⟨hs, rfl, rfl, hsp, ?_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  change s.getReg .x2 + 56#64 = rootBuffer
  rw [hsp]
  rfl

theorem enter_tree (s : MachineState) (hp : s.pc = sign_pc_bgs_tree)
    (hsp : s.getReg .x2 = signStack) :
    let t := treeEntry.res.toState s
    Steps signImage s 26 26 t ∧ t.pc = 0x2b6c#64 ∧ t.getReg .x2 = treeStack ∧
      t.getReg .x18 = s.getReg .x11 ∧ t.getReg .x24 = s.getReg .x13 ∧
      t.getMem treeStack = s.getReg .x10 ∧
      t.getMem (treeStack + 0x40#64) = s.getReg .x15 ∧
      t.getMem (treeStack + 0x68#64) = s.getReg .x14 ∧
      t.getMem (treeStack + 0x80#64) = s.getReg .x12 ∧
      MemEqOutside [(0xfff170, 0xfff440)] s t := by
  have hInit : treeInit.toState s sign_pc_bgs_tree = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hs := (symRunAux_sound {} signImage s (sign_block_2b04.take 26) sign_pc_bgs_tree
    27 treeInit treeEntry.res treeEntry (CodeAt.sub codeAt_sign_block_2b04 0 26 (by decide))
    (by simp [treeEntry.res])).1
  rw [hInit] at hs
  exact ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fixedStoresFrame s 0xfff170 0xfff440 rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
