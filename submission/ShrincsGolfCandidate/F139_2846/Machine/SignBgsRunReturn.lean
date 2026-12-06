import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def savedReg : Fin 13 → Reg :=
  ![.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def savedAddr (sp : Word) (i : Fin 13) : Word :=
  sp - BitVec.ofNat 64 (8 * (i.val + 1))

def SavedAt (callee caller : MachineState) (sp : Word) : Prop :=
  ∀ i, callee.getMem (savedAddr sp i) = caller.getReg (savedReg i)

theorem SavedAt.of_frame {s t caller : MachineState} {sp : Word} {frame : List (Nat × Nat)}
    (hs : SavedAt s caller sp) (hm : MemEqOutside frame s t)
    (hout : ∀ i, ∀ rg ∈ frame,
      (savedAddr sp i).toNat < rg.1 ∨ rg.2 ≤ (savedAddr sp i).toNat) :
    SavedAt t caller sp :=
  fun i => (hm _ (hout i)).trans (hs i)

theorem sign_saved (s : MachineState) :
    SavedAt (signEntry.res.toState s) s SignStart.stack := by
  intro i
  fin_cases i <;> rfl

theorem tree_saved (s : MachineState) :
    SavedAt (treeEntry.res.toState s) s signStack := by
  intro i
  fin_cases i <;> rfl

private def signInit : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c signStack) }

private def treeInit : SymState :=
  { SymState.init with regs :=
    (RegFile.init.set .x2 (.c treeStack)).set .x13 (.c rootBuffer) }

shrincs_block signReturn := symRunAux {} sign_block_1d80 0x1d80#64 16 signInit
shrincs_block treeCopy := symRunAux {} (sign_block_3144.take 4) 0x3144#64 5 SymState.init
shrincs_block treeReturn := symRunAux {} (sign_block_3144.drop 4) 0x3154#64 19 treeInit

/-- Restore the BGS signing frame after the final owner-tree merge. -/
theorem finish_sign (s caller : MachineState) (hpc : s.pc = 0x1d80#64)
    (hsp : s.getReg .x2 = signStack) (hcsp : caller.getReg .x2 = SignStart.stack)
    (hSaved : SavedAt s caller SignStart.stack)
    (hra : caller.getReg .x1 &&& ~~~1#64 = caller.getReg .x1) :
    let t := signReturn.res.toState s
    Steps signImage s 15 15 t ∧ t.pc = caller.getReg .x1 ∧
      t.getReg .x2 = caller.getReg .x2 ∧
      (∀ i, t.getReg (savedReg i) = caller.getReg (savedReg i)) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hinit : signInit.toState s 0x1d80#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hs := (symRunAux_sound {} signImage s sign_block_1d80 0x1d80#64 16 signInit
    signReturn.res signReturn codeAt_sign_block_1d80 (by simp [signReturn.res])).1
  rw [hinit] at hs
  have hr : ∀ i, (signReturn.res.toState s).getReg (savedReg i) =
      caller.getReg (savedReg i) := by
    intro i
    have he : (signReturn.res.toState s).getReg (savedReg i) = s.getMem (savedAddr SignStart.stack i) := by
      fin_cases i <;> rfl
    exact he.trans (hSaved i)
  have hp : (signReturn.res.toState s).pc = caller.getReg .x1 := by
    change s.getMem (savedAddr SignStart.stack 0) &&& ~~~1#64 = caller.getReg .x1
    rw [hSaved 0]
    exact hra
  exact ⟨hs, hp, hcsp.symm, hr, fun _ => rfl⟩

theorem fixedStoresFrame {r : Result} (s : MachineState) (lo hi : Nat)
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

/-- Copy the final round root to the caller's hidden RV64 return object
and restore the registers saved on entry to `bgs_tree`. -/
theorem finish_tree (s caller : MachineState) (root : NodeC) (hpc : s.pc = 0x3144#64)
    (hsp : s.getReg .x2 = treeStack) (hcsp : caller.getReg .x2 = signStack)
    (hret : s.getMem treeStack = rootBuffer) (hSaved : SavedAt s caller signStack)
    (hRoot : SlotAt s 0xfff258#64 root)
    (hra : caller.getReg .x1 &&& ~~~1#64 = caller.getReg .x1) :
    let t := treeReturn.res.toState (treeCopy.res.toState s)
    Steps signImage s 22 22 t ∧ t.pc = caller.getReg .x1 ∧
      t.getReg .x2 = caller.getReg .x2 ∧
      (∀ i, t.getReg (savedReg i) = caller.getReg (savedReg i)) ∧
      SlotAt t rootBuffer root ∧ MemEqOutside [(0xfff478, 0xfff490)] s t := by
  let u := treeCopy.res.toState s
  have hObl : treeCopy.res.obligs s := by
    simp (config := {decide := true}) [treeCopy.res, Result.obligs, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, hsp]
  have h₁ := (symRunAux_sound {} signImage s (sign_block_3144.take 4) 0x3144#64 5 SymState.init
    treeCopy.res treeCopy (CodeAt.sub codeAt_sign_block_3144 0 4 (by decide)) ((Oblig.all_iff _ _).mp hObl)).1
  rw [← hpc, SymState.init_toState] at h₁
  have hu : u.getReg .x13 = rootBuffer := by
    change s.getMem (s.getReg .x2) = _
    rwa [hsp]
  have hinit : treeInit.toState u 0x3154#64 = u := by
    refine MachineState.ext' ?_ rfl rfl rfl rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact hu.symm
  have hCode : CodeAt signImage 0x3154#64 (sign_block_3144.drop 4) :=
    CodeAt.sub codeAt_sign_block_3144 4 18 (by decide)
  have h₂ := (symRunAux_sound {} signImage u (sign_block_3144.drop 4) 0x3154#64 19 treeInit
    treeReturn.res treeReturn hCode (by simp [treeReturn.res])).1
  rw [hinit] at h₂
  have hSaved' : SavedAt u caller signStack := hSaved
  have hr : ∀ i, (treeReturn.res.toState u).getReg (savedReg i) =
      caller.getReg (savedReg i) := by
    intro i
    have he : (treeReturn.res.toState u).getReg (savedReg i) = u.getMem (savedAddr signStack i) := by
      fin_cases i <;> rfl
    exact he.trans (hSaved' i)
  have hp : (treeReturn.res.toState u).pc = caller.getReg .x1 := by
    change u.getMem (savedAddr signStack 0) &&& ~~~1#64 = caller.getReg .x1
    rw [hSaved' 0]
    exact hra
  have hslot : SlotAt (treeReturn.res.toState u) rootBuffer root := by
    obtain ⟨h0, h1, h2⟩ := hRoot
    exact ⟨by change s.getMem (s.getReg .x2 + 232#64) = _; rwa [hsp],
      by change s.getMem (s.getReg .x2 + 240#64) = _; rwa [hsp],
      by change s.getMem (s.getReg .x2 + 248#64) = _; rwa [hsp]⟩
  have hframe : MemEqOutside [(0xfff478, 0xfff490)] s u := fun _ _ => rfl
  exact ⟨h₁.trans h₂, hp, hcsp.symm, hr, hslot,
    hframe.trans (fixedStoresFrame u 0xfff478 0xfff490 rfl)⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn
