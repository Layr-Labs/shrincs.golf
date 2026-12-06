import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeReturn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame

set_option maxRecDepth 8000

shrincs_block treeRestore := symRun {} keygen_block_1648 0x1648#64 10
shrincs_block treeFinish := pathRun {} keygenImage 0x1124#64 12 0x111c#64 SymState.init
set_option maxHeartbeats 800000 in
shrincs_block treeLeaf := pathRun {} keygenImage keygen_pc_wots_leaf 15 0x1128#64 SymState.init

abbrev restored : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21]

private theorem frameWords (s : MachineState) (p : Word) (hv : StackValid p)
    (hsp : s.getReg .x2 = p) :
    ∀ o ∈ treeRestore.res.st.obl, o.holds s := by
  intro o ho
  simp only [treeRestore.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Oblig.holds, Addr.eval, E.eval, hsp]
  · exact savedAddress_valid hv 0
  · exact savedAddress_valid hv 1
  · exact savedAddress_valid hv 2
  · exact savedAddress_valid hv 3
  · exact savedAddress_valid hv 4
  · exact savedAddress_valid hv 5
  · exact savedAddress_valid hv 6

private theorem readRestored (s caller t : MachineState) (p : Word)
    (hm : SavedAt s p caller) (hsp : s.getReg .x2 = p)
    (hState : t = treeRestore.res.toState s) :
    ∀ j : Fin 7, t.getReg (savedReg j) = caller.getReg (savedReg j) := by
  intro j
  subst t
  fin_cases j <;> first
    | (change s.getMem (s.getReg .x2 + 8#64) = _; rw [hsp]; exact hm 0)
    | (change s.getMem (s.getReg .x2 + 16#64) = _; rw [hsp]; exact hm 1)
    | (change s.getMem (s.getReg .x2 + 24#64) = _; rw [hsp]; exact hm 2)
    | (change s.getMem (s.getReg .x2 + 32#64) = _; rw [hsp]; exact hm 3)
    | (change s.getMem (s.getReg .x2 + 40#64) = _; rw [hsp]; exact hm 4)
    | (change s.getMem (s.getReg .x2 + 48#64) = _; rw [hsp]; exact hm 5)
    | (change s.getMem (s.getReg .x2 + 56#64) = _; rw [hsp]; exact hm 6)

/-- Restore caller registers and return the converted node in a0 and a1. -/
theorem finish (s caller : MachineState) (p : Word)
    (hv : StackValid p) (hpc : s.pc = 0x111c#64)
    (hsp : s.getReg .x2 = p) (hm : SavedAt s p caller) :
    ∃ t, Steps keygenImage s 12 12 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 64#64 ∧
      (∀ j : Fin 7, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved (.x5 :: restored) s t ∧ (∀ w, t.getMem w = s.getMem w) := by
  let u := treeFinish.res.toState s
  have ho : ∀ o ∈ treeFinish.res.st.obl, o.holds s := by
    intro o ho
    exact frameWords s p hv hsp o ho
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage 0x1124#64 s 12 0x111c#64 SymState.init
      treeFinish.res treeFinish ho
  rw [← hpc, SymState.init_toState] at hs
  have hret := Steps.of_ret codeAt_keygen_block_1124 0 rfl u rfl
  let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  have hRegs : ∀ j : Fin 7, t.getReg (savedReg j) = caller.getReg (savedReg j) := by
    intro j
    have h := readRestored s caller (treeRestore.res.toState s) p hm hsp rfl
    fin_cases j <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5 | exact h 6
  have hra : u.getReg .x1 = caller.getReg .x1 := hRegs 6
  refine ⟨t, hs.trans hret, ?_, ?_, hRegs, ?_, fun _ => rfl⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [hra]
  · change s.getReg .x2 + 64#64 = _
    rw [hsp]
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact Base.SymState.regsPreserved (st := treeFinish.res.st) rfl s _ r hr

/-- A height-zero tree restores its own frame before tail-calling the
    WOTS leaf routine. -/
theorem leaf (s caller : MachineState) (p : Word)
    (hv : StackValid p) (hpc : s.pc = 0x1128#64)
    (hsp : s.getReg .x2 = p) (hm : SavedAt s p caller) :
    ∃ t, Steps keygenImage s 14 14 t ∧ t.pc = keygen_pc_wots_leaf ∧
      t.getReg .x2 = p + 64#64 ∧ t.getReg .x10 = s.getReg .x8 ∧
      (∀ j : Fin 7, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved (.x5 :: .x6 :: .x10 :: restored) s t ∧ (∀ w, t.getMem w = s.getMem w) := by
  have ho : ∀ o ∈ treeLeaf.res.st.obl, o.holds s := by
    intro o ho
    exact frameWords s p hv hsp o ho
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage keygen_pc_wots_leaf s 15 0x1128#64 SymState.init
      treeLeaf.res treeLeaf ho
  rw [← hpc, SymState.init_toState] at hs
  refine ⟨treeLeaf.res.toState s, hs, rfl, ?_, rfl, ?_,
    Base.SymState.regsPreserved (st := treeLeaf.res.st) rfl s _, fun _ => rfl⟩
  · change s.getReg .x2 + 64#64 = _
    rw [hsp]
  · intro j
    have h := readRestored s caller (treeRestore.res.toState s) p hm hsp rfl
    fin_cases j <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5 | exact h 6

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeReturn
