import ShrincsGolfCandidate.ShrincsSignEntry

/-! Store a XMSS authentication node and advance the signing height loop. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def pointer (tree : Fin 5) (height : Fin 9) : Nat := 3047+704*tree.val+16*height.val

def entry (tree : Fin 5) (height : Fin 9) : SymState :=
  let regs := RegFile.init.set .x21 (.c (BitVec.ofNat 64 height.val))
  let regs := regs.set .x19 (.c (BitVec.ofNat 64 (pointer tree height)))
  { SymState.init with regs := regs.set .x24 (.c 9) }

def stop (height : Fin 9) : Word := if height.val < 8 then 8512 else 6448

def count (height : Fin 9) : Nat := if height.val < 8 then 40 else 33

shrincs_block first := pathRun {} ShrincsMachine.signImage 8512 60 6316 (entry 0 0)

-- Each case of `frame` is executed once; `frame` only looks the results up.
shrincs_block frame_run_0_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_0_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_0_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_0_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_0_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_0_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_0_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_0_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_0_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 6316 (entry ⟨0, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_1_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_1_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_1_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_1_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_1_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_1_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_1_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_1_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_1_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 6316 (entry ⟨1, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_2_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_2_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_2_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_2_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_2_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_2_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_2_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_2_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_2_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 6316 (entry ⟨2, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_3_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_3_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_3_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_3_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_3_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_3_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_3_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_3_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_3_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 6316 (entry ⟨3, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_4_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_4_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_4_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_4_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_4_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_4_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_4_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_4_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_4_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 6316 (entry ⟨4, by decide⟩ ⟨8, by decide⟩)

def frame_results : List Result := [
  frame_run_0_0.res,
  frame_run_0_1.res,
  frame_run_0_2.res,
  frame_run_0_3.res,
  frame_run_0_4.res,
  frame_run_0_5.res,
  frame_run_0_6.res,
  frame_run_0_7.res,
  frame_run_0_8.res,
  frame_run_1_0.res,
  frame_run_1_1.res,
  frame_run_1_2.res,
  frame_run_1_3.res,
  frame_run_1_4.res,
  frame_run_1_5.res,
  frame_run_1_6.res,
  frame_run_1_7.res,
  frame_run_1_8.res,
  frame_run_2_0.res,
  frame_run_2_1.res,
  frame_run_2_2.res,
  frame_run_2_3.res,
  frame_run_2_4.res,
  frame_run_2_5.res,
  frame_run_2_6.res,
  frame_run_2_7.res,
  frame_run_2_8.res,
  frame_run_3_0.res,
  frame_run_3_1.res,
  frame_run_3_2.res,
  frame_run_3_3.res,
  frame_run_3_4.res,
  frame_run_3_5.res,
  frame_run_3_6.res,
  frame_run_3_7.res,
  frame_run_3_8.res,
  frame_run_4_0.res,
  frame_run_4_1.res,
  frame_run_4_2.res,
  frame_run_4_3.res,
  frame_run_4_4.res,
  frame_run_4_5.res,
  frame_run_4_6.res,
  frame_run_4_7.res,
  frame_run_4_8.res]

def frame (tree : Fin 5) (height : Fin 9) : Result :=
  frame_results.getD (9 * tree.val + height.val) first.res

theorem computed (tree : Fin 5) (height : Fin 9) :
    pathRun {} ShrincsMachine.signImage (stop height) 60 6316 (entry tree height) =
      some (frame tree height) := by
  fin_cases tree <;> fin_cases height
  · exact frame_run_0_0
  · exact frame_run_0_1
  · exact frame_run_0_2
  · exact frame_run_0_3
  · exact frame_run_0_4
  · exact frame_run_0_5
  · exact frame_run_0_6
  · exact frame_run_0_7
  · exact frame_run_0_8
  · exact frame_run_1_0
  · exact frame_run_1_1
  · exact frame_run_1_2
  · exact frame_run_1_3
  · exact frame_run_1_4
  · exact frame_run_1_5
  · exact frame_run_1_6
  · exact frame_run_1_7
  · exact frame_run_1_8
  · exact frame_run_2_0
  · exact frame_run_2_1
  · exact frame_run_2_2
  · exact frame_run_2_3
  · exact frame_run_2_4
  · exact frame_run_2_5
  · exact frame_run_2_6
  · exact frame_run_2_7
  · exact frame_run_2_8
  · exact frame_run_3_0
  · exact frame_run_3_1
  · exact frame_run_3_2
  · exact frame_run_3_3
  · exact frame_run_3_4
  · exact frame_run_3_5
  · exact frame_run_3_6
  · exact frame_run_3_7
  · exact frame_run_3_8
  · exact frame_run_4_0
  · exact frame_run_4_1
  · exact frame_run_4_2
  · exact frame_run_4_3
  · exact frame_run_4_4
  · exact frame_run_4_5
  · exact frame_run_4_6
  · exact frame_run_4_7
  · exact frame_run_4_8

theorem steps (tree : Fin 5) (height : Fin 9) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry tree height).toState s 6316)
      (count height) (count height) ((frame tree height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop height) s _ _ _ _
    (computed tree height) ((Oblig.all_iff s (frame tree height).st.obl).mp
      (by fin_cases tree <;> fin_cases height <;> exact True.intro))).1
  have counts : (frame tree height).steps = count height ∧
      (frame tree height).cycles = count height := by
    fin_cases tree <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem pc (tree : Fin 5) (height : Fin 9) (s : MachineState) :
    ((frame tree height).toState s).pc = stop height := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_height (tree : Fin 5) (height : Fin 9) (s : MachineState) :
    ((frame tree height).toState s).getReg .x21 = BitVec.ofNat 64 (height.val+1) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_pointer (tree : Fin 5) (height : Fin 9) (s : MachineState) :
    ((frame tree height).toState s).getReg .x19 = BitVec.ofNat 64 (pointer tree height+16) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem stack (tree : Fin 5) (height : Fin 9) (s : MachineState) :
    ((frame tree height).toState s).getReg .x2 = s.getReg .x2 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_arguments (tree : Fin 5) (height : Fin 8) (s : MachineState) :
    ((frame tree ⟨height.val,by omega⟩).toState s).getReg .x12 = BitVec.ofNat 64 (height.val+1) ∧
    ((frame tree ⟨height.val,by omega⟩).toState s).getReg .x1 = 6316 := by
  fin_cases tree <;> fin_cases height <;> exact ⟨rfl,rfl⟩

theorem limit (tree : Fin 5) (height : Fin 9) (s : MachineState) :
    ((frame tree height).toState s).getReg .x24 = 9 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem return_address (tree : Fin 5) (height : Fin 9) (s : MachineState)
    (hr : s.getReg .x1 = 6316) :
    ((frame tree height).toState s).getReg .x1 = 6316 := by
  fin_cases tree <;> fin_cases height <;> first | rfl | exact hr

theorem entry_eq (tree : Fin 5) (height : Fin 9) (s : MachineState)
    (hp : s.pc = 6316) (hc : s.getReg .x21 = BitVec.ofNat 64 height.val)
    (hi : s.getReg .x19 = BitVec.ofNat 64 (pointer tree height))
    (hl : s.getReg .x24 = 9) :
    (entry tree height).toState s 6316 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact hi.symm | exact hl.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignXmssSiblingStore
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingStore.steps
