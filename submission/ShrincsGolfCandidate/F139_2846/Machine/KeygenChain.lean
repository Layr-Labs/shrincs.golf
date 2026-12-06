import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainReturn

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainLoop
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainReturn
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

abbrev clobbers : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

abbrev frame (p : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat - 8, p.toNat + 48)]

private theorem savedRegister {p : Word} {s t : MachineState} (hv : StackValid p)
    (hm : MemEqOutside (workRanges p) s t) :
    t.getMem (p + 0xfffffffffffffff8#64) = s.getMem (p + 0xfffffffffffffff8#64) := by
  have hl := hv.1
  have hAddr : (p + 0xfffffffffffffff8#64).toNat = p.toNat - 8 :=
    word_sub_offset_toNat p 8 (by omega)
  apply hm
  intro rng h
  simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rw [hAddr] <;> omega

private theorem setupFrame (p : Word) {s t : MachineState} (hm : MemEqOutside (setupRanges p) s t) :
    MemEqOutside (frame p) s t := hm.mono (by
  intro w hw rng hr
  simp only [setupRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hw _ (by simp)
  · have := hw (p.toNat - 8, p.toNat + 48) (by simp)
    simp at this ⊢
    omega)

private theorem iterationFrame (p : Word) {s t : MachineState} (hm : MemEqOutside (workRanges p) s t) :
    MemEqOutside (frame p) s t := hm.mono (by
  intro w hw rng hr
  simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hw _ (by simp)
  · exact hw _ (by simp)
  · have := hw (p.toNat - 8, p.toNat + 48) (by simp)
    simp at this ⊢
    omega)

private theorem copyFrame (p : Word) {s t : MachineState}
    (hm : MemEqOutside [(p.toNat + 24, p.toNat + 48)] s t) :
    MemEqOutside (frame p) s t := hm.mono (by
  intro w hw rng hr
  simp only [List.mem_singleton] at hr
  subst rng
  have := hw (p.toNat - 8, p.toNat + 48) (by simp)
  simp at this ⊢
  omega)

/-- Machine call for one complete keygen chain. -/
theorem full (s : MachineState) (p : Word) (lf ch : Nat) (node : NodeC)
    (hv : StackValid p) (hpc : s.pc = keygen_pc_chain)
    (hIn : s.getReg .x11 = p) (hOut : s.getReg .x10 = p + 24#64)
    (hSp : s.getReg .x2 = p) (hHeader : s.getReg .x12 = w0WotsStep 3 lf ch 0)
    (hStart : s.getReg .x13 = 0#64) (hNode : SlotAt s p node) :
    SimRun keygenImage s (KeygenIdeal.chain lf ch 0 node 69) 2443 (fun t endNode c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ SlotAt t (p + 24#64) endNode ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (frame p) s t ∧
      c = ⟨2443, 11965, 69, 69⟩) := by
  obtain ⟨u, hSetup, huPc, huLoop, huSp, huOut, huSave, huReg, huMem⟩ :=
    setup s p lf ch node hpc hv hNode hIn hOut hSp hHeader hStart
  have hWalk := loop p lf ch 69 0 node u hv.slot (by decide)
    (by simpa using huPc) huLoop
  have hFinish := hWalk.then_steps_var (M := 9) (Q := fun t endNode c =>
    t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ SlotAt t (p + 24#64) endNode ∧
    RegsPreserved clobbers s t ∧ MemEqOutside (frame p) s t ∧
    c = ⟨2424, 11946, 69, 69⟩) (by
      rintro v endNode _ ⟨hvPc, hvSlot, hvReg, hvMem, rfl⟩ _
      obtain ⟨w, hRestore, hwPc, hwSp, hwSave, hwReg, hwMem⟩ :=
        restore v p (s.getReg .x8) hv hvPc ((hvReg .x2 (by decide)).trans huSp)
          ((savedRegister hv hvMem).trans huSave)
      obtain ⟨t, hCopy, htPc, htSlot, htReg, htMem⟩ := copy w p endNode hv hwPc
        ((hwReg .x14 (by decide)).trans ((hvReg .x14 (by decide)).trans huLoop.ptr))
        ((hwReg .x15 (by decide)).trans ((hvReg .x15 (by decide)).trans huOut))
        (by simpa only [SlotAt, hwMem] using hvSlot)
      have hRa : w.getReg .x1 = s.getReg .x1 :=
        (hwReg .x1 (by decide)).trans ((hvReg .x1 (by decide)).trans (huReg .x1 (by decide)))
      refine ⟨9, 9, t, le_rfl, hRestore.trans hCopy, by rw [htPc, hRa], htSlot, ?_, ?_, rfl⟩
      · intro r hr
        have hcopy : r ∉ [.x10, .x11, .x12] := by simp at hr ⊢; tauto
        rw [htReg r hcopy]
        by_cases h2 : r = .x2
        · subst r
          rw [hwSp, hSp]
        by_cases h8 : r = .x8
        · subst r
          exact hwSave
        have hsetup : r ∉ [.x2, .x6, .x7, .x10, .x12, .x13, .x14, .x15, .x16, .x17] := by
          simp at hr ⊢
          tauto
        have hloop : r ∉ changedRegisters := by
          simp [changedRegisters] at hr ⊢
          tauto
        have hrestore : r ∉ [.x2, .x8] := by simp [h2, h8]
        rw [hwReg r hrestore, hvReg r hloop, huReg r hsetup]
      · exact (setupFrame p huMem).trans ((iterationFrame p hvMem).trans
          (fun a ha => (copyFrame p htMem a ha).trans (hwMem a))))
  refine (SimRun.steps_then hSetup hFinish).conseq (by decide) ?_
  rintro t endNode c ⟨c', ⟨htPc, htSlot, htReg, htMem, rfl⟩, _, rfl⟩ _
  exact ⟨htPc, htSlot, htReg, htMem, rfl⟩

/-- The compiler keeps the second chain call, even when its start is 69.
    This path returns the input node without invoking HASH. -/
theorem empty_steps (s : MachineState) (p : Word) (node : NodeC)
    (hv : StackValid p) (hpc : s.pc = keygen_pc_chain)
    (hIn : s.getReg .x11 = p) (hOut : s.getReg .x10 = p + 24#64)
    (hStart : s.getReg .x13 = 69#64) (hNode : SlotAt s p node) :
    ∃ t, Steps keygenImage s 11 11 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      SlotAt t (p + 24#64) node ∧ RegsPreserved clobbers s t ∧ MemEqOutside (frame p) s t := by
  have ho : chainStart.res.obligs s := by simp [Result.obligs, chainStart.res, Oblig.all]
  let u := chainStart.res.toState s
  have hs := symRun_sound chainStart codeAt_keygen_block_1418 s hpc ho
  change Steps keygenImage s 4 4 u at hs
  have huPc : u.pc = 0x14f8#64 := by
    simp (config := {decide := true}) [u, chainStart.res, E.eval, CmpOp.eval, BinOp.eval, hStart]
  have huSlot : SlotAt u p node := hNode
  obtain ⟨t, hSteps, htPc, htSlot, htReg, htMem⟩ := copy u p node hv huPc hIn hOut huSlot
  refine ⟨t, hs.trans hSteps, htPc, htSlot, ?_, copyFrame p htMem⟩
  exact RegsPreserved.trans
    (Base.SymState.regsPreserved (st := chainStart.res.st) (clob := [.x14, .x15, .x16]) rfl s _)
    htReg (by intro r hr; simp at hr ⊢; tauto) (by intro r hr; simp at hr ⊢; tauto)

theorem empty (s : MachineState) (p : Word) (node : NodeC)
    (hv : StackValid p) (hpc : s.pc = keygen_pc_chain)
    (hIn : s.getReg .x11 = p) (hOut : s.getReg .x10 = p + 24#64)
    (hStart : s.getReg .x13 = 69#64) (hNode : SlotAt s p node) :
    SimRun keygenImage s (pure node) 11 (fun t endNode c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ SlotAt t (p + 24#64) endNode ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (frame p) s t ∧ c = ⟨11, 11, 0, 0⟩) := by
  obtain ⟨t, htSteps, htPc, htSlot, htReg, htMem⟩ := empty_steps s p node hv hpc hIn hOut hStart hNode
  refine (SimRun.of_steps_val node htSteps).conseq le_rfl ?_
  rintro w a c ⟨rfl, rfl, rfl⟩ _
  exact ⟨htPc, htSlot, htReg, htMem, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.KeygenChain
