import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenChainReturn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup

set_option maxRecDepth 8000

shrincs_block restoreStack := symRun {} keygen_block_14f0 0x14f0#64 3
shrincs_block copySlot := symRun {} keygen_block_14f8 0x14f8#64 8

/-- Restore the stack and the radix scratch register after a nonempty walk. -/
theorem restore (s : MachineState) (p : Word) (saved : Word)
    (hv : StackValid p) (hpc : s.pc = 0x14f0#64)
    (hsp : s.getReg .x2 = p + 0xfffffffffffffff0#64)
    (hm : s.getMem (p + 0xfffffffffffffff8#64) = saved) :
    ∃ t, Steps keygenImage s 2 2 t ∧ t.pc = 0x14f8#64 ∧
      t.getReg .x2 = p ∧ t.getReg .x8 = saved ∧
      RegsPreserved [.x2, .x8] s t ∧ (∀ w, t.getMem w = s.getMem w) := by
  have ho : restoreStack.res.obligs s := by
    simpa [Result.obligs, restoreStack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hsp, BitVec.add_assoc] using hv.save
  refine ⟨restoreStack.res.toState s, symRun_sound restoreStack codeAt_keygen_block_14f0 s hpc ho,
    rfl, ?_, ?_, Base.SymState.regsPreserved (st := restoreStack.res.st) rfl s _, fun _ => rfl⟩
  · simp [restoreStack.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_assoc]
  · simpa [restoreStack.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_assoc] using hm

/-- Return the current node through the caller's separate three-word slot. -/
theorem copy (s : MachineState) (p : Word) (node : NodeC)
    (hv : StackValid p) (hpc : s.pc = 0x14f8#64)
    (hIn : s.getReg .x14 = p) (hOut : s.getReg .x15 = p + 24#64)
    (hSlot : SlotAt s p node) :
    ∃ t, Steps keygenImage s 7 7 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      SlotAt t (p + 24#64) node ∧ RegsPreserved [.x10, .x11, .x12] s t ∧
      MemEqOutside [(p.toNat + 24, p.toNat + 48)] s t := by
  have ha0 : accessValid p 8 = true := by simpa using hv.word 0
  have ha1 : accessValid (p + 8#64) 8 = true := hv.word 1
  have ha2 : accessValid (p + 16#64) 8 = true := hv.word 2
  have ha3 : accessValid (p + 24#64) 8 = true := hv.word 3
  have ha4 : accessValid (p + 32#64) 8 = true := hv.word 4
  have ha5 : accessValid (p + 40#64) 8 = true := hv.word 5
  have ho : copySlot.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, copySlot.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, hIn, hOut, BitVec.add_assoc, ha0, ha1, ha2, ha3, ha4, ha5]
  let t := copySlot.res.toState s
  refine ⟨t, symRun_sound copySlot codeAt_keygen_block_14f8 s hpc ho, rfl, ?_,
    Base.SymState.regsPreserved (st := copySlot.res.st) rfl s _, ?_⟩
  · have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
      ⟨word_add_cancel_left, congrArg (p + ·)⟩
    obtain ⟨h0, h1, h2⟩ := hSlot
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, copySlot.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hIn, hOut, BitVec.add_assoc, hAdd, h0, h1, h2]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have ht := hw (p.toNat + 24, p.toNat + 48) (by simp)
    have hRange := hv.2.2
    unfold MEMORY_BYTES at hRange
    simp only [copySlot.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [Addr.eval, E.eval, hOut, BitVec.add_assoc] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at ht <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenChainReturn
