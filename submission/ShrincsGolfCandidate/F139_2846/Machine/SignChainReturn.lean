import ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter

namespace ShrincsGolfCandidate.F139_2846.Machine.SignChainReturn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter

set_option maxRecDepth 8000

shrincs_block restoreStack := symRun {} sign_block_32d8 0x32d8#64 3
shrincs_block copySlot := symRun {} sign_block_32e0 0x32e0#64 8

theorem restore (s : MachineState) (sp value : Word)
    (hv : accessValid (saved sp) 8 = true) (hpc : s.pc = 0x32d8#64)
    (hsp : s.getReg .x2 = sp + 0xfffffffffffffff0#64) (hm : s.getMem (saved sp) = value) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = 0x32e0#64 ∧
      t.getReg .x2 = sp ∧ t.getReg .x8 = value ∧
      RegsPreserved [.x2, .x8] s t ∧ (∀ w, t.getMem w = s.getMem w) := by
  have hoff : (sp + 0xfffffffffffffff0#64) + 8#64 = saved sp := by
    change (sp + 0xfffffffffffffff0#64) + 8#64 = sp + 0xfffffffffffffff8#64
    rw [BitVec.add_assoc]; rfl
  have ho : restoreStack.res.obligs s := by
    simpa [Result.obligs, restoreStack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hoff] using hv
  refine ⟨restoreStack.res.toState s, symRun_sound restoreStack codeAt_sign_block_32d8 s hpc ho,
    rfl, ?_, ?_, SymState.regsPreserved (st := restoreStack.res.st) rfl s _, fun _ => rfl⟩
  · change s.getReg .x2 + 16#64 = _
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero _
  · change s.getMem (s.getReg .x2 + 8#64) = _
    rw [hsp, hoff, hm]

private theorem validWord (p : Word) (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  obtain ⟨_, hal, hb⟩ := hp
  have hj := j.isLt
  have hm : MEMORY_BYTES < 2 ^ 64 := by decide
  apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- Return the current node through the caller-supplied result pointer. All
    three input limbs are read before any result limb is written. -/
theorem copy (s : MachineState) (p q : Word) (node : NodeC) (hp : SlotValid p) (hq : SlotValid q)
    (hpc : s.pc = 0x32e0#64) (hin : s.getReg .x17 = p) (hout : s.getReg .x6 = q)
    (hslot : SlotAt s p node) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      SlotAt t q node ∧ RegsPreserved [.x10, .x11, .x12] s t ∧
      MemEqOutside [(q.toNat, q.toNat + 24)] s t := by
  have h0 := validWord p hp 0
  have h1 := validWord p hp 1
  have h2 := validWord p hp 2
  have h3 := validWord q hq 0
  have h4 := validWord q hq 1
  have h5 := validWord q hq 2
  change accessValid (p + 0#64) 8 = true at h0
  change accessValid (p + 8#64) 8 = true at h1
  change accessValid (p + 16#64) 8 = true at h2
  change accessValid (q + 0#64) 8 = true at h3
  change accessValid (q + 8#64) 8 = true at h4
  change accessValid (q + 16#64) 8 = true at h5
  simp only [BitVec.add_zero] at h0 h3
  have ho : copySlot.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, copySlot.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, hin, hout, h0, h1, h2, h3, h4, h5]
  let t := copySlot.res.toState s
  refine ⟨t, symRun_sound copySlot codeAt_sign_block_32e0 s hpc ho, rfl, ?_,
    SymState.regsPreserved (st := copySlot.res.st) rfl s _, ?_⟩
  · have hadd (a b : Word) : q + a = q + b ↔ a = b :=
      ⟨word_add_cancel_left, congrArg (q + ·)⟩
    obtain ⟨ha, hb, hc⟩ := hslot
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, copySlot.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hin, hout, hadd, ha, hb, hc, show ∀ a : Word, q = q + a ↔ a = 0#64 by
          intro a
          constructor
          · intro he
            exact ((hadd 0 a).mp (by rw [show (0 : Word) = 0#64 from rfl, BitVec.add_zero]; exact he)).symm
          · intro he; rw [he, BitVec.add_zero]]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have ht := hw (q.toNat, q.toNat + 24) (by simp)
    have hbound := hq.2.2
    have hmem : MEMORY_BYTES < 2 ^ 64 := by decide
    simp only [copySlot.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [Addr.eval, E.eval, hout] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at ht <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.SignChainReturn
