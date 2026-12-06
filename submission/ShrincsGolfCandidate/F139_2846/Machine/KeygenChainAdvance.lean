import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenChainAdvance

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

shrincs_block advanceBlock := symRun {} keygen_block_1490 0x1490#64 25

def incrementCounter (counter : Word) : Word :=
  BinOp.eval (.w .add) counter 1#64

private theorem fixed_remu (w : Word) : rv64_remu w 139#64 = w % 139#64 := rfl

/-- Convert a HASH answer into a chain slot, update the loop counters, and
    dispatch to the next request or the return path. -/
theorem advance (s : MachineState) (p counter header : Word) (a : BitVec 256)
    (hpc : s.pc = 0x1490#64) (hp : SlotValid p)
    (hPtr : s.getReg .x14 = p) (hReq : s.getReg .x17 = 0x1000#64)
    (hRadix : s.getReg .x6 = 139#64) (hStride : s.getReg .x7 = 0x100000000#64)
    (hCtr : s.getReg .x16 = counter) (hHeader : s.getReg .x13 = header)
    (h0 : s.getMem 0x1180#64 = a.extractLsb' 0 64)
    (h1 : s.getMem 0x1188#64 = a.extractLsb' 64 64)
    (h2 : s.getMem 0x1190#64 = a.extractLsb' 128 64)
    (h3 : s.getMem 0x1198#64 = a.extractLsb' 192 64) :
    ∃ t, Steps keygenImage s 24 33 t ∧
      t.pc = (if incrementCounter counter = 0 then 0x14f0#64 else 0x1464#64) ∧
      SlotAt t p (loNodeC a) ∧ t.getReg .x10 = (chainSlot (loNodeC a)).2.2 ∧
      t.getReg .x16 = incrementCounter counter ∧ t.getReg .x13 = header + 0x100000000#64 ∧
      RegsPreserved [.x5, .x8, .x10, .x11, .x13, .x16, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  have hv (j : Fin 3) : accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    have ⟨_, ha, hr⟩ := hp
    have hj := j.isLt
    apply accessValid_of_nat
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold MEMORY_BYTES at *
      omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have hv0 : accessValid p 8 = true := by simpa using hv 0
  have hv1 : accessValid (p + 8#64) 8 = true := hv 1
  have hv2 : accessValid (p + 16#64) 8 = true := hv 2
  have ho : advanceBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, advanceBlock.res, Oblig.all,
      Oblig.holds, Addr.eval, E.eval, hPtr, hReq, hv0, hv1, hv2]
  let t := advanceBlock.res.toState s
  have hab (off off' : Word) : p + off = p + off' ↔ off = off' :=
    ⟨word_add_cancel_left, fun h => congrArg (p + ·) h⟩
  have ha (off : Word) : p + off = p ↔ off = 0 := by
    have h := hab off 0
    rw [show p + (0 : Word) = p from BitVec.add_zero p] at h
    exact h
  refine ⟨t, symRun_sound advanceBlock codeAt_keygen_block_1490 s hpc ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, advanceBlock.res, E.eval, CmpOp.eval, hCtr, incrementCounter] <;> rfl
  · unfold SlotAt
    rw [chainSlot_answer]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, advanceBlock.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hPtr, hReq, hRadix, h0, h1, h2, h3, fixed_remu, digitWord, ha, hab,
        eq_comm (a := p), BitVec.or_comm]
  · rw [chainSlot_answer]
    simp (config := {decide := true}) [t, advanceBlock.res, RegFile.get, Addr.eval, E.eval,
      BinOp.eval, hReq, h1]
  · change incrementCounter (s.getReg .x16) = incrementCounter counter
    rw [hCtr]
  · change s.getReg .x13 + s.getReg .x7 = header + 0x100000000#64
    rw [hHeader, hStride]
  · exact Base.SymState.regsPreserved (st := advanceBlock.res.st) rfl s _
  · apply SymState.memEqOutside
    simp only [advanceBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk w hw
    have h := hw (p.toNat, p.toNat + 24) (by simp)
    have hr := hp.2.2
    unfold MEMORY_BYTES at hr
    rcases hk with rfl | rfl | rfl <;> simp [Addr.eval, E.eval, hPtr] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenChainAdvance
