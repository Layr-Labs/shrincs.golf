import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafChainArgs

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint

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

def seedAddress (p : Word) (ch : Nat) : Word := p + BitVec.ofNat 64 (48 + 24 * ch)
def endpointAddress (ch : Nat) : Word := BitVec.ofNat 64 (0x11a8 + 16 * ch)

structure LoopRegs (s : MachineState) (p : Word) (lf ch : Nat) (mask : Word) : Prop where
  stack : s.getReg .x2 = p
  leaf : s.getReg .x8 = BitVec.ofNat 64 lf
  bits : s.getReg .x9 = mask
  seed : s.getReg .x19 = seedAddress p ch
  offset : s.getReg .x20 = BitVec.ofNat 64 (ch * 2 ^ 24)
  counter : s.getReg .x21 = BitVec.ofNat 64 ch
  base : s.getReg .x22 = w0WotsStep 3 lf 0 0
  endpoint : s.getReg .x23 = endpointAddress ch + 8#64
  limit : s.getReg .x24 = 20#64
  stride : s.getReg .x25 = 0x1000000#64

def EndpointAt (s : MachineState) (ch : Nat) (n : NodeC) : Prop :=
  s.getMem (endpointAddress ch) = (nodeCWords n).1 ∧
  s.getMem (endpointAddress ch + 8#64) = (nodeCWords n).2

shrincs_block loopInit := symRun {} keygen_block_11c0 0x11c0#64 12
shrincs_block writeEndpoint := symRun {} keygen_block_1250 0x1250#64 13

private theorem baseHeader (lf : Nat) (hl : lf < 256) :
    ((BitVec.ofNat 64 lf <<< 32) >>> 20) + 792#64 = w0WotsStep 3 lf 0 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, w0WotsStep]
  omega

theorem init (s : MachineState) (p : Word) (lf : Nat)
    (hl : lf < 256) (hpc : s.pc = 0x11c0#64)
    (hsp : s.getReg .x2 = p) (hLf : s.getReg .x8 = BitVec.ofNat 64 lf)
    (hp : s.getReg .x19 = seedAddress p 0) :
    ∃ t, Steps keygenImage s 11 11 t ∧ t.pc = 0x11ec#64 ∧ LoopRegs t p lf 0 0#64 ∧
      RegsPreserved [.x9, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : loopInit.res.obligs s := by simp [Result.obligs, loopInit.res, Oblig.all]
  let t := loopInit.res.toState s
  have hHeader : t.getReg .x22 = w0WotsStep 3 lf 0 0 := by
    change ((s.getReg .x8 <<< 32) >>> 20) + 792#64 = _
    rw [hLf]
    exact baseHeader lf hl
  refine ⟨t, symRun_sound loopInit codeAt_keygen_block_11c0 s hpc ho, rfl,
    ⟨hsp, hLf, rfl, hp, rfl, rfl, hHeader, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩
  exact Base.SymState.regsPreserved (st := loopInit.res.st) rfl s _

private theorem seed_next (p : Word) (ch : Nat) :
    seedAddress p ch + 24#64 = seedAddress p (ch + 1) := by
  unfold seedAddress
  rw [BitVec.add_assoc, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
  apply congrArg (fun n => p + BitVec.ofNat 64 n)
  omega

private theorem endpoint_next (ch : Nat) :
    endpointAddress ch + 8#64 + 16#64 = endpointAddress (ch + 1) + 8#64 := by
  unfold endpointAddress
  simp only [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
    show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

private theorem offset_next (ch : Nat) :
    BitVec.ofNat 64 (ch * 2 ^ 24) + 0x1000000#64 = BitVec.ofNat 64 ((ch + 1) * 2 ^ 24) := by
  rw [show (0x1000000#64 : Word) = BitVec.ofNat 64 (2 ^ 24) from rfl, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem store (s : MachineState) (p : Word) (lf ch : Nat) (mask : Word) (node : NodeC)
    (hp : StackValid p) (hc : ch < 20) (hpc : s.pc = 0x1250#64) (h : LoopRegs s p lf ch mask)
    (hSlot : SlotAt s (p + 24#64) node) :
    ∃ t, Steps keygenImage s 12 12 t ∧
      t.pc = (if ch + 1 = 20 then 0x1280#64 else 0x11ec#64) ∧
      LoopRegs t p lf (ch + 1) ((chainSlot node).2.2 <<< ch ||| mask) ∧ EndpointAt t ch node ∧
      RegsPreserved [.x9, .x10, .x11, .x12, .x19, .x20, .x21, .x23] s t ∧
      MemEqOutside [(0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + 1))] s t := by
  have hp0 : accessValid (p + 24#64) 8 = true := hp.word 3
  have hp1 : accessValid (p + 32#64) 8 = true := hp.word 4
  have hp2 : accessValid (p + 40#64) 8 = true := hp.word 5
  have he0 : endpointAddress ch + 8#64 + 0xfffffffffffffff8#64 = endpointAddress ch := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have he1 : accessValid (endpointAddress ch) 8 = true := by
    apply accessValid_of_nat <;>
      simp only [endpointAddress, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega
  have he2 : accessValid (endpointAddress ch + 8#64) 8 = true := by
    apply accessValid_of_nat <;>
      simp only [endpointAddress, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega
  have ho : writeEndpoint.res.obligs s := by
    simp [Result.obligs, writeEndpoint.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h.stack, h.endpoint, he0, he1, he2, hp0, hp1, hp2]
  let t := writeEndpoint.res.toState s
  have hReg : RegsPreserved [.x9, .x10, .x11, .x12, .x19, .x20, .x21, .x23] s t :=
    Base.SymState.regsPreserved (st := writeEndpoint.res.st) rfl s _
  obtain ⟨h0, h1, h2⟩ := hSlot
  rw [BitVec.add_assoc] at h1 h2
  have hCtr : t.getReg .x21 = BitVec.ofNat 64 (ch + 1) := by
    change s.getReg .x21 + 1#64 = _
    rw [h.counter, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hBits : t.getReg .x9 = ((chainSlot node).2.2 <<< ch ||| mask) := by
    change s.getMem (s.getReg .x2 + 40#64) <<< ((s.getReg .x21).toNat % 64) ||| s.getReg .x9 = _
    rw [h.stack, h.counter, h.bits, show p + 40#64 = p + (24#64 + 16#64) from rfl, h2,
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : ch < 64)]
  have hBranch : (BitVec.ofNat 64 (ch + 1) = (20#64 : Word)) ↔ ch + 1 = 20 := by
    constructor
    · intro he
      have he' := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega : ch + 1 < 2 ^ 64)] at he'
      exact he'
    · intro he
      rw [he]
  refine ⟨t, symRun_sound writeEndpoint codeAt_keygen_block_1250 s hpc ho, ?_, ?_, ?_, hReg, ?_⟩
  · have hPc : t.pc = (if t.getReg .x21 = s.getReg .x24 then 0x1280#64 else 0x11ec#64) := by
      simp [t, writeEndpoint.res, RegFile.get, E.eval, CmpOp.eval] <;> rfl
    simp only [hPc, hCtr, h.limit, hBranch]
  · refine ⟨h.stack, h.leaf, hBits, ?_, ?_, hCtr, h.base, ?_, h.limit, h.stride⟩
    · change s.getReg .x19 + 24#64 = _
      rw [h.seed, seed_next]
    · change s.getReg .x20 + s.getReg .x25 = _
      rw [h.offset, h.stride, offset_next]
    · change s.getReg .x23 + 16#64 = _
      rw [h.endpoint, endpoint_next]
  · have heNe : endpointAddress ch ≠ endpointAddress ch + 8#64 := by
      intro he
      have hEq : endpointAddress ch + (0 : Word) = endpointAddress ch + 8#64 :=
        (BitVec.add_zero _).trans he
      exact (by decide : (0 : Word) ≠ 8#64) (word_add_cancel_left hEq)
    change s.getMem (p + 32#64) = _ at h1
    refine ⟨?_, ?_⟩ <;>
      simp (config := {decide := true}) [EndpointAt, t, writeEndpoint.res, memEval, Addr.eval, E.eval,
        BinOp.eval, h.stack, h.endpoint, he0, heNe, h0, h1, chainSlot]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have hOut := hw (0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + 1)) (by simp)
    simp only [writeEndpoint.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [Addr.eval, E.eval, h.endpoint, he0] <;> intro he <;>
      simp only [he, endpointAddress, BitVec.toNat_add, BitVec.toNat_ofNat] at hOut <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint
