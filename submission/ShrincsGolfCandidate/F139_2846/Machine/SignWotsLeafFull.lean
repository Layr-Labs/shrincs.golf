import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafSigned
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFull

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafSigned (slotRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (LoopRegs last)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint (EndpointAt)

open private chain_frame call_frame frame_subset store from ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop
open private addEndpoint from ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev stepClobbers := SignWotsLeafLoop.clobbers
abbrev writesSlot (sig : Word) (ch : Nat) := sig + BitVec.ofNat 64 (24 * ch)
abbrev frame (p sig : Word) (ch : Nat) :=
  SignWotsLeafLoop.frame p ch 1 ++ slotRange (writesSlot sig ch)

structure StepPost (s t : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch : Nat)
    (tree mask : Word) (nodes : NodeC × NodeC) (c : ExecCost) : Prop where
  pc : t.pc = (if ch + 1 = htL l then 0x2068#64 else 0x1f50#64)
  loop : LoopRegs t p l lf (ch + 1) tree (addEndpoint nodes.2 ch mask) digits
  sigBase : t.getMem (p + 24#64) = sig
  slot : SlotAt t (writesSlot sig ch) nodes.1
  endpoint : EndpointAt t ch nodes.2
  regs : RegsPreserved stepClobbers s t
  mem : MemEqOutside (frame p sig ch) s t
  cycles : c.cycles ≤ 135 + 173 * last l
  blocks : c.blocks = last l
  calls : c.calls = last l

/-- Full signing saves the prefix, continues its chain to the endpoint, and
    stores the endpoint for the WOTS leaf compression. -/
theorem step (s : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch d : Nat)
    (tree mask : Word) (node : NodeC) (hp : StackValid p) (hlo : 0x1320 + 8 ≤ p.toNat)
    (hlf : lf < 4096) (hc : ch < htL l) (hpc : s.pc = 0x1f50#64)
    (h : LoopRegs s p l lf ch tree mask digits) (hs : SlotAt s (seedSlot p ch) node)
    (hSigBase : s.getMem (p + 24#64) = sig)
    (hDigits : digits ≠ 0#64) (hAccess : accessValid (digits + BitVec.ofNat 64 ch) 1 = true)
    (hByte : s.getByte (digits + BitVec.ofNat 64 ch) = BitVec.ofNat 8 d) (hd : d ≤ last l)
    (hSig : SlotValid (writesSlot sig ch)) (hSigLo : 0x1320 ≤ (writesSlot sig ch).toNat)
    (hSigHi : (writesSlot sig ch).toNat + 24 ≤ p.toNat - 8) :
    let split := last l - d
    SimRun signImage s (do
      let x ← VerifyHtIdeal.chain l lf ch tree 0 node split
      let y ← VerifyHtIdeal.chain l lf ch tree split x d
      return (x, y))
      (126 + 35 * last l)
      (fun t nodes c => StepPost s t p digits sig l lf ch tree mask nodes c) := by
  let split := last l - d
  let dst := writesSlot sig ch
  have hDstLo : 0x1320 ≤ dst.toNat := hSigLo
  have hDstHi : dst.toNat + 24 ≤ p.toNat - 8 := hSigHi
  have hLen := htL_le_23 l
  have hStop : last l ≤ 69 := by fin_cases l <;> decide
  have hp0 := slotted p hp 32 (by decide) (by decide)
  have hp1 := slotted p hp 56 (by decide) (by decide)
  have ⟨hv, hvLo, hvSep⟩ := chainSaved p hp hlo
  have hChainLen : last l - split = d := by dsimp [split]; omega
  obtain ⟨u, hsu, huPc, huRa, huSplit, huHdr, huOffset, huArgs, huReg, huMem⟩ :=
    SignWotsLeafSigned.first s p digits l lf ch (last l) d tree node hp hlf (by omega) hpc
      h.stack h.counter h.base h.lastReg h.treeWord h.stride h.digits hDigits hAccess hByte hd hStop hs
  have hStart := SignChain.wots u (source p) (target p) p l lf ch tree 0 split node hp0 hp1
    hv hvLo (.inl hvSep) (Nat.zero_le _) (by omega) huPc huArgs
  simp only [Nat.sub_zero] at hStart
  have hAfter := hStart.bind_accumulate (ideal₂ := fun x =>
    (fun y => (x, y)) <$> VerifyHtIdeal.chain l lf ch tree split x d) (m₂ := 72 + 35 * d)
    (P := fun t nodes c => StepPost s t p digits sig l lf ch tree mask nodes ((ExecCost.mk 26 29 0 0).add c)) (by
    intro v x c hV _
    obtain ⟨hvPost, hvTime, hvBlocks, hvCalls⟩ := hV
    have hvPc : v.pc = 0x1fb8#64 := by rw [hvPost.pc, huRa]; rfl
    have hvRegs : RegsPreserved stepClobbers s v :=
      huReg.trans hvPost.regs (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x)
    have hvMem := (call_frame p ch huMem).trans (chain_frame p ch hp hvPost.mem)
    have hpMax := hp.2.2
    have hpLo := hp.1
    have hSigNat : (p + 24#64).toNat = p.toNat + 24 :=
      SignWotsSeedLoop.address_toNat p 24 (by omega)
    have hpOff (a : Word) (ha : p.toNat + 24 ≤ a.toNat) :
        ∀ r ∈ slotRange dst, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right
      change dst.toNat + 24 ≤ a.toNat
      omega
    have hSigKeep : ∀ r ∈ SignWotsLeafLoop.frame p ch 1,
        (p + 24#64).toNat < r.1 ∨ r.2 ≤ (p + 24#64).toNat := by
      intro r hr
      rw [hSigNat]
      simp only [SignWotsLeafLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
    have hvSig : v.getMem (p + 24#64) = sig := (hvMem _ hSigKeep).trans hSigBase
    have hvDigits : v.getReg .x22 = digits :=
      (hvPost.regs .x22 (by decide)).trans ((huReg .x22 (by decide)).trans h.digits)
    have hvFull : v.getReg .x19 = 0#64 :=
      (hvPost.regs .x19 (by decide)).trans ((huReg .x19 (by decide)).trans h.full)
    have hvOffset : v.getReg .x21 = BitVec.ofNat 64 (24 * ch) :=
      (hvPost.regs .x21 (by decide)).trans huOffset
    obtain ⟨w, hvw, hwPc, hwSlot, hwReg, hwMem⟩ := SignWotsLeafSigned.store v p sig ch x false hp hSig hvPc
      ((hvRegs .x2 (by decide)).trans h.stack)
      (by rw [hvDigits]; exact hDigits) hvSig hvOffset (by simp [hvFull]) hvPost.slot
    have hwNode : SlotAt w (target p) x := by
      apply SignWotsSeedLoop.slotAt_of_mem _ hvPost.slot
      intro i
      have hi := i.isLt
      apply hwMem
      intro r hr
      apply hpOff _ _ r hr
      rw [BitVec.add_assoc, bv_ofNat_add, SignWotsSeedLoop.address_toNat p _ (by omega)]
      omega
    have hwRegs : RegsPreserved stepClobbers s w :=
      hvRegs.trans hwReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    obtain ⟨y, hwy, hyPc, hyRa, hyArgs, hyReg, hyMem⟩ := SignWotsLeafSigned.second w p
      (w0WotsStep l.val lf ch 0) tree split (last l) x hp (by simpa using hwPc)
      ((hwRegs .x2 (by decide)).trans h.stack)
      ((hwReg .x27 (by decide)).trans ((hvPost.regs .x27 (by decide)).trans huHdr))
      ((hwRegs .x8 (by decide)).trans h.treeWord) ((hwRegs .x23 (by decide)).trans h.lastReg)
      ((hwReg .x26 (by decide)).trans ((hvPost.regs .x26 (by decide)).trans huSplit))
      ((hwRegs .x25 (by decide)).trans h.stride) hwNode
    have hEnd := SignChain.wots y (source p) (target p) p l lf ch tree split (last l) x hp0 hp1
      hv hvLo (.inl hvSep) (Nat.sub_le ..) (by omega) hyPc hyArgs
    rw [hChainLen] at hEnd
    have hEnd' := hEnd.then_steps_var (M := 19)
      (Q := fun t e b => StepPost s t p digits sig l lf ch tree mask (x, e)
        ((ExecCost.mk 26 29 0 0).add (c.add ((ExecCost.mk 25 25 0 0).add b)))) (by
      rintro z e b ⟨hzPost, hzTime, hzBlocks, hzCalls⟩ _
      have hzPc : z.pc = 0x201c#64 := by rw [hzPost.pc, hyRa]; rfl
      have hzRegs : RegsPreserved stepClobbers s z :=
        (hwRegs.trans hyReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans
          hzPost.regs (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
      have hzCore : LoopRegs z p l lf ch tree mask digits :=
        ⟨(hzRegs .x2 (by decide)).trans h.stack, (hzRegs .x8 (by decide)).trans h.treeWord,
          (hzRegs .x9 (by decide)).trans h.lenReg,
          (hzPost.regs .x18 (by decide)).trans ((hyReg .x18 (by decide)).trans ((hwReg .x18 (by decide)).trans
            ((hvPost.regs .x18 (by decide)).trans ((huReg .x18 (by decide)).trans h.counter)))),
          (hzPost.regs .x19 (by decide)).trans ((hyReg .x19 (by decide)).trans
            ((hwReg .x19 (by decide)).trans hvFull)),
          (hzRegs .x20 (by decide)).trans h.base,
          (hzPost.regs .x22 (by decide)).trans ((hyReg .x22 (by decide)).trans
            ((hwReg .x22 (by decide)).trans hvDigits)),
          (hzRegs .x23 (by decide)).trans h.lastReg,
          (hzPost.regs .x24 (by decide)).trans ((hyReg .x24 (by decide)).trans ((hwReg .x24 (by decide)).trans
            ((hvPost.regs .x24 (by decide)).trans ((huReg .x24 (by decide)).trans h.bits)))),
          (hzRegs .x25 (by decide)).trans h.stride⟩
      obtain ⟨t, hzt, htPc, htCore, htOut, htReg, htMem⟩ := store z p l lf ch tree mask e hp hc hzPc hzCore hzPost.slot
      have htFrame := ((call_frame p ch hyMem).trans (chain_frame p ch hp hzPost.mem)).trans
        (frame_subset p ch 1 htMem (by
          intro r hr
          rcases List.mem_singleton.mp hr with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)))))
      have htSig : t.getMem (p + 24#64) = sig :=
        (htFrame _ hSigKeep).trans ((hwMem _ (hpOff _ (by rw [hSigNat]))).trans hvSig)
      have htSlot : SlotAt t dst x := by
        apply SignWotsSeedLoop.slotAt_of_mem _ hwSlot
        intro j
        have hj := j.isLt
        apply htFrame
        rw [SignWotsSeedLoop.address_toNat dst _ (by omega)]
        intro r hr
        simp only [SignWotsLeafLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
      refine ⟨19, 19, t, le_rfl, hzt, htPc, htCore, htSig, htSlot, htOut,
        hzRegs.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x), ?_, ?_, ?_, ?_⟩
      · intro a ha
        have hFrame : ∀ r ∈ SignWotsLeafLoop.frame p ch 1, a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
          fun r hr => ha r (List.mem_append_left _ hr)
        exact (htFrame a hFrame).trans (((hvMem.append hwMem) a ha))
      · change 29 + (c.cycles + (25 + (b.cycles + 19))) ≤ 135 + 173 * last l
        dsimp [split] at hvTime
        omega
      · change 0 + (c.blocks + (0 + (b.blocks + 0))) = last l
        dsimp [split] at hvBlocks
        omega
      · change 0 + (c.calls + (0 + (b.calls + 0))) = last l
        dsimp [split] at hvCalls
        omega)
    refine ((SimRun.steps_then (hvw.trans hwy) hEnd').map (fun y => (x, y))).conseq
      (m₂ := 72 + 35 * d) (by omega) ?_
    rintro t ns b ⟨_, ⟨_, ht, _, rfl⟩, rfl⟩ _
    exact ht)
  dsimp only
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hAfter
  refine (SimRun.steps_then hsu hAfter).conseq (m₂ := 126 + 35 * last l) (by dsimp [split]; omega) ?_
  rintro t ns c ⟨_, ht, _, rfl⟩ _
  exact ht

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFull
