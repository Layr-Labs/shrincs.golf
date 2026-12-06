import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeReject
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSaltSlot

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open private slot_addr from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainLoop

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Run the wire decoder on every input. Successful returns establish
    the complete scratch representation expected by the verifier. -/
theorem decode (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    VerifyAssemble.DecodeRun msg pk raw 35328 := by
  intro s hpc hsp hret hSaved hl
  by_cases hv : (WireCodec.decodeSig raw).validTail = true
  · obtain ⟨a, b, u, hab, hb, hsu, huReady, huLoaded⟩ :=
      VerifyDecodeNodesEntry.run s msg pk raw hv hpc hsp hret hSaved hl
    have huAt : VerifyDecodeChainCert.At u 0 (VerifyDecodeChainLoop.nextPC 0) :=
      ⟨huReady.start.pc, huReady.start.mask, huReady.start.digit, huReady.start.highMask,
        huReady.start.bitIndex, huReady.start.index, huReady.start.shift, huReady.start.input,
        huReady.start.count, huReady.start.output, huReady.alignMask⟩
    obtain ⟨c, x, hc, hux, hxAt, hxChains, hxMem, hxRegs⟩ :=
      VerifyDecodeChainLoop.loop u msg pk raw 0 136 rfl huAt huLoaded huReady.digits hv
        (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    have hxSp := (hxRegs .x2 (by decide)).trans huReady.sp
    have hxLoaded := huLoaded.of_frame hxMem (by decide) (by decide) (by decide)
    obtain ⟨y, hxy, hyAt, hyMem, hyRegs⟩ :=
      VerifyDecodeMerkleLoop.setup x hxAt.pc_eq hxSp hxAt.highMask
        ((hxRegs .x18 (by decide)).trans huReady.saltSrc) hxAt.highAlignMask
    have hyLoaded := hxLoaded.of_mem hyMem
    have hyDigits (j : Nat) (hj : j < 173) : y.getByte (addr j) = BitVec.ofNat 8 (tail raw / 139 ^ j % 139) := by
      have hx := hxMem.getByte (by decide) (addr j) (by
        intro r hr
        have h := List.mem_singleton.mp hr
        subst r
        rw [VerifyDecodeDigits.addr_nat j (by omega)]
        exact .inr ((by decide : 0x2cc0 ≤ digits.toNat).trans (Nat.le_add_right _ _)))
      have hy : y.getByte (addr j) = u.getByte (addr j) := by
        simpa only [MachineState.getByte, MachineState.getMem, hyMem] using hx
      exact hy.trans (huReady.digits j hj)
    obtain ⟨d, z, hd, hyz, hzAt, hzMerkles, hzMem, hzRegs⟩ :=
      VerifyDecodeMerkleLoop.loop y msg pk raw 0 36 rfl hyAt hyLoaded hyDigits hv
        (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    have hzLoaded := hyLoaded.of_frame hzMem (by decide) (by decide) (by decide)
    have hzFrom (r : Reg) (h₁ : r ∉ VerifyDecodeMerkleCert.clobbers)
        (h₂ : r ∉ VerifyDecodeMerkleLoop.setupClobbers) (h₃ : r ∉ VerifyDecodeChainCert.clobbers) :
        z.getReg r = u.getReg r := (hzRegs r h₁).trans ((hyRegs r h₂).trans (hxRegs r h₃))
    obtain ⟨t, hzt, htPc, ht0, htSalt0, htSalt1, htSalt2, htRegs, htMem⟩ :=
      VerifyDecodeSaltSlot.run z msg pk raw hzAt.pc_eq
        ((hzFrom .x10 (by decide) (by decide) (by decide)).trans huReady.start.counterBase)
        hzAt.highMask ((hzFrom .x18 (by decide) (by decide) (by decide)).trans huReady.saltSrc)
        ((hzFrom .x8 (by decide) (by decide) (by decide)).trans huReady.lastDigit)
        ((hzFrom .x9 (by decide) (by decide) (by decide)).trans huReady.saltBit) hzLoaded hv
    have htSp := (htRegs .x2 (by decide)).trans ((hzFrom .x2 (by decide) (by decide) (by decide)).trans huReady.sp)
    have htNumeric (p : Word) (hp : 0x2f20 ≤ p.toNat) : t.getMem p = u.getMem p := by
      refine (htMem p ?_).trans ((hzMem p ?_).trans ((congrFun hyMem p).trans (hxMem p ?_)))
      all_goals
        intro r hr
        have he := List.mem_singleton.mp hr
        subst r
        exact .inr (le_trans (by decide) hp)
    have htRet := (htNumeric savedReturn (by decide)).trans huReady.returnSlot
    have htSaved := (htNumeric (VerifyStart.stack + 264#64) (by decide)).trans huReady.saved
    have htLoaded := hzLoaded.of_frame htMem (by decide) (by decide) (by decide)
    have htSlots : WireSlots.At t (sigParts (WireCodec.decodeSig raw)) := by
      refine ⟨?_, ?_, ⟨htSalt0, htSalt1, htSalt2⟩, ?_, ?_⟩
      · intro i
        have hi : i.val < 136 := i.isLt
        obtain ⟨h0, h1, h2⟩ := hxChains i hi
        have he (off : Nat) (hoff : off ≤ 16) :
            t.getMem (WireSlots.chainAddr i + BitVec.ofNat 64 off) =
              x.getMem (WireSlots.chainAddr i + BitVec.ofNat 64 off) := by
          refine (htMem _ ?_).trans ((hzMem _ ?_).trans (congrFun hyMem _))
          all_goals
            intro r hr
            have he := List.mem_singleton.mp hr
            subst r
            rw [slot_addr i off hoff]
            exact .inl (by simp only; omega)
        have he0 : t.getMem (WireSlots.chainAddr i) = x.getMem (WireSlots.chainAddr i) := by
          simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using he 0 (by decide)
        exact ⟨he0.trans h0, (he 8 (by decide)).trans h1, (he 16 (by decide)).trans h2⟩
      · intro i
        obtain ⟨h0, h1⟩ := hzMerkles i i.isLt
        have he (off : Nat) (hoff : off ≤ 8) :
            t.getMem (WireSlots.merkleAddr i + BitVec.ofNat 64 off) =
              z.getMem (WireSlots.merkleAddr i + BitVec.ofNat 64 off) := by
          apply htMem
          intro r hr
          have hr' := List.mem_singleton.mp hr
          subst r
          rw [VerifyDecodeMerkleCert.slot_addr i off hoff]
          exact .inr (by simp only; omega)
        have he0 : t.getMem (WireSlots.merkleAddr i) = z.getMem (WireSlots.merkleAddr i) := by
          simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using he 0 (by decide)
        exact ⟨he0.trans h0, (he 8 (by decide)).trans h1⟩
      · intro i
        exact ⟨(htNumeric _ (by fin_cases i <;> decide)).trans (huReady.quotients i).1,
          (htNumeric _ (by fin_cases i <;> decide)).trans (huReady.quotients i).2⟩
      · intro i
        unfold MachineState.getWord32
        rw [htNumeric _ (by fin_cases i <;> decide)]
        exact huReady.counters i
    obtain ⟨v, htv, hvPc, hvSp, hv0, hvMem⟩ := VerifyDecodeFrame.finish t htPc htSp htRet
    exact ⟨_, _, v, by omega, by omega,
      (((((hsu.trans hux).trans hxy).trans hyz).trans hzt).trans htv), hvPc, hvSp,
      (congrFun hvMem _).trans htSaved, htLoaded.of_mem hvMem,
      by rw [hv]; exact hv0.trans ht0, fun _ => htSlots.of_mem (fun p _ _ => congrFun hvMem p)⟩
  · have hinvalid : (WireCodec.decodeSig raw).validTail = false := Bool.eq_false_iff.mpr hv
    obtain ⟨a, b, t, ha, hb, hst, ht⟩ := VerifyDecodeReject.decode msg pk raw hinvalid s hpc hsp hret hSaved hl
    exact ⟨a, b, t, by omega, by omega, hst, ht⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRun
