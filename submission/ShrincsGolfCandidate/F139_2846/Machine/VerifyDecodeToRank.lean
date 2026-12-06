import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainderLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRankGate

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeToRank

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail rank)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

structure Ready (s : MachineState) (raw : Bytes SIG_BYTES) : Prop where
  pc : s.pc = 0x16f0#64
  rank : s.getReg .x11 = BitVec.ofNat 64 (rank raw)
  quotients : VerifyDecodeQuotientLoop.Stored s raw 5
  remainders : VerifyDecodeRemainderLoop.Stored s raw 4
  digits : ∀ j < 173, s.getByte (addr j) = BitVec.ofNat 8 (tail raw / 139 ^ j % 139)
  lastDigit : s.getReg .x8 = BitVec.ofNat 64 (tail raw / 139 ^ 172 % 139)
  saltBit : s.getReg .x9 = BitVec.ofNat 64 (tail raw / 139 ^ 173 % 2)
  saltSrc : s.getReg .x18 = 0xa60#64
  alignMask : s.getReg .x19 = 8589934584#64

private theorem remainder_preservesQuotient {s t : MachineState} {raw : Bytes SIG_BYTES}
    (hs : VerifyDecodeQuotientLoop.Stored s raw 5)
    (hf : MemEqOutside VerifyDecodeRemainder.ranges s t) :
    VerifyDecodeQuotientLoop.Stored t raw 5 := by
  intro i hi
  exact ⟨(hf _ (by fin_cases i <;> decide)).trans (hs i hi).1,
    (hf _ (by fin_cases i <;> decide)).trans (hs i hi).2⟩

private theorem digits_of_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hf : MemEqOutside (VerifyDecodePop.ranges ++ rs) s t)
    (hAlign : ∀ r ∈ rs, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hBound : ∀ r ∈ rs, r.2 ≤ digits.toNat)
    (i : Nat) (hi : i < 173) : t.getByte (addr i) = s.getByte (addr i) := by
  apply hf.getByte
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (by decide : ∀ p ∈ VerifyDecodePop.ranges, p.1 % 8 = 0 ∧ p.2 % 8 = 0) r hr
    · exact hAlign r hr
  · intro r hr
    rw [VerifyDecodeDigits.addr_nat i (by omega)]
    rcases List.mem_append.mp hr with hr | hr
    · simp only [VerifyDecodePop.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hd : digits.toNat = stack.toNat + 11 := by decide
      have hl : limbs.toNat = stack.toNat + 184 := by decide
      rcases hr with rfl | rfl
      · exact .inr (by simp only; omega)
      · exact .inl (by simp only; omega)
    · exact .inr ((hBound r hr).trans (Nat.le_add_right _ _))

/-- Execute all malformed-tail checks and expose the stored fields for
    the counter reconstruction and node unpacking blocks. -/
theorem run (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hpc : s.pc = verify_pc_unpack_signature) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hret : s.getReg .x1 = 0x1050#64)
    (hSaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (hl : Loaded s msg pk raw) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 26614 ∧ Steps verifyImage s steps cycles t ∧
      t.getReg .x2 = stack ∧ t.getMem savedReturn = 0x1050#64 ∧
      t.getMem (VerifyStart.stack + 264#64) = 0x1008#64 ∧ Loaded t msg pk raw ∧
      (if (WireCodec.decodeSig raw).validTail then Ready t raw
       else t.pc = 0x1a24#64 ∧ t.getReg .x10 = 0#64) := by
  have htSize : tail raw < 2 ^ 1392 := (WireLayout.unpackRegions raw).tail.isLt
  obtain ⟨a, b, u, words, hab, hb, hsu, huWords, huRet, huSaved, huLoaded⟩ :=
    VerifyDecodePrefix.batches s msg pk raw hpc hsp hret hSaved hl
  obtain ⟨a', b', v, quot, hab', hb', huv, hvPc, hvWords, hvSize, hvNe, hvNorm, hvVal, hv0,
    hv18, hv19, hv20, hv8, hvDigits, hvMem⟩ :=
    VerifyDecodePrefix.finish u (tail raw) words htSize huWords
  obtain ⟨w, hvw, hwAt, hw9, hwMem, hwRegs⟩ :=
    VerifyDecodeQuotientCall.setup v hvPc hvWords.stackReg hv18 hv19 hv20
  have hvLoaded := huLoaded.of_frame hvMem (by decide) (by decide) (by decide)
  have hwLoaded := hvLoaded.of_mem hwMem
  have hwWords : VerifyDecodePop.At w quot := by
    refine ⟨hwAt.sp, hvWords.size, ?_, ?_⟩
    · simpa only [MachineState.getWord32, MachineState.getMem, hwMem] using hvWords.countWord
    · intro j
      simpa only [MachineState.getWord32, MachineState.getMem, hwMem] using hvWords.wordsAt j
  have hwVal : limbValue quot = tail raw / VerifyDecodeQuotientStep.divisor 0 := by
    rw [hvVal, Nat.div_div_eq_div_mul, VerifyDecodeQuotientStep.divisor_zero]
  have hwRet : w.getMem savedReturn = 0x1050#64 :=
    (congrFun hwMem _).trans ((hvMem _ (by decide)).trans huRet)
  have hwSaved : w.getMem (VerifyStart.stack + 264#64) = 0x1008#64 :=
    (congrFun hwMem _).trans ((hvMem _ (by decide)).trans huSaved)
  obtain ⟨c, d, x, hcd, hd, hwx, hxMem, hxSp, hx8, hx9, hx18, hx19, hxPath⟩ :=
    VerifyDecodeQuotientLoop.loop w quot 0 5 rfl msg pk raw hwAt hwWords hvSize hvNe hvNorm hwVal hwLoaded
      (fun _ hj => (Nat.not_lt_zero _ hj).elim) (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  have hStart := ((hsu.trans huv).trans hvw).trans hwx
  have hxRet := (hxMem savedReturn (by decide)).trans hwRet
  have hxSaved := (hxMem (VerifyStart.stack + 264#64) (by decide)).trans hwSaved
  have hxLoaded := hwLoaded.of_frame hxMem (by decide) (by decide) (by decide)
  by_cases hp : VerifyDecodeQuotientLoop.Pass raw
  · rw [if_pos hp] at hxPath
    obtain ⟨hxPc, hxStore, ws, hws, hwsSize, hwsNe, hwsNorm, hwsVal⟩ := hxPath
    obtain ⟨y, hxy, hyAt, hyMem, hyRegs⟩ := VerifyDecodeRemainder.setup x hxPc
    have hyWords : VerifyDecodePop.At y ws := by
      refine ⟨(hyRegs .x2 (by decide)).trans hws.stackReg, hws.size, ?_, ?_⟩
      · simpa only [MachineState.getWord32, MachineState.getMem, hyMem] using hws.countWord
      · intro j
        simpa only [MachineState.getWord32, MachineState.getMem, hyMem] using hws.wordsAt j
    have hyLoaded := hxLoaded.of_mem hyMem
    have hyStore : VerifyDecodeQuotientLoop.Stored y raw 5 := fun i hi => by
      simpa only [MachineState.getMem, hyMem] using hxStore i hi
    obtain ⟨e, f, z, last, hef, hf, hyz, hzPc, hzWords, hzSize, hzNe, hzNorm, hzRank,
      hzStore, hzMem, hz8, hz9, hz18, hz19⟩ :=
      VerifyDecodeRemainderLoop.loop y ws 0 4 rfl msg pk raw hyAt hyWords hwsSize hwsNe hwsNorm
        hwsVal hyLoaded (fun _ hj => (Nat.not_lt_zero _ hj).elim)
    obtain ⟨k, t, hk, hzt, htPc, htSp, ht0, htMem, htReg, htRank⟩ :=
      VerifyDecodeRankGate.run z last hzPc hzWords.stackReg hzWords.size hzNe hzNorm hzWords.countWord hzWords.wordsAt
    have htLoaded := (hyLoaded.of_frame hzMem (by decide) (by decide) (by decide)).of_mem htMem
    have htFrom (a : Word) (ha : ∀ r ∈ VerifyDecodeRemainder.ranges, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
        t.getMem a = x.getMem a :=
      (congrFun htMem a).trans ((hzMem a ha).trans (congrFun hyMem a))
    refine ⟨_, _, t, by omega, by omega, ((hStart.trans hxy).trans hyz).trans hzt, htSp,
      (htFrom _ (by decide)).trans hxRet, (htFrom _ (by decide)).trans hxSaved, htLoaded, ?_⟩
    by_cases hr : rank raw < Simplex.simplexCard
    · have hvalid := (VerifyDecodeCodec.valid raw).mpr ⟨hr, hp⟩
      have htQ := remainder_preservesQuotient hyStore hzMem
      have htDigits (j : Nat) (hj : j < 173) : t.getByte (addr j) = BitVec.ofNat 8 (tail raw / 139 ^ j % 139) := by
        calc
          _ = z.getByte (addr j) := by simp only [MachineState.getByte, MachineState.getMem, htMem]
          _ = y.getByte (addr j) := digits_of_frame hzMem (by decide) (by decide) j hj
          _ = x.getByte (addr j) := by simp only [MachineState.getByte, MachineState.getMem, hyMem]
          _ = w.getByte (addr j) := digits_of_frame hxMem (by decide) (by decide) j hj
          _ = v.getByte (addr j) := by simp only [MachineState.getByte, MachineState.getMem, hwMem]
          _ = _ := hvDigits j hj
      rw [hvalid]
      refine ⟨by simpa only [hzRank, if_pos hr] using htPc, by simpa only [hzRank] using htRank (hzRank.symm ▸ hr),
        fun i hi => by simpa only [MachineState.getMem, htMem] using htQ i hi,
        fun i hi => by simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hzStore i hi,
        htDigits, ?_, ?_, ?_, ?_⟩
      · exact (htReg .x8 (by decide)).trans (hz8.trans ((hyRegs .x8 (by decide)).trans (hx8.trans ((hwRegs .x8 (by decide)).trans hv8))))
      · exact (htReg .x9 (by decide)).trans (hz9.trans ((hyRegs .x9 (by decide)).trans (hx9.trans (hw9.trans hv0))))
      · exact (htReg .x18 (by decide)).trans (hz18.trans ((hyRegs .x18 (by decide)).trans (hx18.trans ((hwRegs .x18 (by decide)).trans hv18))))
      · exact (htReg .x19 (by decide)).trans (hz19.trans ((hyRegs .x19 (by decide)).trans hx19))
    · have hv : (WireCodec.decodeSig raw).validTail = false :=
        Bool.eq_false_iff.mpr (fun h => hr ((VerifyDecodeCodec.valid raw).mp h).1)
      rw [hv]
      exact ⟨by simpa only [hzRank, if_neg hr] using htPc, ht0⟩
  · have hv : (WireCodec.decodeSig raw).validTail = false :=
      Bool.eq_false_iff.mpr (fun h => hp ((VerifyDecodeCodec.valid raw).mp h).2)
    rw [if_neg hp] at hxPath
    rw [hv]
    exact ⟨_, _, x, by omega, by omega, hStart, hxSp, hxRet, hxSaved, hxLoaded, hxPath⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeToRank
