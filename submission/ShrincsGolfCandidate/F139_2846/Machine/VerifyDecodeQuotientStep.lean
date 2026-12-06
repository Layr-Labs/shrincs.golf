import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientCall
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientGate

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail cap quotient)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def divisor (i : Nat) : Nat := (popRadices.take (45 + i)).prod

theorem divisor_zero : divisor 0 = 139 ^ 173 * 2 := by decide

private theorem divisor_next (i : Fin 5) : divisor (i.val + 1) = divisor i.val * highCap i := by
  fin_cases i <;> decide

private theorem digit_eq (raw : Bytes SIG_BYTES) (i : Fin 5) :
    tail raw / divisor i.val % highCap i = popDigit (tail raw) ⟨45 + i.val, by omega⟩ := by
  unfold divisor popDigit
  congr 1
  fin_cases i <;> rfl

private theorem low_word (lo hi : Word) (q : Nat) (hq : q = lo.toNat + 2 ^ 64 * hi.toNat) :
    lo = (BitVec.ofNat 128 q).extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq
  have hlo := lo.isLt
  have hhi := hi.isLt
  change lo.toNat = (q % 2 ^ 128 >>> 0) % 2 ^ 64
  rw [Nat.shiftRight_eq_div_pow, hq]
  omega

private theorem high_word (lo hi : Word) (q : Nat) (hq : q = lo.toNat + 2 ^ 64 * hi.toNat) :
    hi = (BitVec.ofNat 128 q).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  have hlo := lo.isLt
  have hhi := hi.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hq]
  omega

def ranges (i : Fin 5) : List (Nat × Nat) :=
  VerifyDecodePop.ranges ++ [((WireSlots.quotientAddr i).toNat, (WireSlots.quotientAddr i).toNat + 16)]

/-- Pop the upper bits, read the carried low bits, and advance or reject. -/
theorem one (s : MachineState) (words : List (BitVec 32)) (i : Fin 5)
    (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hs : VerifyDecodeQuotientCall.At s i.val) (hw : VerifyDecodePop.At s words)
    (hval : limbValue words = tail raw / divisor i.val) (hl : Loaded s msg pk raw) :
    let q := quotient raw i
    ∃ steps cycles t quot, steps ≤ cycles ∧ cycles ≤ 26 * words.length + 62 ∧
      Steps verifyImage s steps cycles t ∧
      t.pc = (if q < cap i then 0x15dc#64 else 0x1a24#64) ∧
      t.getReg .x10 = (if q < cap i then 1#64 else 0#64) ∧
      (q < cap i → VerifyDecodeQuotientCall.At t (i.val + 1)) ∧
      VerifyDecodePop.At t quot ∧ (words ≠ [] → quot ≠ []) ∧ VerifyTailValue.Normalized quot ∧
      limbValue quot = tail raw / divisor (i.val + 1) ∧ quot.length ≤ words.length ∧
      t.getMem (WireSlots.quotientAddr i) = (BitVec.ofNat 128 q).extractLsb' 0 64 ∧
      t.getMem (WireSlots.quotientAddr i + 8#64) = (BitVec.ofNat 128 q).extractLsb' 64 64 ∧
      MemEqOutside (ranges i) s t ∧ t.getReg .x8 = s.getReg .x8 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = 8589934584#64 := by
  let r := limbValue words % highCap i
  obtain ⟨u, hsu, huPc, huRet, hu0, hu1, hu2, hu23, huMem, huReg⟩ :=
    VerifyDecodeQuotientCall.call s i hs hl.data
  have huWords : VerifyDecodePop.At u words := by
    refine ⟨(huReg .x2 (by decide)).trans hw.stackReg, hw.size, ?_, ?_⟩
    · simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hw.countWord
    · intro j
      simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hw.wordsAt j
  obtain ⟨k, c, v, quot, hk, hc, huv, hvPc, hv0, hvVal, hvLen, hvNe, hvNorm, hvWords, hvReg, hvFrame⟩ :=
    VerifyDecodePop.run u words (highCap i) 0x15f8#64 huWords huPc (highCap_bounds i) huRet rfl hu0 hu1 hu2
  have huLoaded := hl.of_mem huMem
  have hvLoaded := huLoaded.of_frame hvFrame (by decide) (by decide) (by decide)
  have he (r : Reg) (h₁ : r ∉ VerifyTailDivide.clobbers)
      (h₂ : r ∉ VerifyDecodeQuotientCall.callClobbers) :
      v.getReg r = s.getReg r := (hvReg r h₁).trans (huReg r h₂)
  have hRead : VerifyDecodeQuotient.ReadAt v i := by
    refine ⟨hvPc, (he .x19 (by decide) (by decide)).trans hs.maskHi, ?_, ?_,
      (he .x27 (by decide) (by decide)).trans hs.maskLo⟩
    · rw [he .x24 (by decide) (by decide), hs.shift]
      fin_cases i <;> rfl
    · rw [he .x25 (by decide) (by decide), hs.wire]
      fin_cases i <;> rfl
  obtain ⟨j, w, hj, hvw, hwPc, hw12, hw11, hw19, hw24, hw25, hw27, hwMem, hwReg⟩ :=
    VerifyDecodeQuotient.read v i msg pk raw hRead hvLoaded
  have hwFrom (r : Reg) (h₁ : r ∉ VerifyDecodeQuotient.readClobbers)
      (h₂ : r ∉ VerifyTailDivide.clobbers) (h₃ : r ∉ VerifyDecodeQuotientCall.callClobbers) :
      w.getReg r = s.getReg r := (hwReg r h₁).trans (he r h₂ h₃)
  have h20 := hs.mask32
  have hr32 : r < 2 ^ 32 :=
    (Nat.mod_lt _ (highCap_bounds i).1).trans ((highCap_bounds i).2.trans (by decide))
  obtain ⟨m, t, hm, hwt, htPc, ht0, htLo, htHi, htFrame, htReg, ht21, ht22, ht24, ht25, ht26⟩ :=
    VerifyDecodeQuotientGate.run w i _ _ _ hwPc hw12 hw11 ((hwReg .x10 (by decide)).trans hv0)
      ((hwFrom .x20 (by decide) (by decide) (by decide)).trans h20)
      ((hwFrom .x22 (by decide) (by decide) (by decide)).trans hs.cap)
      (by rw [hwFrom .x26 (by decide) (by decide) (by decide), hs.output]; fin_cases i <;> rfl)
      (hvLoaded.of_mem hwMem).data
  have hbits : limbValue words % highCap i = popDigit (tail raw) ⟨45 + i.val, by omega⟩ := by
    rw [hval, digit_eq]
  have hWire : 8 * VerifyDecodeQuotient.wireOffset i = 20896 + 96 * i.val := by
    unfold VerifyDecodeQuotient.wireOffset
    omega
  have hWire' : 8 * (VerifyDecodeQuotient.wireOffset i + 8) = 20896 + 96 * i.val + 64 := by omega
  rw [hWire] at htLo htPc ht0
  rw [hWire'] at htHi htPc ht0
  rw [VerifyDecodeCodec.quotient_words raw i r hbits hr32] at htPc ht0
  have hFrame : MemEqOutside [(0x2f20, 0x2f70)] w t := by
    apply htFrame.mono
    intro a ha r hr
    have he := List.mem_singleton.mp hr
    subst r
    have hh := ha (0x2f20, 0x2f70) (by simp)
    have hw : 0x2f20 ≤ (WireSlots.quotientAddr i).toNat ∧
        (WireSlots.quotientAddr i).toNat + 16 ≤ 0x2f70 := by fin_cases i <;> decide
    rcases hh with hh | hh
    · exact .inl (lt_of_lt_of_le hh hw.1)
    · exact .inr (hw.2.trans hh)
  have hbetween : MemEqOutside VerifyDecodePop.ranges s w := fun a ha =>
    (congrFun hwMem a).trans ((hvFrame a ha).trans (congrFun huMem a))
  have htSp := (htReg .x2 (by decide)).trans
    ((hwFrom .x2 (by decide) (by decide) (by decide)).trans hs.sp)
  have htWords := hvWords.of_frame (t := t) htSp
    (show MemEqOutside [(0x2f20, 0x2f70)] v t from fun a ha =>
      (hFrame a ha).trans (congrFun hwMem a))
    (by decide) (by
      intro a ha _ r hr
      have hh := List.mem_singleton.mp hr
      subst r
      exact .inr (le_trans (by decide : 0x2f70 ≤ limbs.toNat) ha))
  refine ⟨7 + k + j + m, 7 + c + j + m, t, quot, by omega, by omega,
    ((hsu.trans huv).trans hvw).trans hwt, htPc, ht0, ?_, htWords, hvNe, hvNorm,
    by rw [hvVal, hval, Nat.div_div_eq_div_mul, divisor_next], hvLen, ?_, ?_,
    hbetween.append htFrame, ?_, ?_, ?_, (htReg .x19 (by decide)).trans hw19⟩
  · intro h
    refine ⟨htPc.trans (if_pos h), htSp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (htReg .x19 (by decide)).trans hw19, ?_⟩
    · rw [ht21, hwFrom .x21 (by decide) (by decide) (by decide), hs.high]
      fin_cases i <;> rfl
    · rw [ht22]
      fin_cases i <;> rfl
    · rw [htReg .x23 (by decide), hwReg .x23 (by decide), hvReg .x23 (by decide), hu23]
      fin_cases i <;> rfl
    · rw [ht24, hw24]
      fin_cases i <;> rfl
    · rw [ht25, hw25]
      fin_cases i <;> rfl
    · rw [ht26]
      fin_cases i <;> rfl
    · exact (htReg .x27 (by decide)).trans hw27
    · exact (htReg .x20 (by decide)).trans ((hwFrom .x20 (by decide) (by decide) (by decide)).trans h20)
  · exact htLo.trans (low_word _ _ _ (VerifyDecodeCodec.quotient_words raw i r hbits hr32).symm)
  · exact htHi.trans (high_word _ _ _ (VerifyDecodeCodec.quotient_words raw i r hbits hr32).symm)
  · exact (htReg .x8 (by decide)).trans (hwFrom .x8 (by decide) (by decide) (by decide))
  · exact (htReg .x9 (by decide)).trans (hwFrom .x9 (by decide) (by decide) (by decide))
  · exact (htReg .x18 (by decide)).trans (hwFrom .x18 (by decide) (by decide) (by decide))

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientStep
