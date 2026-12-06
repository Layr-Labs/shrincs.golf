import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailTrim

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailDivide

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

abbrev clobbers : List Reg := [.x10, .x12, .x13, .x14, .x15, .x16, .x17]

/-- Execute one mixed-radix pop. The quotient stays in the limb buffer
    and the returned remainder is an ordinary, zero-extended word. -/
theorem pop (s : MachineState) (base : Nat) (countAddr : Word)
    (digits : List (BitVec 32)) (radix : Nat) (returnPC : Word)
    (hpc : s.pc = verify_pc_tail_pop) (hn : digits.length ≤ 44) (hr : 0 < radix) (hR : radix < 2 ^ 31)
    (hb : base + 4 * digits.length ≤ MEMORY_BYTES) (ha : base % 4 = 0)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 base) (h11 : s.getReg .x11 = countAddr)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 radix)
    (hret : s.getReg .x1 = returnPC) (hretAlign : returnPC &&& ~~~1#64 = returnPC)
    (hCount : s.getWord32 countAddr = BitVec.ofNat 32 digits.length)
    (hValid : accessValid countAddr 4 = true) (hAligned : countAddr.toNat % 4 = 0)
    (hSep : countAddr.toNat < base ∨ base + 4 * digits.length ≤ countAddr.toNat)
    (hDigits : LimbsAt s (base + 4 * digits.length) digits) :
    ∃ (steps cycles : Nat) (t : MachineState) (quot : List (BitVec 32)),
      steps ≤ cycles ∧ cycles ≤ 17 * digits.length + 9 * (digits.length - quot.length) + 19 ∧
      Steps verifyImage s steps cycles t ∧
      t.pc = returnPC ∧ t.getReg .x10 = BitVec.ofNat 64 (limbValue digits % radix) ∧
      limbValue quot = limbValue digits / radix ∧ quot.length ≤ digits.length ∧
      (digits ≠ [] → quot ≠ []) ∧ VerifyTailValue.Normalized quot ∧
      t.getWord32 countAddr = BitVec.ofNat 32 quot.length ∧
      LimbsAt t (base + 4 * quot.length) quot ∧ RegsPreserved clobbers s t ∧
      (∀ a : Word, a.toNat % 4 = 0 → a ≠ countAddr →
        (a.toNat < base ∨ base + 4 * digits.length ≤ a.toNat) →
        t.getWord32 a = s.getWord32 a) ∧
      (∀ a : Word, a ≠ alignToDword countAddr →
        (a.toNat < 8 * (base / 8) ∨ base + 4 * digits.length ≤ a.toNat) → t.getMem a = s.getMem a) := by
  let baseWord := BitVec.ofNat 64 base
  have hw : baseWord.toNat = base := by
    apply bv_ofNat_toNat_of_lt
    have hm : MEMORY_BYTES < 2 ^ 64 := by decide
    omega
  obtain ⟨u, hsu, huPc, huValue, huBase, huAddr, huRet, huLimbs, huCount, huRegs, huFrame, huMem⟩ :=
    VerifyTailPop.divide s baseWord countAddr digits radix hpc hn hr hR
      (by rw [hw]; exact hb) (by rw [hw]; exact ha) h10 h11 h12 hCount hValid hAligned
      (by rw [hw]; exact hSep) (by rw [hw]; exact hDigits)
  let result := divideLimbs radix 0 digits
  have hlen : result.2.length = digits.length := (divideLimbs_reconstruct radix hr digits 0 hr).2.1
  have huData : LimbsAt u (base + 4 * result.2.length) result.2 := by
    rw [hlen, ← hw]
    exact huLimbs
  have huCount' : u.getWord32 countAddr = BitVec.ofNat 32 result.2.length := by rw [hlen]; exact huCount
  obtain ⟨k, t, hk, hut, htPc, htRet, htCount, htData, htRegs, htFrame, htMem⟩ :=
    VerifyTailTrim.finish u base countAddr result.2 returnPC
      (by rw [hlen]; exact hn) (by rw [hlen]; exact hb) ha hAligned hValid
      (by rw [hlen]; exact hSep) huPc (huRet.trans hret) hretAlign huBase huAddr huCount' huData
  have hRem : u.getReg .x13 = BitVec.ofNat 64 (limbValue digits % radix) :=
    huValue.trans (congrArg (BitVec.ofNat 64) (divMod radix hr digits).1)
  have hval : limbValue (trim result.2) = limbValue digits / radix :=
    (trimValue _).trans (divMod radix hr digits).2
  refine ⟨_, _, t, trim result.2, by omega, by rw [hlen] at hk; omega, hsu.trans hut, htPc,
    htRet.trans hRem, hval, (VerifyTailValue.trim_length_le _).trans_eq hlen,
    ?_, VerifyTailValue.trim_normalized _, htCount, htData, ?_, ?_, ?_⟩
  · intro hn'
    apply VerifyTailValue.trim_nonempty
    intro he
    apply hn'
    apply List.eq_nil_of_length_eq_zero
    rw [← hlen, he]
    rfl
  · exact huRegs.trans htRegs
      (by intro r h; simp [VerifyTailPop.divideClobbers, clobbers] at h ⊢; tauto)
      (by intro r h; simp [VerifyTailTrimBlocks.clobbers, clobbers] at h ⊢; tauto)
  · intro a hA hne hOutside
    exact (htFrame a hA hne).trans (huFrame a hA (by rw [hw]; exact hOutside))
  · intro a hne hOutside
    exact (htMem a hne).trans (huMem a (by rw [hw]; exact hOutside))

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailDivide
