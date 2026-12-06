import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailPop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

set_option maxRecDepth 8000

abbrev divideClobbers : List Reg := [.x12, .x13, .x14, .x15, .x16, .x17]

private def initCode := verify_block_288c.take 1
private def prepCode := (verify_block_288c.drop 2).take 4

shrincs_block zeroCarry := symRun {} initCode 0x288c#64 2
shrincs_block prepare := symRun {} prepCode 0x2894#64 5

private theorem codeAtInit : CodeAt verifyImage 0x288c#64 initCode :=
  verify_codeAt_slice 1571 1 (by rw [verifyCode_length]; decide)

private theorem codeAtPrep : CodeAt verifyImage 0x2894#64 prepCode :=
  verify_codeAt_slice 1573 4 (by rw [verifyCode_length]; decide)

private theorem readCount (s : MachineState) (p : Word) (hp : s.getReg .x11 = p)
    (hv : accessValid p 4 = true) (hpc : s.pc = 0x2890#64) :
    Steps verifyImage s 1 1 ((s.setReg .x14 ((s.getWord32 p).zeroExtend 64)).setPC 0x2894#64) := by
  have hf : fetch verifyImage s = some (.base (.LWU .x14 .x11 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_288c 1 _ rfl s hpc).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.LWU .x14 .x11 0#12)) =
    some (.load .wu .x14 .x11 0#64) from rfl)]
  simp [Micro.exec, LoadKind.read, LoadKind.width, hp, hv, hpc]

private theorem entered (s : MachineState) (limbs counter : Word) (n radix : Nat)
    (hpc : s.pc = verify_pc_tail_pop) (hn : n ≤ 44) (hr : radix < 2 ^ 31)
    (h10 : s.getReg .x10 = limbs) (h11 : s.getReg .x11 = counter)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 radix)
    (hCount : s.getWord32 counter = BitVec.ofNat 32 n)
    (hValid : accessValid counter 4 = true) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = 0x28a4#64 ∧
      t.getReg .x15 = limbs + BitVec.ofNat 64 (4 * n) ∧ t.getReg .x14 = BitVec.ofNat 64 n ∧
      t.getReg .x12 = BitVec.ofNat 64 radix ∧ t.getReg .x13 = 0#64 ∧ t.mem = s.mem ∧
      RegsPreserved [.x12, .x13, .x14, .x15] s t := by
  let u := zeroCarry.res.toState s
  have hZero : zeroCarry.res.obligs s := by simp [Result.obligs, zeroCarry.res, Oblig.all]
  have hsu := symRun_sound zeroCarry codeAtInit s hpc hZero
  have hUC : u.getWord32 counter = BitVec.ofNat 32 n := hCount
  let v := (u.setReg .x14 ((u.getWord32 counter).zeroExtend 64)).setPC 0x2894#64
  have huv := readCount u counter h11 hValid rfl
  have hVN : v.getReg .x14 = BitVec.ofNat 64 n := by
    change (u.getWord32 counter).zeroExtend 64 = _
    rw [hUC]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  let t := prepare.res.toState v
  have hPrep : prepare.res.obligs v := by simp [Result.obligs, prepare.res, Oblig.all]
  have hvt := symRun_sound prepare codeAtPrep v rfl hPrep
  refine ⟨t, (hsu.trans huv).trans hvt, rfl, ?_, hVN, ?_, rfl, rfl, ?_⟩
  · change (v.getReg .x14 <<< 2) + s.getReg .x10 = _
    rw [hVN, h10, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_ofNat_toNat n 2 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  · change ((s.getReg .x12 <<< 32) >>> 32) = _
    rw [h12, bv_shl_shr_eq_zext (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (by omega : radix < 2 ^ 64), Nat.mod_eq_of_lt (by omega : radix < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (by omega)
  · intro r hr
    have hu : u.getReg r = s.getReg r := SymState.regsPreserved (st := zeroCarry.res.st) (clob := [.x12, .x13, .x14, .x15]) rfl s _ r hr
    have hv : v.getReg r = u.getReg r := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
      intro he
      simp [he] at hr
    have ht : t.getReg r = v.getReg r := SymState.regsPreserved (st := prepare.res.st) (clob := [.x12, .x13, .x14, .x15]) rfl v _ r hr
    exact ht.trans (hv.trans hu)

/-- Run the division part of the tail pop routine. The quotient occupies the
    same limb slots and the remainder is in the carry register at the trimming loop. -/
theorem divide (s : MachineState) (base countAddr : Word) (digits : List (BitVec 32)) (radix : Nat)
    (hpc : s.pc = verify_pc_tail_pop) (hn : digits.length ≤ 44) (hr : 0 < radix) (hR : radix < 2 ^ 31)
    (hp : base.toNat + 4 * digits.length ≤ MEMORY_BYTES) (ha : base.toNat % 4 = 0)
    (h10 : s.getReg .x10 = base) (h11 : s.getReg .x11 = countAddr)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 radix) (hCount : s.getWord32 countAddr = BitVec.ofNat 32 digits.length)
    (hValid : accessValid countAddr 4 = true) (hAligned : countAddr.toNat % 4 = 0)
    (hSep : countAddr.toNat < base.toNat ∨ base.toNat + 4 * digits.length ≤ countAddr.toNat)
    (hDigits : LimbsAt s (base.toNat + 4 * digits.length) digits) :
    let ans := TailLimbs.divideLimbs radix 0 digits
    ∃ t, Steps verifyImage s (11 * digits.length + 8) (17 * digits.length + 8) t ∧
      t.pc = 0x28d0#64 ∧ t.getReg .x13 = BitVec.ofNat 64 ans.1 ∧
      t.getReg .x10 = base ∧ t.getReg .x11 = countAddr ∧ t.getReg .x1 = s.getReg .x1 ∧
      LimbsAt t (base.toNat + 4 * digits.length) ans.2 ∧
      t.getWord32 countAddr = BitVec.ofNat 32 digits.length ∧
      RegsPreserved divideClobbers s t ∧
      (∀ a : Word, a.toNat % 4 = 0 → (a.toNat < base.toNat ∨ base.toNat + 4 * digits.length ≤ a.toNat) →
        t.getWord32 a = s.getWord32 a) ∧
      (∀ a : Word, (a.toNat < 8 * (base.toNat / 8) ∨ base.toNat + 4 * digits.length ≤ a.toNat) →
        t.getMem a = s.getMem a) := by
  obtain ⟨u, hsu, huPc, huPast, huN, huRad, huCarry, huMem, hReg⟩ :=
    entered s base countAddr digits.length radix hpc hn hR h10 h11 h12 hCount hValid
  have hArg : base = BitVec.ofNat 64 base.toNat := by simp
  rw [hArg, bv_ofNat_add] at huPast
  have huDigits : LimbsAt u (base.toNat + 4 * digits.length) digits := by
    intro i
    simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hDigits i
  obtain ⟨t, hut, htPc, htCarry, _, htDigits, htRegs, htFrame, htMemFrame⟩ := loop digits u _
    radix 0 hn hr hR hr (by omega) hp (by omega) huPc huPast huN huRad huCarry huDigits
  have hFrame (a : Word) (hA : a.toNat % 4 = 0)
      (hOut : a.toNat < base.toNat ∨ base.toNat + 4 * digits.length ≤ a.toNat) :
      t.getWord32 a = s.getWord32 a := by
    rw [htFrame a hA (by omega)]
    simp only [MachineState.getWord32, MachineState.getMem, huMem]
  refine ⟨t, (hsu.trans hut).of_eq (by omega) (by omega), htPc, htCarry,
    (htRegs _ (by decide)).trans ((hReg _ (by decide)).trans h10),
    (htRegs _ (by decide)).trans ((hReg _ (by decide)).trans h11),
    (htRegs _ (by decide)).trans (hReg _ (by decide)), htDigits,
    (hFrame countAddr hAligned hSep).trans hCount, ?_, hFrame, ?_⟩
  · exact hReg.trans htRegs
      (by intro r h; simp [divideClobbers] at h ⊢; tauto)
      (by intro r h; simp [VerifyTailLoop.loopClobbers, divideClobbers] at h ⊢; tauto)
  · intro a hOutside
    rw [htMemFrame a (by omega)]
    simp only [MachineState.getMem, huMem]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailPop
