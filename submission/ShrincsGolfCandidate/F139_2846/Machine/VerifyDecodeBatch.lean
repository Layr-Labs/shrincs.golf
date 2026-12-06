import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadTop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

set_option maxRecDepth 8000

private def frameState : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block batchCall := symRunAux {} verify_block_1520 0x1520#64 6 frameState
shrincs_block digitSetup := symRun {} verify_block_1534 0x1534#64 4
private def beforeStore := verify_block_1540.take 3
private def afterStore := verify_block_1540.drop 4
shrincs_block digitArithmetic := symRun {} beforeStore 0x1540#64 4
shrincs_block digitAdvance := symRun {} afterStore 0x1550#64 5
shrincs_block batchNext := symRun {} verify_block_1560 0x1560#64 4

private theorem frame_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc) (hsp : s.getReg .x2 = stack) :
    frameState.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem beforeStore_at : CodeAt verifyImage 0x1540#64 beforeStore :=
  verify_codeAt_slice 336 3 (by rw [verifyCode_length]; decide)

private theorem afterStore_at : CodeAt verifyImage 0x1550#64 afterStore :=
  verify_codeAt_slice 340 4 (by rw [verifyCode_length]; decide)

private theorem digitQuotient (b : Nat) (hb : b < 139 ^ 4) :
    BinOp.eval (.w .divu) (BitVec.ofNat 64 b) 139#64 = BitVec.ofNat 64 (b / 139) := by
  let w := (BitVec.ofNat 64 b).truncate 32 / 139#32
  have hw : w.toNat = b / 139 := by
    simp only [w, BitVec.toNat_udiv, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  have hmsb : w.msb = false := by
    rw [BitVec.msb_eq_decide, hw]
    exact decide_eq_false (by omega)
  change w.signExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hw,
    bv_ofNat_toNat_of_lt (by omega : b / 139 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

abbrev digitClobbers : List Reg := [.x10, .x11, .x12, .x13, .x14]

/-- Peel one byte from a returned group of base-139 digits. -/
theorem digit (s : MachineState) (p : Word) (b n : Nat)
    (hb : b < 139 ^ 4) (hn : 0 < n ∧ n ≤ 4) (hv : accessValid p 1 = true)
    (hpc : s.pc = 0x1540#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 b)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 n) (h12 : s.getReg .x12 = p)
    (h22 : s.getReg .x22 = 139#64) :
    ∃ t, Steps verifyImage s 8 14 t ∧ t.pc = (if n = 1 then 0x1560#64 else 0x1540#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (b / 139) ∧ t.getReg .x11 = BitVec.ofNat 64 (n - 1) ∧
      t.getReg .x12 = p + 1#64 ∧ t.mem = (s.setByte p (BitVec.ofNat 8 (b % 139))).mem ∧
      RegsPreserved digitClobbers s t := by
  let u := digitArithmetic.res.toState s
  have hsu := symRun_sound digitArithmetic beforeStore_at s hpc (by simp [digitArithmetic.res, Result.obligs, Oblig.all])
  have hu13 : u.getReg .x13 = BitVec.ofNat 64 (b / 139) := by
    change BinOp.eval (.w .divu) (s.getReg .x10) (s.getReg .x22) = _
    rw [h10, h22, digitQuotient b hb]
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 (b % 139) := by
    change s.getReg .x10 - u.getReg .x13 * s.getReg .x22 = _
    rw [h10, h22, hu13]
    have hmul : BitVec.ofNat 64 (b / 139) * 139#64 = BitVec.ofNat 64 (b / 139 * 139) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : b / 139 < 2 ^ 64)]
    rw [hmul, bv_ofNat_sub (by have := Nat.div_add_mod b 139; omega) (by omega)]
    congr 1
    have := Nat.div_add_mod b 139
    omega
  have hf : fetch verifyImage u = some (.base (.SB .x12 .x10 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_1540 3 _ rfl u rfl).trans rfl
  let v := (u.setByte p (BitVec.ofNat 8 (b % 139))).setPC 0x1550#64
  have huv : Steps verifyImage u 1 1 v := by
    have hu12 : u.getReg .x12 = p := h12
    have htr : (BitVec.ofNat 64 (b % 139)).truncate 8 = BitVec.ofNat 8 (b % 139) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : b % 139 < 2 ^ 64)]
    have he := Steps.of_sb hf (by simpa only [hu12, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using hv)
    simpa only [hu12, hu10, htr, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
      show u.pc + 4#64 = 0x1550#64 from rfl] using he
  let t := digitAdvance.res.toState v
  have hvt := symRun_sound digitAdvance afterStore_at v rfl (by simp [digitAdvance.res, Result.obligs, Oblig.all])
  obtain ⟨hnPos, hnMax⟩ := hn
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (n - 1) := by
    change s.getReg .x11 + (-1#64) = _
    rw [h11]
    interval_cases n <;> rfl
  refine ⟨t, (hsu.trans huv).trans hvt, ?_, hu13, ht11, ?_, rfl, ?_⟩
  · calc
      t.pc = digitAdvance.res.pc.eval v := Result.toState_pc _ _
      _ = (if n = 1 then 0x1560#64 else 0x1540#64) := by
        simp only [digitAdvance.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if s.getReg .x11 + (-1#64) != 0#64 then 0x1540#64 else 0x1560#64) = _
        rw [h11]
        interval_cases n <;> rfl
  · change s.getReg .x12 + 1#64 = _
    rw [h12]
  · have hru : RegsPreserved digitClobbers s u :=
      SymState.regsPreserved (st := digitArithmetic.res.st) rfl s _
    have hrv : RegsPreserved digitClobbers u v := fun r _ => by cases r <;> rfl
    have hrt : RegsPreserved digitClobbers v t :=
      SymState.regsPreserved (st := digitAdvance.res.st) rfl v _
    exact (hru.trans hrv (fun _ h => h) (fun _ h => h)).trans hrt (fun _ h => h) (fun _ h => h)

theorem call (s : MachineState) (words : List (BitVec 32))
    (hpc : s.pc = 0x1520#64) (hs : VerifyDecodePop.At s words)
    (h8 : s.getReg .x8 = 373301041#64) :
    ∃ steps cycles t quot, steps ≤ cycles ∧
      cycles ≤ 17 * words.length + 9 * (words.length - quot.length) + 24 ∧
      Steps verifyImage s steps cycles t ∧ t.pc = 0x1534#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (limbValue words % 139 ^ 4) ∧
      limbValue quot = limbValue words / 139 ^ 4 ∧ quot.length ≤ words.length ∧
      (words ≠ [] → quot ≠ []) ∧ VerifyTailValue.Normalized quot ∧ VerifyDecodePop.At t quot ∧
      RegsPreserved [.x1, .x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside VerifyDecodePop.ranges s t := by
  let u := batchCall.res.toState s
  have ho : ∀ o ∈ batchCall.res.st.obl, o.holds s := by simp [batchCall.res]
  have hsu := (symRunAux_sound {} verifyImage s verify_block_1520 0x1520#64 6 frameState
    batchCall.res batchCall codeAt_verify_block_1520 ho).1
  rw [frame_eq s _ hpc hs.stackReg] at hsu
  have hu : VerifyDecodePop.At u words := ⟨rfl, hs.size, hs.countWord, hs.wordsAt⟩
  have hArg : u.getReg .x12 = BitVec.ofNat 64 (139 ^ 4) :=
    h8.trans (by decide)
  obtain ⟨k, c, t, ds, hkc, hc, hut, htPc, ht0, hvalue, hlen, hne, hnorm, ht, hRegs, hMem⟩ :=
    VerifyDecodePop.run u words (139 ^ 4) 0x1534#64 hu rfl (by decide) rfl rfl rfl rfl hArg
  have hru : RegsPreserved [.x1, .x2, .x10, .x11, .x12] s u :=
    SymState.regsPreserved (st := batchCall.res.st) rfl s _
  refine ⟨5 + k, 5 + c, t, ds, by omega, by omega, hsu.trans hut, htPc, ht0,
    hvalue, hlen, hne, hnorm, ht, ?_, ?_⟩
  · exact hru.trans hRegs
      (by intro r h; simp at h ⊢; tauto)
      (by intro r h; simp [VerifyTailDivide.clobbers] at h ⊢; tauto)
  · exact hMem

theorem setup (s : MachineState) (hpc : s.pc = 0x1534#64) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = 0x1540#64 ∧ t.getReg .x11 = 4#64 ∧
      t.getReg .x12 = s.getReg .x19 ∧ t.mem = s.mem ∧
      RegsPreserved [.x11, .x12] s t := by
  let t := digitSetup.res.toState s
  exact ⟨t, symRun_sound digitSetup codeAt_verify_block_1534 s hpc (by simp [digitSetup.res, Result.obligs, Oblig.all]),
    rfl, rfl, rfl, rfl, SymState.regsPreserved (st := digitSetup.res.st) rfl s _⟩

theorem advance (s : MachineState) (i : Nat) (hi : i < 43)
    (hpc : s.pc = 0x1560#64) (h9 : s.getReg .x9 = BitVec.ofNat 64 (4 * i))
    (h21 : s.getReg .x21 = 172#64) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if i + 1 = 43 then 0x156c#64 else 0x1520#64) ∧
      t.getReg .x9 = BitVec.ofNat 64 (4 * (i + 1)) ∧ t.getReg .x19 = s.getReg .x19 + 4#64 ∧
      t.mem = s.mem ∧ RegsPreserved [.x9, .x19] s t := by
  let t := batchNext.res.toState s
  have hn : t.getReg .x9 = BitVec.ofNat 64 (4 * (i + 1)) := by
    change s.getReg .x9 + 4#64 = _
    rw [h9, ← show BitVec.ofNat 64 4 = 4#64 from rfl, bv_ofNat_add]
    congr 1
  refine ⟨t, symRun_sound batchNext codeAt_verify_block_1560 s hpc (by simp [batchNext.res, Result.obligs, Oblig.all]),
    ?_, hn, rfl, rfl, SymState.regsPreserved (st := batchNext.res.st) rfl s _⟩
  change (if (t.getReg .x9).ult (s.getReg .x21) then 0x1520#64 else 0x156c#64) = _
  rw [hn, h21]
  have h : (BitVec.ofNat 64 (4 * (i + 1))).ult 172#64 ↔ i + 1 ≠ 43 := by
    rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega)]
    change 4 * (i + 1) < 172 ↔ _
    omega
  simp only [h, ite_not]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatch
