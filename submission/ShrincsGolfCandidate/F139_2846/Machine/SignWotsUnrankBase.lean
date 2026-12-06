import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankSelect

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankBase

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

open private rankBits baseBits resultBits remembered from
  ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

shrincs_block hiBlock := symRun {} sign_block_2174 0x2174#64 3
shrincs_block hiClampBlock := symRun {} sign_block_2180 0x2180#64 1
shrincs_block loBlock := symRun {} sign_block_2184 0x2184#64 11
shrincs_block saveBlock := symRun {} sign_block_21b0 0x21b0#64 4

abbrev hiClobbers := [Reg.x26]
abbrev loClobbers := [Reg.x1, .x8, .x10, .x11, .x12]

private theorem clipHi (s : MachineState) (p dst : Word) (sum w : Nat)
    (hSum : sum ≤ 506) (hW : w ≤ 70) (hpc : s.pc = 0x2174#64)
    (hSp : s.getReg .x2 = p) (hDst : s.getReg .x13 = dst) (hAccess : accessValid p 8 = true)
    (hS : s.getReg .x23 = BitVec.ofNat 64 sum) (hWidth : s.getReg .x19 = BitVec.ofNat 64 w) :
    ∃ k t, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = 0x2184#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 (min w (sum + 1)) ∧ t.getMem p = dst ∧
      RegsPreserved hiClobbers s t ∧ (∀ a, a ≠ p → t.getMem a = s.getMem a) := by
  let u := hiBlock.res.toState s
  have ho : hiBlock.res.obligs s := by
    simp [Result.obligs, hiBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hSp, hAccess]
  have hsu := symRun_sound hiBlock codeAt_sign_block_2174 s hpc ho
  have huHi : u.getReg .x26 = BitVec.ofNat 64 (sum + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x23) 1#64 = _
    rw [hS]
    interval_cases sum <;> decide
  have huPc : u.pc = (if sum + 1 < w then 0x2184#64 else 0x2180#64) := by
    change (if CmpOp.eval .ltu (u.getReg .x26) (s.getReg .x19) then _ else _) = _
    have ht : (BitVec.ofNat 64 (sum + 1)).ult (BitVec.ofNat 64 w) = true ↔ sum + 1 < w := by
      simp only [BitVec.ult, decide_eq_true_eq, bv_ofNat_toNat_of_lt (by omega : sum + 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : w < 2 ^ 64)]
    rw [huHi, hWidth]
    simp only [CmpOp.eval, E.eval, ht]
  have huPtr : u.getMem p = dst := by
    simp [u, Result.toState_getMem, hiBlock.res, memEval, Addr.eval, E.eval, hSp, hDst]
  have huFrame (a : Word) (ha : a ≠ p) : u.getMem a = s.getMem a := by
    simp [u, Result.toState_getMem, hiBlock.res, memEval, Addr.eval, E.eval, hSp, ha]
  have huReg : RegsPreserved hiClobbers s u := SymState.regsPreserved (st := hiBlock.res.st) rfl s _
  by_cases hh : sum + 1 < w
  · rw [if_pos hh] at huPc
    rw [min_eq_right hh.le]
    exact ⟨3, u, by decide, hsu, huPc, huHi, huPtr, huReg, huFrame⟩
  · rw [if_neg hh] at huPc
    rw [min_eq_left (by omega : w ≤ sum + 1)]
    let t := hiClampBlock.res.toState u
    have hut := symRun_sound hiClampBlock codeAt_sign_block_2180 u huPc
      (by simp [Result.obligs, hiClampBlock.res, Oblig.all])
    have htReg : RegsPreserved hiClobbers u t := SymState.regsPreserved (st := hiClampBlock.res.st) rfl u _
    exact ⟨4, t, le_rfl, hsu.trans hut, rfl, (huReg .x19 (by decide)).trans hWidth,
      huPtr, huReg.trans htReg (fun _ x => x) (fun _ x => x), huFrame⟩

private theorem truncate_nat (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.ofNat 64 x).truncate 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem clamp_sub (sum prod : Nat) (hs : sum ≤ 506) (hp : prod ≤ 1518) :
    let a := BitVec.ofNat 64 sum
    let x := BinOp.eval (.w .sub) a (BitVec.ofNat 64 prod)
    ((BinOp.eval .sltu a x - 1#64) &&& x) = BitVec.ofNat 64 (sum - prod) := by
  dsimp only
  by_cases he : prod ≤ sum
  · rw [subw_ofNat sum prod he hs]
    have hb : (BitVec.ofNat 64 sum).ult (BitVec.ofNat 64 (sum - prod)) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not,
        bv_ofNat_toNat_of_lt (by omega : sum < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : sum - prod < 2 ^ 64)]
      omega
    simp only [BinOp.eval, hb, Bool.false_eq_true, if_false]
    change BitVec.allOnes 64 &&& BitVec.ofNat 64 (sum - prod) = _
    exact BitVec.allOnes_and
  · let d := BitVec.ofNat 32 sum - BitVec.ofNat 32 prod
    have hd : d.toNat = 2 ^ 32 + sum - prod := by
      simp only [d, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hdMsb : d.msb = true := by
      rw [BitVec.msb_eq_decide, hd]
      exact decide_eq_true (by omega)
    have hX : BinOp.eval (.w .sub) (BitVec.ofNat 64 sum) (BitVec.ofNat 64 prod) =
        d.signExtend 64 := by
      change ((BitVec.ofNat 64 sum).truncate 32 - (BitVec.ofNat 64 prod).truncate 32).signExtend 64 = _
      rw [truncate_nat sum (by omega), truncate_nat prod (by omega)]
    rw [hX]
    have hb : (BitVec.ofNat 64 sum).ult (d.signExtend 64) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, bv_ofNat_toNat_of_lt (by omega : sum < 2 ^ 64),
        BitVec.toNat_signExtend, BitVec.toNat_setWidth, hd, hdMsb, if_true]
      omega
    have hz : sum - prod = 0 := by omega
    simp [BinOp.eval, hb, hz]

private theorem clipLo (s : MachineState) (sum w k : Nat) (hSum : sum ≤ 506)
    (hW : 0 < w ∧ w ≤ 70) (hK : k ≤ 22) (hpc : s.pc = 0x2184#64)
    (hS : s.getReg .x23 = BitVec.ofNat 64 sum)
    (hWidth : s.getReg .x19 = BitVec.ofNat 64 w) (hKReg : s.getReg .x20 = BitVec.ofNat 64 k) :
    let lo := sum - k * (w - 1)
    ∃ t, Steps signImage s 11 14 t ∧ t.pc = sign_pc_cumulative ∧ t.getReg .x1 = 0x21b0#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 lo ∧ t.getReg .x10 = BitVec.ofNat 64 w ∧
      t.getReg .x11 = BitVec.ofNat 64 k ∧ t.getReg .x12 = BitVec.ofNat 64 (sum - lo) ∧
      RegsPreserved loClobbers s t ∧ t.mem = s.mem := by
  let lo := sum - k * (w - 1)
  let t := loBlock.res.toState s
  have hwSub : BitVec.ofNat 64 w - 1#64 = BitVec.ofNat 64 (w - 1) :=
    bv_ofNat_sub (by omega) (by omega)
  have hkProd : k * (w - 1) ≤ 1518 :=
    Nat.mul_le_mul hK (show w - 1 ≤ 69 by omega)
  have htLo : t.getReg .x8 = BitVec.ofNat 64 lo := by
    let raw := BinOp.eval (.w .sub) (s.getReg .x23) (s.getReg .x20 * (s.getReg .x19 + (-1#64)))
    change ((BinOp.eval .sltu (s.getReg .x23) raw + (-1#64)) &&& raw) = _
    rw [show (-1#64 : Word) = 0xffffffffffffffff#64 from rfl, hS]
    have hRaw : raw = BinOp.eval (.w .sub) (BitVec.ofNat 64 sum) (BitVec.ofNat 64 (k * (w - 1))) := by
      dsimp only [raw]
      rw [hS, hWidth, hKReg, ← BitVec.sub_eq_add_neg, hwSub, ← BitVec.ofNat_mul]
    rw [hRaw]
    have h := clamp_sub sum _ hSum hkProd
    simpa only [lo, BitVec.sub_eq_add_neg, show -(1#64 : Word) = 0xffffffffffffffff#64 from rfl] using h
  have htBound : t.getReg .x12 = BitVec.ofNat 64 (sum - lo) := by
    change BinOp.eval (.w .sub) (s.getReg .x23) (t.getReg .x8) = _
    rw [hS, htLo]
    exact subw_ofNat sum lo (Nat.sub_le ..) hSum
  exact ⟨t, symRun_sound loBlock codeAt_sign_block_2184 s hpc (by simp [Result.obligs, loBlock.res, Oblig.all]),
    rfl, rfl, htLo, hWidth, hKReg, htBound, SymState.regsPreserved (st := loBlock.res.st) rfl s _, rfl⟩

abbrev initClobbers := hiClobbers ++ loClobbers

/-- Clip the digit interval and pass its lower-bound suffix count to the
    first cumulative call. The output byte pointer is saved across the call. -/
theorem prepare (s : MachineState) (p dst : Word) (sum w k : Nat)
    (hSum : sum ≤ 506) (hW : 0 < w ∧ w ≤ 70) (hK : k ≤ 22)
    (hpc : s.pc = 0x2174#64) (hSp : s.getReg .x2 = p) (hDst : s.getReg .x13 = dst)
    (hAccess : accessValid p 8 = true)
    (hS : s.getReg .x23 = BitVec.ofNat 64 sum)
    (hWidth : s.getReg .x19 = BitVec.ofNat 64 w) (hKReg : s.getReg .x20 = BitVec.ofNat 64 k) :
    let lo := sum - k * (w - 1)
    ∃ n t, n ≤ 15 ∧ Steps signImage s n (n + 3) t ∧ t.pc = sign_pc_cumulative ∧ t.getReg .x1 = 0x21b0#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 lo ∧ t.getReg .x26 = BitVec.ofNat 64 (min w (sum + 1)) ∧
      t.getReg .x10 = BitVec.ofNat 64 w ∧ t.getReg .x11 = BitVec.ofNat 64 k ∧
      t.getReg .x12 = BitVec.ofNat 64 (sum - lo) ∧ t.getMem p = dst ∧
      RegsPreserved initClobbers s t ∧ (∀ a, a ≠ p → t.getMem a = s.getMem a) := by
  obtain ⟨n, u, hn, hsu, huPc, huHi, huPtr, huRegs, huMem⟩ :=
    clipHi s p dst sum w hSum hW.2 hpc hSp hDst hAccess hS hWidth
  obtain ⟨t, hut, htPc, htRa, htLo, htW, htK, htTail, htRegs, htMem⟩ :=
    clipLo u sum w k hSum hW hK huPc ((huRegs .x23 (by decide)).trans hS)
      ((huRegs .x19 (by decide)).trans hWidth) ((huRegs .x20 (by decide)).trans hKReg)
  exact ⟨n + 11, t, by omega, hsu.trans hut, htPc, htRa, htLo, (htRegs .x26 (by decide)).trans huHi,
    htW, htK, htTail, by simpa only [MachineState.getMem, htMem] using huPtr,
    huRegs.trans htRegs (fun _ x => List.mem_append_left _ x) (fun _ x => List.mem_append_right _ x),
    by simpa only [MachineState.getMem, htMem] using huMem⟩

/-- Save the cumulative count at the lower bound and initialize the
    skipped count to zero before entering the binary search. -/
theorem remember_base (s : MachineState) (hpc : s.pc = 0x21b0#64) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = 0x21c0#64 ∧ baseBits t = resultBits s ∧ remembered t = 0#128 ∧
      RegsPreserved [.x21, .x22, .x24, .x27] s t ∧ t.mem = s.mem :=
  ⟨saveBlock.res.toState s, symRun_sound saveBlock codeAt_sign_block_21b0 s hpc
    (by simp [Result.obligs, saveBlock.res, Oblig.all]),
    rfl, rfl, by change (0#64 ++ 0#64) = 0#128; decide,
    SymState.regsPreserved (st := saveBlock.res.st) rfl s _, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankBase
