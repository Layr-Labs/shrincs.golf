import ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial (strip parts)

open private smallSigned from ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

shrincs_block oddTest := symRun {} sign_block_1dec 0x1dec#64 2
shrincs_block shiftStep := symRun {} sign_block_1df4 0x1df4#64 3
shrincs_block invStep := symRun {} sign_block_1e6c 0x1e6c#64 4

private theorem lowBit (n : Nat) (hn : n ≤ 526) :
    BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  change n % 2 ^ 64 &&& 1 = (n % 2) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64), show 1 = (2 : Nat) ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem halfWord (n : Nat) (hn : n ≤ 526) :
    BinOp.eval (.w .srl) (BitVec.ofNat 64 n) 1#64 = BitVec.ofNat 64 (n / 2) := by
  change (((BitVec.ofNat 64 n).truncate 32) >>> 1).signExtend 64 = _
  have hh : (((BitVec.ofNat 64 n).truncate 32) >>> 1).toNat = n / 2 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [smallSigned _ (by rw [hh]; omega), hh, bv_ofNat_toNat_of_lt (by omega)]

private theorem lowNonzero (n : Nat) :
    BitVec.ofNat 64 (n % 2) ≠ 0#64 ↔ n % 2 ≠ 0 := by
  have hn : n % 2 < 2 ^ 64 := by omega
  constructor
  · intro hb hz
    exact hb (by rw [hz])
  · intro hnz h0
    have hh := congrArg BitVec.toNat h0
    rw [bv_ofNat_toNat_of_lt hn] at hh
    exact hnz hh

private theorem test (s : MachineState) (n : Nat) (hn : n ≤ 526)
    (hpc : s.pc = 0x1dec#64) (hN : s.getReg .x17 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if n % 2 = 0 then 0x1df4#64 else 0x1e00#64) ∧
      RegsPreserved [.x5] s t ∧ t.mem = s.mem := by
  let t := oddTest.res.toState s
  refine ⟨t, symRun_sound oddTest codeAt_sign_block_1dec s hpc (by simp [Result.obligs, oddTest.res, Oblig.all]),
    ?_, SymState.regsPreserved (st := oddTest.res.st) rfl s _, rfl⟩
  change (if CmpOp.eval .ne (s.getReg .x17 &&& 1#64) 0#64 then _ else _) = _
  rw [hN, lowBit n hn]
  by_cases hh : n % 2 = 0 <;> simp [CmpOp.eval, E.eval, lowNonzero, hh]

private theorem halve (s : MachineState) (n : Nat) (hn : n ≤ 526) (v : Word)
    (hpc : s.pc = 0x1df4#64) (hN : s.getReg .x17 = BitVec.ofNat 64 n) (hV : s.getReg .x10 = v) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = 0x1dec#64 ∧ t.getReg .x17 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x10 = v + 1#64 ∧ RegsPreserved [.x10, .x17] s t ∧ t.mem = s.mem := by
  let t := shiftStep.res.toState s
  refine ⟨t, symRun_sound shiftStep codeAt_sign_block_1df4 s hpc (by simp [Result.obligs, shiftStep.res, Oblig.all]),
    rfl, ?_, ?_, SymState.regsPreserved (st := shiftStep.res.st) rfl s _, rfl⟩
  · change BinOp.eval (.w .srl) (s.getReg .x17) 1#64 = _
    rw [hN, halfWord n hn]
  · change s.getReg .x10 + 1#64 = _
    rw [hV]

/-- The ascending factorial pass removes the powers of two and increments
    its running valuation once for each division. -/
theorem ascending (s : MachineState) (fuel n : Nat) (v : Word)
    (hn : 0 < n) (hmax : n ≤ 526) (hf : n < 2 ^ fuel)
    (hpc : s.pc = 0x1dec#64) (hN : s.getReg .x17 = BitVec.ofNat 64 n) (hV : s.getReg .x10 = v) :
    ∃ k t, k = 2 + 5 * (strip fuel n).2 ∧ Steps signImage s k k t ∧ t.pc = 0x1e00#64 ∧
      t.getReg .x17 = BitVec.ofNat 64 (strip fuel n).1 ∧ t.getReg .x10 = v + BitVec.ofNat 64 (strip fuel n).2 ∧
      RegsPreserved [.x5, .x10, .x17] s t ∧ t.mem = s.mem := by
  induction fuel generalizing s n v with
  | zero => simp at hf; omega
  | succ fuel ih =>
    obtain ⟨u, hsu, huPc, huReg, huMem⟩ := test s n hmax hpc hN
    by_cases hEven : n % 2 = 0
    · rw [if_pos hEven] at huPc
      obtain ⟨w, huw, hwPc, hwN, hwV, hwReg, hwMem⟩ :=
        halve u n hmax v huPc ((huReg .x17 (by decide)).trans hN) ((huReg .x10 (by decide)).trans hV)
      have hF : n / 2 < 2 ^ fuel := by rw [pow_succ] at hf; omega
      obtain ⟨k, t, hk, hwt, htPc, htN, htV, htReg, htMem⟩ :=
        ih w (n / 2) (v + 1#64) (by omega) (by omega) hF hwPc hwN hwV
      simp only [strip, if_pos hEven]
      refine ⟨2 + 3 + k, t, by omega, (hsu.trans huw).trans hwt, htPc, htN, ?_,
        (huReg.trans hwReg (fun _ x => reg_mem_of_subset (by decide) x)
          (fun _ x => reg_mem_of_subset (by decide) x)).trans htReg (fun _ x => x) (fun _ x => x),
        (htMem.trans hwMem).trans huMem⟩
      rw [htV, BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        Nat.add_comm 1]
    · rw [if_neg hEven] at huPc
      simp only [strip, if_neg hEven, Nat.mul_zero, Nat.add_zero]
      exact ⟨2, u, rfl, hsu, huPc, (huReg .x17 (by decide)).trans hN,
        by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          (huReg .x10 (by decide)).trans hV,
        huReg.mono (fun _ x => reg_mem_of_subset (by decide) x), huMem⟩

private theorem inverse_step (s : MachineState) (n : Nat) (hmax : n ≤ 526)
    (hpc : s.pc = 0x1e6c#64) (hN : s.getReg .x15 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = (if n % 2 = 0 then 0x1e6c#64 else 0x1e7c#64) ∧
      t.getReg .x14 = BitVec.ofNat 64 n ∧ t.getReg .x15 = BitVec.ofNat 64 (n / 2) ∧
      RegsPreserved [.x14, .x15, .x16] s t ∧ t.mem = s.mem := by
  let t := invStep.res.toState s
  refine ⟨t, symRun_sound invStep codeAt_sign_block_1e6c s hpc (by simp [Result.obligs, invStep.res, Oblig.all]),
    ?_, hN, ?_, SymState.regsPreserved (st := invStep.res.st) rfl s _, rfl⟩
  · change (if CmpOp.eval .eq (s.getReg .x15 &&& 1#64) 0#64 then _ else _) = _
    rw [hN, lowBit n hmax]
    by_cases hh : n % 2 = 0
    · simp [CmpOp.eval, E.eval, hh]
    · have hOdd : n % 2 = 1 := by omega
      simp [CmpOp.eval, E.eval, hh, hOdd]
  · change BinOp.eval (.w .srl) (s.getReg .x15) 1#64 = _
    rw [hN, halfWord n hmax]

/-- The inverse factorial pass needs the same odd part and leaves the
    valuation unchanged. -/
theorem descending (s : MachineState) (fuel n : Nat)
    (hn : 0 < n) (hmax : n ≤ 526) (hf : n < 2 ^ fuel)
    (hpc : s.pc = 0x1e6c#64) (hN : s.getReg .x15 = BitVec.ofNat 64 n) :
    ∃ k t, k = 4 * (1 + (strip fuel n).2) ∧ Steps signImage s k k t ∧ t.pc = 0x1e7c#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (strip fuel n).1 ∧
      RegsPreserved [.x14, .x15, .x16] s t ∧ t.mem = s.mem := by
  induction fuel generalizing s n with
  | zero => simp at hf; omega
  | succ fuel ih =>
    obtain ⟨u, hsu, huPc, huOdd, huN, huReg, huMem⟩ := inverse_step s n hmax hpc hN
    by_cases hEven : n % 2 = 0
    · rw [if_pos hEven] at huPc
      have hF : n / 2 < 2 ^ fuel := by rw [pow_succ] at hf; omega
      obtain ⟨k, t, hk, hut, htPc, htOdd, htReg, htMem⟩ :=
        ih u (n / 2) (by omega) (by omega) hF huPc huN
      simp only [strip, if_pos hEven]
      exact ⟨4 + k, t, by omega, hsu.trans hut, htPc, htOdd,
        huReg.trans htReg (fun _ x => x) (fun _ x => x), htMem.trans huMem⟩
    · rw [if_neg hEven] at huPc
      simp only [strip, if_neg hEven, Nat.add_zero, Nat.mul_one]
      exact ⟨4, u, rfl, hsu, huPc, huOdd, huReg, huMem⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialLoop
