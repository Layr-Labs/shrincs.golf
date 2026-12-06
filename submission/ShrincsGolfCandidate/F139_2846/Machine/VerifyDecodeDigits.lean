import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatch

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatch (digitClobbers)

abbrev ranges : List (Nat × Nat) := [(stack.toNat + 8, limbs.toNat)]

def addr (i : Nat) : Word := BitVec.ofNat 64 (digits.toNat + i)

theorem addr_nat (i : Nat) (hi : i ≤ 173) : (addr i).toNat = digits.toNat + i := by
  have hl : digits.toNat + 173 < 2 ^ 64 := by decide
  exact bv_ofNat_toNat_of_lt (by omega)

theorem addr_add (i k : Nat) : addr i + BitVec.ofNat 64 k = addr (i + k) := by
  simp only [addr, bv_ofNat_add, Nat.add_assoc]

theorem frame (s t : MachineState) (i : Nat) (hi : i < 173) (b : Byte)
    (hm : t.mem = (s.setByte (addr i) b).mem) : MemEqOutside ranges s t := by
  intro a ha
  have hout := ha (stack.toNat + 8, limbs.toNat) (by simp)
  have hbase : digits.toNat = stack.toNat + 11 := by decide
  have hlimbs : limbs.toNat = stack.toNat + 184 := by decide
  have hstack : stack.toNat % 8 = 0 := by decide
  have hne : a ≠ alignToDword (addr i) := by
    intro he
    rw [he, alignToDword_toNat, addr_nat i (by omega), hbase, hlimbs] at hout
    omega
  change t.mem a = s.mem a
  rw [hm]
  exact getMem_setByte_ne s _ b _ hne

theorem prior (s t : MachineState) (i j : Nat) (hi : i ≤ 173) (hj : j < i)
    (b : Byte) (hm : t.mem = (s.setByte (addr i) b).mem) :
    t.getByte (addr j) = s.getByte (addr j) := by
  have hne : addr j ≠ addr i := by
    intro he
    have h := congrArg BitVec.toNat he
    rw [addr_nat j (by omega), addr_nat i hi] at h
    omega
  simpa only [MachineState.getByte, MachineState.getMem, hm] using
    getByte_setByte_ne s (addr i) (addr j) b hne

/-- Write the digits in a batch in increasing address order. -/
theorem write (s : MachineState) (i n b : Nat)
    (hn : n ≤ 4) (hi : i + n ≤ 173) (hb : b < 139 ^ 4)
    (hpc : s.pc = (if n = 0 then 0x1560#64 else 0x1540#64))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 b) (h11 : s.getReg .x11 = BitVec.ofNat 64 n)
    (h12 : s.getReg .x12 = addr i) (h22 : s.getReg .x22 = 139#64) :
    ∃ t, Steps verifyImage s (8 * n) (14 * n) t ∧ t.pc = 0x1560#64 ∧
      RegsPreserved digitClobbers s t ∧ MemEqOutside ranges s t ∧
      (∀ j < i, t.getByte (addr j) = s.getByte (addr j)) ∧
      (∀ j < n, t.getByte (addr (i + j)) = BitVec.ofNat 8 (b / 139 ^ j % 139)) := by
  induction n generalizing s i b with
  | zero =>
    exact ⟨s, Steps.refl s, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _,
      fun _ _ => rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    have hv : accessValid (addr i) 1 = true := by
      apply accessValid_of_nat
      · rw [addr_nat i (by omega)]
        have h : digits.toNat + 174 ≤ MEMORY_BYTES := by decide
        omega
      · exact Nat.mod_one _
    obtain ⟨u, hsu, huPc, hu10, hu11, hu12, huMem, huReg⟩ :=
      VerifyDecodeBatch.digit s (addr i) b (n + 1) hb (by omega) hv hpc h10 h11 h12 h22
    rw [addr_add i 1] at hu12
    have huPc' : u.pc = (if n = 0 then 0x1560#64 else 0x1540#64) := by
      simpa only [Nat.succ.injEq] using huPc
    obtain ⟨t, hut, htPc, htReg, htMem, htPrior, htDigits⟩ :=
      ih u (i + 1) (b / 139) (by omega) (by omega) (by omega)
        huPc' hu10 hu11 hu12 ((huReg _ (by decide)).trans h22)
    refine ⟨t, (hsu.trans hut).of_eq (by omega) (by omega), htPc,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), (frame s u i (by omega) _ huMem).trans htMem,
      fun j hj => (htPrior j (by omega)).trans (prior s u i j (by omega) hj _ huMem), ?_⟩
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, Nat.div_one]
      rw [htPrior i (by omega)]
      simpa only [MachineState.getByte, MachineState.getMem, huMem] using
        getByte_setByte_eq s (addr i) (BitVec.ofNat 8 (b % 139))
    | succ j =>
      rw [show i + (j + 1) = (i + 1) + j by omega,
        htDigits j (by omega), Nat.div_div_eq_div_mul, pow_succ']

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits
