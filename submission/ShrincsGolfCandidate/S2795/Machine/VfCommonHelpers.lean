import ShrincsGolfCandidate.S2795.Machine.RepSpecs

/-!
# Helpers for calls, 128-bit arithmetic and runs; ported from 2,803
-/

namespace ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: BitVec, Shift, Mask, Division, and 128-Bit Arithmetic Helpers
    ============================================================================ -/

theorem bv_ult_eq (a b : Word) : a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

theorem bv_uge_eq (a b : Word) : (!a.ult b) = decide (b.toNat ≤ a.toNat) := by
  rw [bv_ult_eq]; by_cases h : a.toNat < b.toNat
  · simp [h]
  · simp [h]; omega

theorem reg_mem_of_subset {a b : List Reg} (h : a.all (fun r => b.contains r) = true)
    {r : Reg} (hr : r ∈ a) : r ∈ b := by
  have h1 := List.all_eq_true.mp h r hr
  simpa [List.contains_iff_mem] using h1

theorem jal_getReg_x1 (s : MachineState) (v pc : Word) :
    ((s.setReg .x1 v).setPC pc).getReg .x1 = v := by
  rw [MachineState.getReg_setPC]; rfl

theorem jal_getReg_ne (s : MachineState) (v pc : Word) {r : Reg} (hne : r ≠ .x1) :
    ((s.setReg .x1 v).setPC pc).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r v hne.symm]

theorem jal_getMem (s : MachineState) (v pc a : Word) :
    ((s.setReg .x1 v).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC]; rfl

theorem jal_getByte (s : MachineState) (v pc a : Word) :
    ((s.setReg .x1 v).setPC pc).getByte a = s.getByte a := rfl

theorem bv_shl_ofNat_toNat (n k : Nat) (_hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< k).toNat = n * 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hn : n < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by omega)) hbound
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hbound]

theorem bv_shl_ofNat_eq (n k : Nat) (hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_ofNat_toNat n k hk hbound, bv_ofNat_toNat_of_lt hbound]

theorem bv_shr_ofNat_toNat (n k : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k).toNat = n / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

theorem bv_shr_ofNat_eq (n k : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shr_ofNat_toNat n k hn, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv_and_mask_toNat (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have h1 : x &&& BitVec.ofNat 64 (2 ^ k - 1) = (x.extractLsb' 0 k).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_two_pow_sub_one, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', Nat.zero_add]
    by_cases hik : i < k <;> simp [hik]
  rw [h1, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) hk))]

theorem bv_and_mask_eq (x : Word) (k : Nat) (hk : k < 64) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mask_toNat x k hk,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) hk))]

theorem bv_ofNat_zext8 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem rv64_divu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem rv64_remu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hb0) hb)]

theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))

theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem bv_add_neg_imm {sp : Word} {k : Nat} (hk : k ≤ sp.toNat) :
    sp + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (sp.toNat - k) := by
  have hlt := sp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - k < 2 ^ 64)]
  by_cases hk0 : k = 0
  · subst hk0; simp [Nat.mod_eq_of_lt hlt]
  · rw [bv_ofNat_toNat_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
    have h1 : sp.toNat + (2 ^ 64 - k) = (sp.toNat - k) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_sub_add_cancel_nat {sp : Word} {k : Nat} (hk : k ≤ sp.toNat) :
    BitVec.ofNat 64 (sp.toNat - k) + BitVec.ofNat 64 k = sp := by
  have hlt := sp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - k < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), Nat.sub_add_cancel hk, Nat.mod_eq_of_lt hlt]

theorem accessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat (BitVec.ofNat 64 a) 8
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact hhi)
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact h8)

/-- 128-bit addition `acc + x` where `acc + x < 2^128` (`sltu` carry propagation). -/
theorem u128_add_eq {A B : Nat} (hAB : A + B < 2 ^ 128) :
    let a0 := BitVec.ofNat 64 (A % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (A / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (B % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (B / 2 ^ 64)
    let s0 := a0 + b0
    let c  : Word := if s0.ult b0 = true then 1 else 0
    s0 = BitVec.ofNat 64 ((A + B) % 2 ^ 64) ∧
    a1 + b1 + c = BitVec.ofNat 64 ((A + B) / 2 ^ 64) := by
  intro a0 a1 b0 b1 s0 c
  have hA1 : A / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    omega)
  have hB1 : B / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    omega)
  have hS1 : (A + B) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    omega)
  have ha0 : a0.toNat = A % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hb0 : b0.toNat = B % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hs0_eq : s0 = BitVec.ofNat 64 ((A + B) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ha0, hb0, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)), ← Nat.add_mod]
  have hs0_toNat : s0.toNat = (A % 2 ^ 64 + B % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_add, ha0, hb0]
  have hc_toNat : c.toNat = (A % 2 ^ 64 + B % 2 ^ 64) / 2 ^ 64 := by
    simp only [c, BitVec.ult, hs0_toNat, hb0]
    by_cases hov : A % 2 ^ 64 + B % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hov, Nat.div_eq_of_lt hov, decide_eq_false (by omega)]; rfl
    · have hlt2 : A % 2 ^ 64 + B % 2 ^ 64 < 2 * 2 ^ 64 := by
        have := Nat.mod_lt A (by positivity : 0 < 2 ^ 64)
        have := Nat.mod_lt B (by positivity : 0 < 2 ^ 64); omega
      have hsub : (A % 2 ^ 64 + B % 2 ^ 64) % 2 ^ 64 = A % 2 ^ 64 + B % 2 ^ 64 - 2 ^ 64 := by
        have h1 : A % 2 ^ 64 + B % 2 ^ 64 = (A % 2 ^ 64 + B % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (A % 2 ^ 64 + B % 2 ^ 64) / 2 ^ 64 = 1 := by
        have h1 : A % 2 ^ 64 + B % 2 ^ 64 = (A % 2 ^ 64 + B % 2 ^ 64 - 2 ^ 64) + 1 * 2 ^ 64 := by omega
        rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hsub, hdiv, decide_eq_true (by have := Nat.mod_lt A (by positivity : 0 < 2 ^ 64); omega)]; rfl
  have hdiv_sum : (A + B) / 2 ^ 64 = A / 2 ^ 64 + B / 2 ^ 64 + (A % 2 ^ 64 + B % 2 ^ 64) / 2 ^ 64 := by
    have hA := (Nat.div_add_mod A (2 ^ 64)).symm
    have hB := (Nat.div_add_mod B (2 ^ 64)).symm
    have hsum : A + B = 2 ^ 64 * (A / 2 ^ 64 + B / 2 ^ 64) + (A % 2 ^ 64 + B % 2 ^ 64) := by linarith
    rw [hsum, Nat.mul_add_div (by positivity : 0 < 2 ^ 64)]
  refine ⟨hs0_eq, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt hA1, bv_ofNat_toNat_of_lt hB1,
    hc_toNat, bv_ofNat_toNat_of_lt hS1, hdiv_sum,
    Nat.mod_eq_of_lt (by omega : A / 2 ^ 64 + B / 2 ^ 64 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- 128-bit subtraction `A - B` for `B ≤ A < 2^128`. -/
theorem u128_sub_eq {A B : Nat} (hBA : B ≤ A) (hA : A < 2 ^ 128) :
    let a0 := BitVec.ofNat 64 (A % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (A / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (B % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (B / 2 ^ 64)
    let br : Word := if a0.ult b0 = true then 1 else 0
    a0 - b0 = BitVec.ofNat 64 ((A - B) % 2 ^ 64) ∧
    a1 - b1 - br = BitVec.ofNat 64 ((A - B) / 2 ^ 64) := by
  intro a0 a1 b0 b1 br
  set R := A - B
  have hBR : B + R = A := by omega
  have hadd := u128_add_eq (A := B) (B := R) (by omega)
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hR0 : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hB0 : B % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hA0 : A % 2 ^ 64 = (B % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 := by rw [← hBR, Nat.add_mod]
  have hlo : a0 - b0 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    have h1 : b0 + BitVec.ofNat 64 (R % 2 ^ 64) = a0 := by simpa [a0, b0, hBR] using hadd.1
    rw [← h1]; bv_omega
  have hbr : br = if (BitVec.ofNat 64 (B % 2 ^ 64) + BitVec.ofNat 64 (R % 2 ^ 64)).ult
      (BitVec.ofNat 64 (R % 2 ^ 64)) = true then 1 else 0 := by
    have h1 := hadd.1; rw [hBR] at h1
    have hult : a0.ult b0 = (BitVec.ofNat 64 (B % 2 ^ 64) + BitVec.ofNat 64 (R % 2 ^ 64)).ult
        (BitVec.ofNat 64 (R % 2 ^ 64)) := by
      rw [BitVec.ult, BitVec.ult, BitVec.toNat_add,
        bv_ofNat_toNat_of_lt (Nat.mod_lt A (by positivity)), bv_ofNat_toNat_of_lt hB0,
        bv_ofNat_toNat_of_lt hR0, hA0]
      by_cases hc : B % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hc, decide_eq_false (by omega), decide_eq_false (by omega)]
      · have hsub : (B % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = B % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
          have h2 : B % 2 ^ 64 + R % 2 ^ 64 = (B % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
          conv_lhs => rw [h2]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, decide_eq_true (by omega), decide_eq_true (by omega)]
    simp only [br, hult]
  refine ⟨hlo, ?_⟩
  have h2 : b1 + BitVec.ofNat 64 (R / 2 ^ 64) + br = a1 := by
    rw [hbr]; simpa only [a1, b1, hBR] using hadd.2
  rw [← h2]; bv_omega

/-- 128-bit unsigned comparison `(a0, a1) < (b0, b1)`. -/
theorem u128_lt_iff {A B : Nat} (hA : A < 2 ^ 128) (hB : B < 2 ^ 128) :
    let a0 := BitVec.ofNat 64 (A % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (A / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (B % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (B / 2 ^ 64)
    (a1.ult b1 = true ∨ (a1 = b1 ∧ a0.ult b0 = true)) ↔ A < B := by
  intro a0 a1 b0 b1
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hA1 : A / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hB1 : B / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hA0 : A % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hB0 : B % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  simp only [BitVec.ult, decide_eq_true_eq, a0, a1, b0, b1,
    bv_ofNat_toNat_of_lt hA1, bv_ofNat_toNat_of_lt hB1,
    bv_ofNat_toNat_of_lt hA0, bv_ofNat_toNat_of_lt hB0]
  have heq_iff : BitVec.ofNat 64 (A / 2 ^ 64) = BitVec.ofNat 64 (B / 2 ^ 64) ↔ A / 2 ^ 64 = B / 2 ^ 64 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt hA1, bv_ofNat_toNat_of_lt hB1] at this
    · intro h; rw [h]
  rw [heq_iff]
  have hAs := Nat.div_add_mod A (2 ^ 64)
  have hBs := Nat.div_add_mod B (2 ^ 64)
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · have : 2 ^ 64 * (A / 2 ^ 64 + 1) ≤ 2 ^ 64 * (B / 2 ^ 64) := Nat.mul_le_mul_left _ hlt
      have hmul : 2 ^ 64 * (A / 2 ^ 64 + 1) = 2 ^ 64 * (A / 2 ^ 64) + 2 ^ 64 := by ring
      omega
    · omega
  · intro hAB
    by_cases h1 : A / 2 ^ 64 < B / 2 ^ 64
    · exact Or.inl h1
    · by_cases h2 : A / 2 ^ 64 = B / 2 ^ 64
      · exact Or.inr ⟨h2, by omega⟩
      · have hgt : B / 2 ^ 64 + 1 ≤ A / 2 ^ 64 := by omega
        have : 2 ^ 64 * (B / 2 ^ 64 + 1) ≤ 2 ^ 64 * (A / 2 ^ 64) := Nat.mul_le_mul_left _ hgt
        have hmul : 2 ^ 64 * (B / 2 ^ 64 + 1) = 2 ^ 64 * (B / 2 ^ 64) + 2 ^ 64 := by ring
        omega

/-- Unified 128-bit `rem * T + carry` Merkle-node reconstruction arithmetic
    matching BOTH `vf_start` (`authTopReconstruct`) and `ht_verify` (`auth0Reconstruct`). -/
theorem u128_mul_add_merkle {rem T carry : Nat}
    (hT : T < 2 ^ 64) (hcarry : carry < 2 ^ 64) (hfit : rem * T + carry < 2 ^ 128) :
    let r0 : Word := BitVec.ofNat 64 (rem % 2 ^ 64)
    let r1 : Word := BitVec.ofNat 64 (rem / 2 ^ 64)
    let tW : Word := BitVec.ofNat 64 T
    let cW : Word := BitVec.ofNat 64 carry
    let p0 : Word := r0 * tW
    let p1 : Word := rv64_mulhu r0 tW + r1 * tW
    let lo : Word := p0 + cW
    let cr : Word := if lo.ult cW = true then 1 else 0
    let hi : Word := p1 + cr
    let V  : Nat  := rem * T + carry
    lo = BitVec.ofNat 64 (V % 2 ^ 64) ∧
    hi = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    ((hi >>> 56).ult 140#64 = true ↔ V < CARRY_RADIX) ∧
    (V < CARRY_RADIX →
      nodeLo0 (BitVec.ofNat 129 V) = lo ∧
      nodeLo1 (BitVec.ofNat 129 V) = hi ∧
      BitVec.ofNat 64 (nodeHiBit (BitVec.ofNat 129 V)) = 0#64) := by
  intro r0 r1 tW cW p0 p1 lo cr hi V
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hP_lt : rem * T < 2 ^ 128 := by omega
  have hr0_toNat : r0.toNat = rem % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have htW_toNat : tW.toNat = T := bv_ofNat_toNat_of_lt hT
  have hP_split : rem * T = (rem % 2 ^ 64) * T + 2 ^ 64 * ((rem / 2 ^ 64) * T) := by
    have := Nat.div_add_mod rem (2 ^ 64)
    calc rem * T = (2 ^ 64 * (rem / 2 ^ 64) + rem % 2 ^ 64) * T := by rw [this]
      _ = (rem % 2 ^ 64) * T + 2 ^ 64 * ((rem / 2 ^ 64) * T) := by ring
  have hP0 : p0 = BitVec.ofNat 64 ((rem * T) % 2 ^ 64) := by
    show r0 * tW = _
    rw [bv_ofNat_mul, hP_split, Nat.add_mul_mod_self_left]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hP1 : p1 = BitVec.ofNat 64 ((rem * T) / 2 ^ 64) := by
    show rv64_mulhu r0 tW + r1 * tW = _
    have hmh : rv64_mulhu r0 tW = BitVec.ofNat 64 (((rem % 2 ^ 64) * T) / 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_mulhu_toNat, hr0_toNat, htW_toNat,
        bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by
          have : (rem % 2 ^ 64) * T < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt _ (by positivity)) hT
          omega))]
    rw [hmh, bv_ofNat_mul, bv_ofNat_add, hP_split, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ 64)]
  have hadd := u128_add_eq (A := rem * T) (B := carry) hfit
  have hc0 : BitVec.ofNat 64 (carry % 2 ^ 64) = cW := by rw [Nat.mod_eq_of_lt hcarry]
  have hc1 : BitVec.ofNat 64 (carry / 2 ^ 64) = 0#64 := by rw [Nat.div_eq_of_lt hcarry]
  have hlo : lo = BitVec.ofNat 64 (V % 2 ^ 64) := by
    simpa only [lo, hP0, hc0] using hadd.1
  have hhi : hi = BitVec.ofNat 64 (V / 2 ^ 64) := by
    have h2 := hadd.2
    simp only [hc0, hc1, BitVec.add_zero] at h2
    simpa only [hi, hP1, cr, lo, hP0] using h2
  have hV_hi_lt : V / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hcmp : (hi >>> 56).ult 140#64 = true ↔ V < CARRY_RADIX := by
    rw [hhi, BitVec.ult, bv_shr_ofNat_toNat _ 56 hV_hi_lt, show (140#64 : Word).toNat = 140 from rfl,
      decide_eq_true_eq, Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 56 = 2 ^ 120 by rw [← pow_add]]
    unfold CARRY_RADIX HI_A LO_A
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 120), Nat.mul_comm]
  refine ⟨hlo, hhi, hcmp, fun hlt => ?_⟩
  have hV128 : V < 2 ^ 128 := lt_trans hlt carryRadix_lt
  have hV129 : V < 2 ^ 129 := lt_trans hV128 (by decide)
  have hnd_toNat : (BitVec.ofNat 129 V).toNat = V := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV129]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo]; apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat,
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
  · rw [hhi]; apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat,
      Nat.mod_eq_of_lt hV_hi_lt, bv_ofNat_toNat_of_lt hV_hi_lt]
  · have hm : InMerkle 0 (BitVec.ofNat 129 V) := by unfold InMerkle; rwa [hnd_toNat]
    rw [merkle_hiBit_zero hm]

/-! ============================================================================
    SECTION 2: `SimRun`, `AllQueriesBounded`, `Submission.run`, & Initial Verify State
    ============================================================================ -/

theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

theorem allQueriesBounded_pure {α : Type} (a : α) :
    AllQueriesBounded (pure a : OracleComp HashSpec α) := trivial

theorem allQueriesBounded_hQuery (q : Query) (hq : q.blocks ≤ MEMORY_BYTES / 64) :
    AllQueriesBounded (hQuery q) := ⟨hq, fun _ => trivial⟩

theorem allQueriesBounded_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind hb fun _ => trivial

theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    hashCalls h (sub.run prog inp) =
      hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

end ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
