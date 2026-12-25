-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Check the layer-zero offer, including its refusal branch.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Adjust address loads to the shared data layout. Update intermediate signer byte-size identities. Relocate absolute addresses for shared width-43 tables. Preserve the aggregate length of the two shared routines. Reassemble the fold-table addresses. Use the shortened NTT section size. Relocate the fold table addresses. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.UOffer
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.WotsDp
set_option debug.skipKernelTC true

/-! # The 2,753-byte signer. One offer, including its 144-bit division and fold coverage test. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 8000
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2769.Machine.Survive ShrincsGolfCandidate.S2769.Machine.Survive.Link

/-! ### Division of a 144-bit answer, as values -/

private theorem mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [Nat.mod_eq_of_lt h1]
  have h2 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  exact Nat.mod_eq_of_lt h2

private theorem sub128_eq {X P R : Nat} (hPR : P + R = X) (hR : R < 2 ^ 128) :
    let w0 := BitVec.ofNat 64 (X % 2 ^ 64)
    let w1 := BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64)
    let p0 := BitVec.ofNat 64 (P % 2 ^ 64)
    let p1 := BitVec.ofNat 64 ((P / 2 ^ 64) % 2 ^ 64)
    let b  : Word := if w0.ult p0 = true then 1 else 0
    w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) ∧
    w1 - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
  intro w0 w1 p0 p1 b
  have hXlo : X % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 := by rw [← hPR, Nat.add_mod]
  have hXhi : (X / 2 ^ 64) % 2 ^ 64 = ((P / 2 ^ 64) % 2 ^ 64 + R / 2 ^ 64 +
      (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) % 2 ^ 64 := by
    have hP := (Nat.div_add_mod P (2 ^ 64)).symm
    have hR' := (Nat.div_add_mod R (2 ^ 64)).symm
    have hsum : X = 2 ^ 64 * (P / 2 ^ 64 + R / 2 ^ 64) + (P % 2 ^ 64 + R % 2 ^ 64) := by
      rw [← hPR]; linarith
    rw [hsum, Nat.mul_add_div (by positivity : 0 < 2 ^ 64)]
    rw [show P / 2 ^ 64 + R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 =
        P / 2 ^ 64 + (R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) by ring]
    rw [Nat.add_mod, Nat.add_mod ((P / 2 ^ 64) % 2 ^ 64)]
    simp [Nat.add_assoc]
  have hw0 : w0.toNat = X % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hw1 : w1.toNat = (X / 2 ^ 64) % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hp0 : p0.toNat = P % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hp1 : p1.toNat = (P / 2 ^ 64) % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hRhi : R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hPlt : P % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hRlt : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hlo : w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hw0, hp0, bv_ofNat_toNat_of_lt hRlt, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc]
      have : 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) = R % 2 ^ 64 + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hRlt]
    · have hsub : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        have hlt2 : P % 2 ^ 64 + R % 2 ^ 64 < 2 * 2 ^ 64 := by omega
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) = R % 2 ^ 64 := by omega
      rw [this, Nat.mod_eq_of_lt hRlt]
  have hb_eq : b.toNat = (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 := by
    simp only [b, BitVec.ult, hw0, hp0, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]
      have hnot : ¬ (P % 2 ^ 64 + R % 2 ^ 64 < P % 2 ^ 64) := by omega
      rw [decide_eq_false hnot]; rfl
    · have hdiv1 : (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 = 1 := by
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 1 * 2 ^ 64 := by omega
        rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1]
      have hlt' : P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 < P % 2 ^ 64 := by omega
      rw [decide_eq_true hlt']; rfl
  refine ⟨hlo, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt hRhi]
  have hw1_eq : w1 = p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b := by
    apply BitVec.eq_of_toNat_eq
    rw [hw1, hXhi, BitVec.toNat_add, BitVec.toNat_add, hp1, bv_ofNat_toNat_of_lt hRhi, hb_eq]
    rw [Nat.mod_add_mod]
  rw [hw1_eq]
  have hcancel : p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
    bv_omega
  rw [hcancel, bv_ofNat_toNat_of_lt hRhi]

/-- Quotient estimate and first remainder, as the code computes them. -/
theorem div_est (ly : Nat) (w0 w1 w2 : Word) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    let Q : Word := rv64_mulhu (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)) (BitVec.ofNat 64 (htBarrettM ly))
    let p0 : Word := Q * BitVec.ofNat 64 (N % 2 ^ 64)
    let b : Word := if w0.ult p0 = true then 1 else 0
    ∃ q R : Nat, q < 2 ^ 33 ∧ q * N + R = X ∧ R < 2 * N ∧ 2 * N < 2 ^ 128 ∧ Q = BitVec.ofNat 64 q ∧ w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) ∧
      w1 - (rv64_mulhu Q (BitVec.ofNat 64 (N % 2 ^ 64)) + Q * BitVec.ofNat 64 (N / 2 ^ 64)) - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
  intro X N Q p0 b
  have hXlt : X < 2 ^ 144 := by
    have h0 := w0.isLt; have h1 := w1.isLt
    have h2 : w2.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have h144 : (2 : Nat) ^ 144 = 2 ^ 16 * 2 ^ 128 := by rw [← pow_add]
    have hlo128 : w0.toNat + w1.toNat * 2 ^ 64 < 2 ^ 128 := by
      have : (w1.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
      linarith [h0, h128]
    have : (w2.toNat % 2 ^ 16 + 1) * 2 ^ 128 ≤ 2 ^ 16 * 2 ^ 128 := Nat.mul_le_mul_right _ h2
    dsimp only [X]; linarith [hlo128, h144]
  obtain ⟨hqlo, hqhi, hqlt, h2N⟩ := barrett144_bounds ly X hXlt
  set M := htBarrettM ly
  set q := ((X / 2 ^ 111) * M) / 2 ^ 64
  set R := X - q * N
  have hNpos : 0 < N := nHtx_pos ly
  have hN128 : N < 2 ^ 128 := by omega
  have hRlt : R < 2 * N := by
    have hmul : (q + 2) * N = q * N + 2 * N := by ring
    rw [hmul] at hqhi
    dsimp only [R]; omega
  have hR128 : R < 2 ^ 128 := lt_trans hRlt h2N
  -- Evaluate t0 = X / 2^111
  have ht0_eq : (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)).toNat = X / 2 ^ 111 := by
    have hpart1 : ((w2 <<< 48) >>> 31).toNat = (w2.toNat % 2 ^ 16) * 2 ^ 17 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← pow_add]
      have h48 : (2 : Nat) ^ 48 = 2 ^ 17 * 2 ^ 31 := by rw [← pow_add]
      rw [h64, Nat.mul_mod_mul_right, h48, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have hpart2 : (w1 >>> 47).toNat = w1.toNat / 2 ^ 47 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpart2_lt : w1.toNat / 2 ^ 47 < 2 ^ 17 := by
      have h64 : (2 : Nat) ^ 64 = 2 ^ 17 * 2 ^ 47 := by rw [← pow_add]
      exact Nat.div_lt_of_lt_mul (by linarith [w1.isLt])
    rw [BitVec.toNat_or, hpart1, hpart2, Nat.or_comm]
    have hlor : (w1.toNat / 2 ^ 47) ||| ((w2.toNat % 2 ^ 16) * 2 ^ 17) =
        w1.toNat / 2 ^ 47 + (w2.toNat % 2 ^ 16) * 2 ^ 17 := by
      simpa only [Nat.shiftLeft_eq] using nat_lor_eq_add_of_shift (b := w2.toNat % 2 ^ 16) hpart2_lt
    rw [hlor]
    have h111 : (2 : Nat) ^ 111 = 2 ^ 64 * 2 ^ 47 := by rw [← pow_add]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 17 * 2 ^ 111 := by rw [← pow_add]
    have hXsplit : X = (w0.toNat + w1.toNat * 2 ^ 64) + (w2.toNat % 2 ^ 16) * 2 ^ 17 * 2 ^ 111 := by
      simp only [X]; rw [h128]; ring
    rw [hXsplit, Nat.add_mul_div_right _ _ (by positivity), h111, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add]
  have hM_lt : M < 2 ^ 64 := by
    exact htBarrettM_lt ly
  have hq_bv : rv64_mulhu (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)) (BitVec.ofNat 64 M) = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    rw [mulhu_toNat, ht0_eq, bv_ofNat_toNat_of_lt hM_lt, bv_ofNat_toNat_of_lt (by omega : q < 2 ^ 64)]
  -- Low 128 bits of q * N match (q * N_lo, mulhu(q, N_lo) + q * N_hi)
  have hN_lo : (BitVec.ofNat 64 (N % 2 ^ 64)).toNat = N % 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hN_hi : (BitVec.ofNat 64 (N / 2 ^ 64)).toNat = N / 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
  have hP_lo : BitVec.ofNat 64 q * BitVec.ofNat 64 (N % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), hN_lo, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hP_hi : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N % 2 ^ 64)) +
      BitVec.ofNat 64 q * BitVec.ofNat 64 (N / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, mulhu_toNat, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega),
      hN_lo, hN_hi, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have hNsp : N = N % 2 ^ 64 + (N / 2 ^ 64) * 2 ^ 64 := by linarith [Nat.div_add_mod N (2 ^ 64)]
    have hqN : q * N = q * (N % 2 ^ 64) + (q * (N / 2 ^ 64)) * 2 ^ 64 := by
      conv_lhs => rw [hNsp]
      ring
    rw [hqN, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hXlo : BitVec.ofNat 64 (X % 2 ^ 64) = w0 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by
      simp only [X]; rw [h128]; ring
    rw [hX1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w0.isLt]
  have hXhi : BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64) = w1 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by
      simp only [X]; rw [h128]; ring
    rw [hX1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w1.isLt]
  have hPR : q * N + R = X := Nat.add_sub_of_le hqlo
  obtain ⟨hR_lo, hR_hi⟩ := sub128_eq hPR hR128
  rw [hXlo] at hR_lo hR_hi
  rw [hXhi] at hR_hi
  have eQ : Q = BitVec.ofNat 64 q := hq_bv
  have ep : p0 = BitVec.ofNat 64 (q * N % 2 ^ 64) := by simp only [p0, eQ]; exact hP_lo
  refine ⟨q, R, hqlt, hPR, hRlt, h2N, eQ, by rw [ep]; exact hR_lo, ?_⟩
  simp only [b]
  rw [ep, eQ, hP_hi]; exact hR_hi

/-- One more subtraction. -/
theorem div_sub {N R : Nat} (h : N ≤ R) (hR : R < 2 ^ 128) :
    let r0 := BitVec.ofNat 64 (R % 2 ^ 64)
    let n0 := BitVec.ofNat 64 (N % 2 ^ 64)
    let b : Word := if r0.ult n0 = true then 1 else 0
    r0 - n0 = BitVec.ofNat 64 ((R - N) % 2 ^ 64) ∧ BitVec.ofNat 64 (R / 2 ^ 64) - BitVec.ofNat 64 (N / 2 ^ 64) - b = BitVec.ofNat 64 ((R - N) / 2 ^ 64) := by
  have h1 := sub128_eq (X := R) (P := N) (R := R - N) (by omega) (by omega)
  rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]) : R / 2 ^ 64 < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega) : N / 2 ^ 64 < 2 ^ 64)] at h1

/-! ### Blocks -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev constPC : Word := 0x1828#64
abbrev offerPC : Word := 0x185c#64
abbrev wordPC : Word := 0x18e4#64
abbrev divPC : Word := 0x1994#64
abbrev hitPC : Word := wordPC + 168
abbrev failPC : Word := wordPC + 172

abbrev uoP (i : Nat) : Word := offerPC + BitVec.ofNat 64 (4 * i)
abbrev uoC (i n : Nat) : List (BitVec 32) := (CODE_u_offer.drop i).take n
abbrev uwP (i : Nat) : Word := wordPC + BitVec.ofNat 64 (4 * i)


/-! ### Tools -/

theorem av {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hn) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

theorem ofN_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofN_dec {n : Nat} : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem tabE : 0x200000 ≤ MS_TAB_END := by decide
theorem numU {l : Nat} (hl : l < 4) : 1 ≤ htL l ∧ htL l ≤ 22 ∧ 2 ≤ htW l ∧ htW l ≤ 64 ∧ 0 < htCarryT l ∧ htCarryT l < 2 ^ 64 ∧
    K_HIT_144 * htCarryT l < 2 ^ 64 ∧ 0 < N_HTX l ∧ htV l ≤ 1000 := by
  interval_cases l <;> decide +kernel


/-- A hash call between steps. -/
theorem Amt.hashS {image : Image} {s u : MachineState} {q : Query} {k cyc K : Nat} {Q : MachineState → BitVec 256 → Nat → Nat → Prop} (st : Steps image s k cyc u)
    (hf : fetch image u = some (.base .ECALL)) (h5 : u.getReg .x5 = 0#64) (hv : hashArgumentsValid u = true) (hq : hashInput u = q) (hb : q.blocks = 1)
    (h : ∀ a, ∃ t j c κ, Steps image (writeHash u a) j c t ∧ k + 1 + j ≤ κ ∧ cyc + c ≤ κ ∧ κ ≤ K ∧ Q t a κ 1) : Amt image s (hQuery q) K Q := by
  have hk : k + 1 ≤ K := by obtain ⟨_, _, _, _, _, h1, _, h3, _⟩ := h 0; omega
  refine (SimRun.steps_then st ((SimRun.of_hash hf h5 hv hq).then_steps_var (M := K - k - 1) (Q := fun t a c => ∃ κ ≤ K, k + c.steps ≤ κ ∧
    cyc + c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + κ ∧ c.blocks = 1 ∧ Q t a κ 1) ?_)).conseq (by omega) ?_
  · rintro _ a _ ⟨rfl, rfl⟩ _
    obtain ⟨t, j, c, κ, h0, h1, h2, h3, h4⟩ := h a
    exact ⟨j, c, t, by omega, h0, κ, h3, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb, Nat.add_zero]; omega, by simp only [ExecCost.add, hb], h4⟩
  · rintro t a _ ⟨c, ⟨κ, h1, h2, h3, h4, h5⟩, _, rfl⟩ _
    refine ⟨κ, h1, h2, ?_, ?_⟩
    · simpa only [ExecCost.add, Nat.zero_add] using h3
    · simpa only [ExecCost.add, Nat.zero_add, h4] using h5

/-! ### Reading the coverage halfwords from the shared image -/

private theorem flat_at {α : Type} (f : α → List Byte) (w : Nat)
    (len : ∀ a, (f a).length = w) {i j : Nat} (hj : j < w)
    {xs : List α} {x : α} (e : xs[i]? = some x) :
    (xs.flatMap f)[w*i+j]? = (f x)[j]? := by
  induction xs generalizing i with
  | nil => simp at e
  | cons a xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp at e
      rw [e,Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [len]; exact hj)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [len,Nat.mul_succ]; omega), len,
        show w*(i+1)+j-w = w*i+j by rw [Nat.mul_succ]; omega]
      exact ih (by simpa using e)

private theorem flat_len {α : Type} (f : α → List Byte) (w : Nat)
    (len : ∀ a, (f a).length = w) (xs : List α) : (xs.flatMap f).length = w * xs.length := by
  induction xs <;> simp_all [Nat.mul_succ,Nat.add_comm]

def maskBase (l : Fin 4) := if l.val % 2 = 0 then RO_FOLD_EVEN else RO_FOLD_ODD
def maskRow (l : Fin 4) (i : Nat) := maskBase l + 4 * htW l * i
def maskValue (l : Fin 4) (i d : Nat) :=
  let r := S54F.package91 l
  foldPrefixMask r (r.plain+i) d

theorem mask_lt (l : Fin 4) (i d : Nat) : maskValue l i d < 2 ^ 16 := by
  have sm : (S54F.package91 l).m + 3 ≤ 16 := by fin_cases l <;> decide
  unfold maskValue
  dsimp only
  induction d with
  | zero => rw [foldPrefixMask]; decide
  | succ d ih =>
    rw [foldPrefixMask, Nat.one_shiftLeft]
    exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by decide)
      (lt_of_lt_of_le (((S54F.package91 l).earlier (Nat.le_add_right _ i) d).1) sm))

private theorem mask_bytes (l : Fin 4) (i d : Nat) (hi : i < 9) (hd : d < htW l) :
    let bs := paddedFoldTable (S54F.package91 l)
    let a := 4 * htW l * i + (4*d+2)
    bs[a]? = some (BitVec.ofNat 8 (maskValue l i d)) ∧
    bs[a+1]? = some (BitVec.ofNat 8 (maskValue l i d / 256)) := by
  let r := S54F.package91 l
  have row (j : Nat) : (foldTableRow r j).length = 4 * htW l := by
    unfold foldTableRow
    rw [flat_len _ 4 (fun _ => rfl),List.length_range]
    rfl
  have len : (foldTable r).length = 4 * htW l * 9 := by
    rw [foldTable,flat_len _ _ row,List.length_range]
  have atD (b : Nat) (hb : b = 2 ∨ b = 3) :
      (paddedFoldTable r)[4 * htW l * i + (4*d+b)]? =
      some (BitVec.ofNat 8 (if b = 2 then maskValue l i d else maskValue l i d / 256)) := by
    have le := Nat.mul_le_mul_left (4*htW l) (show i+1 ≤ 9 by omega)
    rw [Nat.mul_succ] at le
    rw [paddedFoldTable,List.getElem?_append_left (by rw [len]; omega),
      foldTable,flat_at _ _ row (by omega) (List.getElem?_range hi),foldTableRow,
      flat_at (j := b) _ 4 (by intro; rfl) (by omega) (List.getElem?_range (show d < htW r.layer from hd))]
    rcases hb with rfl | rfl <;> rfl
  dsimp only
  rw [Nat.add_assoc,Nat.add_assoc]
  exact ⟨atD 2 (.inl rfl),atD 3 (.inr rfl)⟩

private theorem half_bytes (w : Word) (j : Nat) (hj : j = 2 ∨ j = 6) :
    (extractHalfword w (j/2)).toNat =
      (extractByte w j).toNat + 256*(extractByte w (j+1)).toNat := by
  rcases hj with rfl | rfl <;>
    simp [extractHalfword,extractByte,BitVec.toNat_ushiftRight] <;> omega

private theorem data_half {s : MachineState} {bs : List Byte} {b a x : Nat}
    (mem : DataAt bs b s) (ba : b%8 = 0) (aa : a%4 = 2) (az : b+a < 2^64) (hx : x < 2^16)
    (lo : bs[a]? = some (BitVec.ofNat 8 x)) (hi : bs[a+1]? = some (BitVec.ofNat 8 (x/256))) :
    (s.getHalfword (BitVec.ofNat 64 (b+a))).toNat = x := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp lo
  have idx : a%8 = 2 ∨ a%8 = 6 := by omega
  have bh : (b+a)%8 = a%8 := by omega
  have ea : alignToDword (BitVec.ofNat 64 (b+a)) = BitVec.ofNat 64 (b+8*(a/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt az,bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [MachineState.getHalfword,ea,byteOffset_eq,bv_ofNat_toNat_of_lt az,bh,mem _ (by omega),
    half_bytes _ _ idx,extractByte_bytesToWordLE _ _ (by omega),extractByte_bytesToWordLE _ _ (by omega),
    List.getElem?_take, List.getElem?_take, if_pos (by omega),if_pos (by omega),
    List.getElem?_drop,List.getElem?_drop,← Nat.add_assoc,Nat.div_add_mod,lo,hi]
  simp only [Option.getD_some,BitVec.toNat_ofNat]
  omega

theorem mask_read {s : MachineState} (ro : Survive.RodataAt s) (l : Fin 4) (i d : Nat)
    (hi : i < 9) (hd : d < htW l) :
    (s.getHalfword (BitVec.ofNat 64 (maskRow l i + 4*d + 2))).toNat = maskValue l i d ∧
    (maskRow l i + 4*d + 2)%2 = 0 ∧ maskRow l i + 4*d + 4 ≤ MEMORY_BYTES := by
  have link : (maskBase l,paddedFoldTable (S54F.package91 l)) ∈ dataSections := by
    rw [maskBase,← foldTable_link]
    have h : 1-l.val%2 < dataSections.length := by fin_cases l <;> decide
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact List.getElem_mem _
  have g : maskBase l % 8 = 0 ∧ maskBase l + 4*htW l*9 ≤ MEMORY_BYTES := by
    fin_cases l <;> decide
  have le := Nat.mul_le_mul_left (4*htW l) (show i+1 ≤ 9 by omega)
  rw [Nat.mul_succ] at le
  have lim : MEMORY_BYTES = 2^24 := rfl
  have even := Nat.mul_mod_right 4 (htW l*i)
  rw [← Nat.mul_assoc] at even
  unfold maskRow
  refine ⟨?_,by omega,by omega⟩
  rw [Nat.add_assoc,Nat.add_assoc]
  exact data_half (ro.section link) g.1 (by omega) (by omega) (mask_lt l i d)
    (mask_bytes l i d hi hd).1 (mask_bytes l i d hi hd).2

theorem ubA (k : Nat) : BitVec.ofNat 64 UB + BitVec.ofNat 64 k = BitVec.ofNat 64 (UB + k) := (BitVec.ofNat_add ..).symm

/-- Registers of `u_const`. -/
def ucClob : List Reg := [.x5, .x6, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23]

theorem uc_sub (r : Reg) : r ∉ callerClob → r ≠ .x9 → r ≠ .x23 → r ∉ ucClob := by cases r <;> decide


def digitAddr (l : Fin 4) (i : Nat) := 0x1260 + 8*((S54F.package91 l).plain+i)
def allMask (l : Fin 4) := 2^((S54F.package91 l).m+3)-1

structure MaskRegs (s : MachineState) (l : Fin 4) (ds : List Nat) (i : Nat) : Prop where
  dig : s.getReg .x10 = BitVec.ofNat 64 (digitAddr l i)
  table : s.getReg .x11 = BitVec.ofNat 64 (maskRow l i)
  stride : s.getReg .x12 = BitVec.ofNat 64 (4 * htW l)
  target : s.getReg .x13 = BitVec.ofNat 64 (allMask l)
  count : s.getReg .x14 = BitVec.ofNat 64 (9-i)
  acc : s.getReg .x15 = BitVec.ofNat 64 (offerMask (S54F.package91 l) ds i)

theorem mask_add (l : Fin 4) (ds : List Nat) (i : Nat) :
    offerMask (S54F.package91 l) ds (i+1) = offerMask (S54F.package91 l) ds i |||
      maskValue l i (ds.getD ((S54F.package91 l).plain+i) 0) := by
  rw [offerMask,List.range_succ,List.foldl_append]
  rfl

theorem mask_small (l : Fin 4) (ds : List Nat) (i : Nat) :
    offerMask (S54F.package91 l) ds i < 2 ^ 16 := by
  induction i with
  | zero => change 0 < 2 ^ 16; decide
  | succ i ih => rw [mask_add]; exact Nat.or_lt_two_pow ih (mask_lt ..)

theorem xWords (ans : BitVec 256) : hWotsX ans =
    (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 + ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 := by
  unfold hWotsX
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem decodeU (l tgt : Nat) (ans : BitVec 256) : decodeHWotsTarget l tgt ans =
    if hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l ∧ hWotsX ans / N_HTX l % htCarryT l = tgt then some (unrankWots l (hWotsX ans % N_HTX l)) else none := by
  have hN := nHtx_pos l
  unfold decodeHWotsTarget decodeHWots
  by_cases h : hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l
  · simp only [if_pos ((Nat.div_lt_iff_lt_mul hN).mp h), h, true_and]
  · simp only [if_neg (fun h' => h ((Nat.div_lt_iff_lt_mul hN).mpr h')), h, false_and, if_false]

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

-- 2026-12-18, Kasimir. Adapted from the UOne blocks of PiHiker
-- in PR 1008, 95b69c39d6fd, originating in matejbester PR 974.
-- Transfer only the digit bounds needed by the repeated loads.

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Clipped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 8000
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2769.Machine.Survive ShrincsGolfCandidate.S2769.Machine.Survive.Link


open ShrincsGolfCandidate.S54F.Row.SelectorClip (r goodLimit)
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
def wordCode : List (BitVec 32) := [
  0x08113423#32, 0x068db503#32, 0x000e0593#32, 0x000e8613#32, 0x0f5050ef#32, 0x068db283#32,
  0x0182b303#32, 0x00137313#32, 0x02030463#32, 0x00001537#32, 0x2c050513#32, 0x00ff45b7#32,
  0x2a058593#32, 0x0d800613#32, 0x1ff00693#32, 0x00900713#32, 0x00000793#32, 0x0240006f#32,
  0x00001537#32, 0x2c850513#32, 0x00ff45b7#32, 0xc9058593#32, 0x0ac00613#32, 0x3ff00693#32,
  0x00900713#32, 0x00000793#32, 0x00053e03#32, 0x002e1e13#32, 0x00be0e33#32, 0x002e5303#32,
  0x0067e7b3#32, 0x00850513#32, 0x00c585b3#32, 0xfff70713#32, 0xfe0710e3#32, 0x00d78e63#32,
  0x078db283#32, 0x00028c63#32, 0xfff28293#32, 0x065dbc23#32, 0x08813083#32, 0xea1ff06f#32]


structure OfferAt (im : Image) : Prop where
  word : CodeAt im wordPC wordCode
variable {im : Image}
abbrev uwC (i n : Nat) : List (BitVec 32) := (wordCode.drop i).take n
theorem uw_steps (hc : OfferAt im) (i n : Nat) {r : Result} (h : symRun {} (uwC i n) (uwP i) 60 = some r) (hin : i + n ≤ wordCode.length) (s : MachineState)
    (hpc : s.pc = uwP i) (ho : r.obligs s) : Steps im s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub hc.word i n hin) s hpc ho

shrincs_block wB := symRun {} (uwC 1 4) (uwP 1) 60

shrincs_block wC := symRun {} (uwC 5 4) (uwP 5) 60
shrincs_block wEven := symRun {} (uwC 9 9) (uwP 9) 60
shrincs_block wOdd := symRun {} (uwC 18 8) (uwP 18) 60
shrincs_block wAddr := symRun {} (uwC 26 3) (uwP 26) 60
shrincs_block wNext := symRun {} (uwC 30 5) (uwP 30) 60
shrincs_block wH := symRun {} (uwC 35 1) (uwP 35) 60
theorem wB_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 1) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps im s 4 4 t ∧ t.pc = 0x71e8#64 ∧
    t.getReg .x1 = uwP 5 ∧ t.getReg .x10 = ub s 104 ∧ t.getReg .x11 = s.getReg .x28 ∧ t.getReg .x12 = s.getReg .x29 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_steps hc 1 4 wB (by decide) s hpc ?_, rfl, by simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, h27, ubA]
  all_goals simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

theorem mask_init (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 5)
    (l : Fin 4) (ds : List Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (hm : ub s 104 = wotsMetaAddress l) (ro : Survive.RodataAt s) :
    ∃ t k, k ≤ 13 ∧ Steps im s k k t ∧ t.pc = uwP 26 ∧ MaskRegs t l ds 0 ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = wotsMetaAddress l := hm
  have valid : accessValid (wotsMetaAddress l + 24#64) 8 = true := by fin_cases l <;> decide
  have sc : Steps im s 4 4 _ := uw_steps hc 5 4 wC (by decide) s hpc (by
    simp only [Result.obligs,wC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h27,hm',valid,true_and,and_true]
    decide)
  have pc : (wC.res.toState s).pc = if l.val % 2 = 0 then uwP 9 else uwP 18 := by
    simp only [Result.toState_pc,wC.res,E.eval,BinOp.eval,CmpOp.eval,h27,hm',(offer_meta ro l).len]
    fin_cases l <;> decide
  have rc : RegsPreserved callerClob s (wC.res.toState s) := SymState.regsPreserved rfl s _
  have mc : ∀ a, (wC.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize wC.res.toState s = u at *
  split at pc
  · next he =>
    have step : Steps im u 9 9 _ := uw_steps hc 9 9 wEven (by decide) u pc (by simp [Result.obligs,wEven.res,Oblig.all])
    have r : RegsPreserved callerClob u (wEven.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_,_,le_rfl,sc.trans step,by rfl,?_,fun a ha => (r a ha).trans (rc a ha),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (mc a)⟩
    fin_cases l <;> first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | exact absurd he (by decide)
  · next he =>
    have step : Steps im u 8 8 _ := uw_steps hc 18 8 wOdd (by decide) u pc (by simp [Result.obligs,wOdd.res,Oblig.all])
    have r : RegsPreserved callerClob u (wOdd.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_,_,by decide,sc.trans step,by rfl,?_,fun a ha => (r a ha).trans (rc a ha),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (mc a)⟩
    fin_cases l <;> first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | exact absurd he (by decide)

theorem mask_load (hc : OfferAt im) (s : MachineState) (hp : s.pc = uwP 26)
    {l : Fin 4} {ds : List Nat} {i : Nat} (hi : i < 9)
    (regs : MaskRegs s l ds i) (ro : Survive.RodataAt s) (dig : WDigs s ds (htL l))
    (valid : ∀ c < htL l, ds.getD c 0 < htW l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = uwP 30 ∧
      t.getReg .x6 = BitVec.ofNat 64 (maskValue l i (ds.getD ((S54F.package91 l).plain+i) 0)) ∧
      RegsPreserved [.x6,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let c := (S54F.package91 l).plain+i
  let d := ds.getD c 0
  have shape : (S54F.package91 l).size = htL l ∧ htL l ≤ 22 ∧ htW l ≤ 54 := by
    fin_cases l <;> decide
  have clt : c < (S54F.package91 l).size := Nat.add_lt_add_left hi _
  have small : d < htW l := valid c (by omega)
  have read : s.getMem (BitVec.ofNat 64 (digitAddr l i)) = BitVec.ofNat 64 d := by
    have h := dig c (by omega)
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,← BitVec.ofNat_add] at h
    exact h
  have good : accessValid (BitVec.ofNat 64 (digitAddr l i)) 8 = true := by
    change accessValid (BitVec.ofNat 64 (0x1260+8*c)) 8 = true
    exact av (by omega) (by omega)
  have sh : BitVec.ofNat 64 d <<< ((2#64).toNat % 64) = BitVec.ofNat 64 (4*d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq,show (2#64).toNat % 64 = 2 from rfl,Nat.mul_comm d]
    rfl
  have addr : Steps im s 3 3 _ := uw_steps hc 26 3 wAddr (by decide) s hp (by
    simp only [Result.obligs,wAddr.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,regs.dig,BitVec.add_zero,good,and_true])
  have ptr : (wAddr.res.toState s).getReg .x28 = BitVec.ofNat 64 (maskRow l i + 4*d) := by
    simp only [Result.toState_getReg,wAddr.res,RegFile.get,E.eval,BinOp.eval,regs.dig,regs.table,read,sh]
    rw [BitVec.add_comm,bv_ofNat_add]
  have pc : (wAddr.res.toState s).pc = uwP 29 := rfl
  have ra : RegsPreserved [.x28] s (wAddr.res.toState s) := SymState.regsPreserved rfl s _
  have ma : ∀ a, (wAddr.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize wAddr.res.toState s = u at *
  have hf : fetch im u = some (.base (.LHU .x6 .x28 2)) := by
    rw [CodeAt.fetch_at hc.word 29 0x002e5303#32 rfl u pc]; rfl
  obtain ⟨eq,al,lim⟩ := mask_read ro l i d hi small
  obtain ⟨t,run,pt,h6,rt,mt⟩ := Packed.loadHalf u hf
    (by rw [ptr]; exact (BitVec.ofNat_add ..).symm) al lim
  rw [MachineState.getHalfword,ma] at h6
  rw [MachineState.getHalfword] at eq
  rw [eq] at h6
  exact ⟨_,addr.trans run,by rw [pt,pc]; rfl,h6,ra.trans rt (by decide) (by decide),
    fun a => (mt a).trans (ma a)⟩

theorem mask_next (hc : OfferAt im) (s : MachineState) (hp : s.pc = uwP 30)
    {l : Fin 4} {ds : List Nat} {i : Nat} (hi : i < 9)
    (h : MaskRegs s l ds i)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (maskValue l i (ds.getD ((S54F.package91 l).plain+i) 0))) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if i+1 = 9 then uwP 35 else uwP 26) ∧
      MaskRegs t l ds (i+1) ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sub : BitVec.ofNat 64 (9-i) + 18446744073709551615#64 = BitVec.ofNat 64 (9-(i+1)) := by
    rw [show 9-i = (9-(i+1))+1 by omega,ofN_dec]
  refine ⟨_,uw_steps hc 30 5 wNext (by decide) s hp (by simp [Result.obligs,wNext.res,Oblig.all]),
    ?_,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_pc,wNext.res,E.eval,BinOp.eval,CmpOp.eval,h.count,sub,bne_iff_ne]
    by_cases hz : i+1 = 9
    · rw [if_pos hz,hz,if_neg (by decide)]; rfl
    · rw [if_neg hz,if_pos (ofN_ne (by omega) (by decide) (by omega : 9-(i+1) ≠ 0))]; rfl
  · constructor <;> simp only [Result.toState_getReg,wNext.res,RegFile.get,E.eval,BinOp.eval,
      h.dig,h.table,h.stride,h.target,h.count,h.acc,sub,h6,mask_add,BitVec.ofNat_or]
    · rw [bv_ofNat_add _ 8,show digitAddr l i + 8 = digitAddr l (i+1) by unfold digitAddr; omega]
    · rw [bv_ofNat_add,show maskRow l i + 4*htW l = maskRow l (i+1) by unfold maskRow; rw [Nat.mul_succ,Nat.add_assoc]]


theorem mask_loop (hc : OfferAt im) (s : MachineState) (hp : s.pc = uwP 26)
    {l : Fin 4} {ds : List Nat} (regs : MaskRegs s l ds 0)
    (ro : Survive.RodataAt s) (dig : WDigs s ds (htL l))
    (valid : ∀ c < htL l, ds.getD c 0 < htW l) (i : Nat) (hi : i ≤ 9) :
    ∃ t, Steps im s (9*i) (9*i) t ∧ t.pc = (if i = 9 then uwP 35 else uwP 26) ∧
      MaskRegs t l ds i ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  induction i with
  | zero => exact ⟨s,Steps.refl _,hp,regs,fun _ _ => rfl,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨u,su,pu,gu,ru,mu⟩ := ih (by omega)
    rw [if_neg (by omega)] at pu
    obtain ⟨v,sv,pv,v6,rv,mv⟩ := mask_load hc u pu hi gu
      (fun a ha => (mu _).trans (ro a ha)) (fun a ha => (mu _).trans (dig a ha)) valid
    have gv : MaskRegs v l ds i := by
      obtain ⟨r1,r2,r3,r4,r5,r6⟩ := gu
      constructor <;> rw [rv _ (by decide)] <;> assumption
    obtain ⟨t,st,pt,gt,rt,mt⟩ := mask_next hc v pv hi gv v6
    rw [Nat.mul_succ]
    exact ⟨_,su.trans (sv.trans st),pt,gt,ru.trans (rv.trans (c := callerClob) rt (by decide) (by decide)) (by decide) (by decide),
      fun a => ((mt a).trans (mv a)).trans (mu a)⟩

open ShrincsGolfCandidate.S54F
private theorem as_list (R : Row) (w : R.Vec) :
    (fun j => (List.ofFn w).getD j 0) = R.vec w := by
  funext j
  by_cases h : j < R.size
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h),
        List.getElem_ofFn,Row.vec,dif_pos h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none
      (show (List.ofFn w).length ≤ j by simpa using Nat.le_of_not_gt h),Row.vec,h]

theorem mask_run (hc : OfferAt im) (s : MachineState) (hp : s.pc = uwP 5)
    (rk : Nat) (hrk : rk < N_HTX 0)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = wotsMetaAddress 0)
    (ro : Survive.RodataAt s) (dig : WDigs s (HT0.digits rk) 21) :
    ∃ t k, k ≤ 95 ∧ Steps im s k k t ∧
      t.pc = (if decide (HT0.covered rk) then hitPC else uwP 36) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let l : Fin 4 := 0
  let ds := HT0.digits rk
  have he : (fun c => ds.getD c 0) = r.vec (HT0.vec rk) := as_list r _
  have ok : r.Valid (fun c => ds.getD c 0) := by
    rw [he]
    exact HT0.rank_valid rk hrk
  obtain ⟨u,k,hk,su,pu,gu,ru,mu⟩ := mask_init hc s hp l ds h27 hm ro
  obtain ⟨v,sv,pv,gv,rv,mv⟩ := mask_loop hc u pu gu (fun i hi => (mu _).trans (ro i hi))
    (fun i hi => (mu _).trans (dig i hi)) (fun c hc => (ok.1 c hc).trans_le (Nat.sub_le _ _)) 9 le_rfl
  rw [if_pos rfl] at pv
  have st : Steps im v 1 1 _ := uw_steps hc 35 1 wH (by decide) v pv (by simp [Result.obligs,wH.res,Oblig.all])
  have rt : RegsPreserved callerClob v (wH.res.toState v) := SymState.regsPreserved rfl v _
  refine ⟨_,_,by omega,(su.trans sv).trans st,?_,fun a ha => ((rt a ha).trans (rv a ha)).trans (ru a ha),
    fun a => ((SymState.memEq_of_nil rfl v _ a).trans (mv a)).trans (mu a)⟩
  have e : BitVec.ofNat 64 (offerMask (S54F.package91 l) ds 9) =
      BitVec.ofNat 64 (allMask l) ↔ decide (HT0.covered rk) = true := by
    have mask : offerMask (S54F.package91 l) ds 9 = allMask l ↔ HT0.covered rk := by
      have hh := offerMask_covers r ds ok
      rw [he] at hh
      have em : offerMask (S54F.package91 l) ds 9 = offerMask r ds 9 := by
        apply Nat.eq_of_testBit_eq
        intro j
        apply Bool.eq_iff_iff.mpr
        rw [offerMask_bit, offerMask_bit]
        exact Iff.rfl
      rw [em]
      exact hh
    rw [decide_eq_true_eq,← mask]
    have big : allMask l < 2 ^ 64 := by decide
    have small := mask_small l ds 9
    exact ⟨fun h => Classical.byContradiction fun ne => ofN_ne (lt_trans small (by decide)) big ne h,congrArg (BitVec.ofNat 64)⟩
  simp only [Result.toState_pc,wH.res,E.eval,CmpOp.eval,gv.acc,gv.target,beq_iff_eq,e]
  split <;> rfl


end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Clipped

-- 2026-12-18, Kasimir. Dispatch, decode and test the HT0 signer word.
-- The other layers retain the ordinary WotsDp entry from PR 1008,
-- 95b69c39d6fd. Its mask loop and stack convention originate in UOne.

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Clipped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (goodLimit)
open WDp.Dual (entryPC metaBase low high)
open Survive (wotsMetaAddress DataAt)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {image : Image}

structure Installed (image : Image) : Prop where
  gate : CodeAt image Mid.Clip.pc Mid.Clip.code
  routines : WDp.Dual.At image 0x7148#64
  first : CodeAt image (entryPC 0x7148#64) WDp.Dual.entry

theorem dispatch_decode (hc : Installed image)
    (s : MachineState) (hp : s.pc = Mid.Clip.pc) (h1 : s.getReg .x1 = uwP 5)
    (hx : s.getReg .x10 = wotsMetaAddress 0)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt WDp.Dual.tables metaBase s) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10846 ∧ cyc ≤ 13635 ∧ Steps image s k cyc t ∧
      t.pc = (if i < goodLimit then uwP 5 else uwP 36) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260,0x1308), stk s 64] s t ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨u,k,hk,e,p,x,r,m⟩ := Mid.Clip.clipped hc.gate s hp h1 hx i hi hm h11 h12
  have sp := r .x2 (by decide)
  have st : StackOK u 64 := by unfold StackOK at hsp ⊢; rw [sp]; exact hsp
  have dat : DataAt WDp.Dual.tables metaBase u := fun j hj => (m _).trans (hd j hj)
  obtain ⟨ha,hb⟩ := WDp.Dual.split_loaded (a := WDp.Dual.metadata) (b := WDp.Dual.block)
    dat (by rw [WDp.Dual.metadata_len])
  rw [WDp.Dual.metadata_len] at hb
  obtain ⟨v,n,c,hn,hc',f,⟨q,y,g⟩,d⟩ := WDp.Dual.decoded hc.routines hc.first u p i hi
    st (by rw [sp]; exact hlo) ha hb ((r _ (by decide)).trans h11) ((r _ (by decide)).trans h12)
  have st' : stk u 64 = stk s 64 := by unfold stk; rw [sp]
  rw [st'] at g
  refine ⟨v,_,_,by omega,by omega,e.trans f,?_,r.trans y (by decide) (by decide),
    fun a h => (g a h).trans (m a),d⟩
  rw [q,x]
  split <;> rfl

theorem next_mask (ho : OfferAt image) (s : MachineState)
    (i : Nat) (hi : i < N_HTX 0)
    (hp : s.pc = if i < goodLimit then uwP 5 else uwP 36)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = wotsMetaAddress 0)
    (ro : Survive.RodataAt s) (dig : WDigs s (HT0.digits i) 21) :
    ∃ t k, k ≤ 95 ∧ Steps image s k k t ∧
      t.pc = (if HT0.pass i then hitPC else uwP 36) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  by_cases cut : i < goodLimit
  · rw [if_pos cut] at hp
    obtain ⟨t,k,hk,e,p,r,m⟩ := mask_run ho s hp i hi h27 hm ro dig
    refine ⟨t,k,hk,e,?_,r,m⟩
    simpa only [HT0.pass,cut,true_and,decide_eq_true_eq] using p
  · have no : ¬ HT0.pass i := fun h => cut h.1
    rw [if_neg cut] at hp
    exact ⟨s,0,by decide,Steps.refl _,by rw [if_neg no]; exact hp,fun _ _ => rfl,fun _ => rfl⟩

theorem accept_run (hc : Installed image) (ho : OfferAt image)
    (s : MachineState) (hp : s.pc = Mid.Clip.pc) (h1 : s.getReg .x1 = uwP 5)
    (hx : s.getReg .x10 = wotsMetaAddress 0)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt WDp.Dual.tables metaBase s) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (frame : ∀ t, MemEqOutside [(0x1260,0x1308),stk s 64] s t →
      ub t 104 = wotsMetaAddress 0 ∧ Survive.RodataAt t) :
    ∃ t k cyc, k ≤ 10941 ∧ cyc ≤ 13730 ∧ Steps image s k cyc t ∧
      t.pc = (if HT0.pass i then hitPC else uwP 36) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260,0x1308), stk s 64] s t ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨u,k,c,hk,hl,e,p,r,m,d⟩ := dispatch_decode hc s hp h1 hx i hi hsp hlo hd hm h11 h12
  obtain ⟨a,b⟩ := frame u m
  obtain ⟨v,n,hn,f,q,y,g⟩ := next_mask ho u i hi p ((r _ (by decide)).trans h27) a b d
  exact ⟨v,_,_,by omega,by omega,e.trans f,q,fun x h => (y x h).trans (r x h),
    fun x h => (g x).trans (m x h),fun j hj => (g _).trans (d j hj)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Clipped

-- 2026-12-18, Kasimir. One contract for all four signing catalogues.
-- Mask loop proof adapted from UOne by PiHiker, PR 1008,
-- 95b69c39d6fd, originating in matejbester PR 974.

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Clipped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link
open WDp.Dual (metaBase low high)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {im : Image}

def word (l i : Nat) := if l = 0 then HT0.digits i else unrankWots l i
def admitWord (l : Nat) (ds : List Nat) := if l = 0 then HT0.accepted ds else skipOK l ds

def readTarget (l t : Nat) (a : BitVec 256) :=
  if l = 0 then HT0.checked t a else decodeHWotsTarget l t a

private theorem retest {P Q : Prop} [Decidable P] [Decidable Q] {α : Type} {x y : α}
    (eq : P ↔ Q) : (if P then x else y) = (if Q then x else y) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (eq.mp hp)]
  · rw [if_neg hp,if_neg (mt eq.mpr hp)]

theorem read_eq (l t : Nat) (a : BitVec 256) :
    readTarget l t a =
      if hWotsX a / N_HTX l < K_HIT_144 * htCarryT l ∧ hWotsX a / N_HTX l % htCarryT l = t
      then some (word l (hWotsX a % N_HTX l)) else none := by
  by_cases e : l = 0
  · subst l
    have h := nHtx_pos 0
    rw [readTarget,if_pos rfl,HT0.checked_eq]
    simp only [word,if_true]
    exact retest (and_congr (Nat.div_lt_iff_lt_mul h).symm Iff.rfl)
  · simp only [readTarget,word,e,if_false,decodeU]

theorem mask_upper (hc : OfferAt im) (s : MachineState) (hp : s.pc = uwP 5)
    (l : Fin 4) (rk : Nat) (hrk : rk < N_HTX l)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = wotsMetaAddress l)
    (ro : Survive.RodataAt s) (dig : WDigs s (unrankWots l rk) (htL l)) :
    ∃ t k, k ≤ 95 ∧ Steps im s k k t ∧
      t.pc = (if skipOK l (unrankWots l rk) then hitPC else uwP 36) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let ds := unrankWots l rk
  obtain ⟨u,k,hk,su,pu,gu,ru,mu⟩ := mask_init hc s hp l ds h27 hm ro
  have v0 := ((wotsOK_iff l _).mp (Bud.unrankWots_ok l.isLt hrk)).2
  have sh : (S54F.package91 l).size = htL l := by fin_cases l <;> decide
  obtain ⟨v,sv,pv,gv,rv,mv⟩ := mask_loop hc u pu gu (fun i hi => (mu _).trans (ro i hi))
    (fun i hi => (mu _).trans (dig i hi))
    (fun i hi => (v0.1 i (by rw [sh];exact hi)).trans_le (Nat.sub_le _ _)) 9 le_rfl
  rw [if_pos rfl] at pv
  have st : Steps im v 1 1 _ := uw_steps hc 35 1 wH (by decide) v pv (by simp [Result.obligs,wH.res,Oblig.all])
  have rt : RegsPreserved callerClob v (wH.res.toState v) := SymState.regsPreserved rfl v _
  refine ⟨_,_,by omega,(su.trans sv).trans st,?_,fun a ha => ((rt a ha).trans (rv a ha)).trans (ru a ha),
    fun a => ((SymState.memEq_of_nil rfl v _ a).trans (mv a)).trans (mu a)⟩
  have e : BitVec.ofNat 64 (offerMask (S54F.package91 l) ds 9) =
      BitVec.ofNat 64 (allMask l) ↔ skipOK l (unrankWots l rk) = true := by
    rw [← offerMask_skip l rk hrk]
    have big : allMask l < 2 ^ 64 := by fin_cases l <;> decide
    have small := mask_small l ds 9
    exact ⟨fun h => Classical.byContradiction fun ne => ofN_ne (lt_trans small (by decide)) big ne h,congrArg (BitVec.ofNat 64)⟩
  simp only [Result.toState_pc,wH.res,E.eval,CmpOp.eval,gv.acc,gv.target,beq_iff_eq,e]
  split <;> rfl

private theorem choose_pc (f : List Nat → Bool) (x : List Nat) (P : Prop) [Decidable P]
    (e : f x = true ↔ P) :
    (if f x then hitPC else uwP 36) = if P then hitPC else uwP 36 := by
  simp only [e]

private theorem zero_pc (i : Nat) (hi : i < N_HTX 0) :
    (if admitWord 0 (word 0 i) then hitPC else uwP 36) = if HT0.pass i then hitPC else uwP 36 := by
  rw [admitWord,if_pos rfl,word,if_pos rfl]
  exact choose_pc HT0.accepted _ _ (HT0.accepted_iff i hi)

theorem decode_all (hc : Installed im) (hu : Survive.WotsAt im divPC) (ho : OfferAt im)
    (l : Fin 4) (s : MachineState) (hp : s.pc = Mid.Clip.pc) (h1 : s.getReg .x1 = uwP 5)
    (hx : s.getReg .x10 = wotsMetaAddress l)
    (i : Nat) (hi : i < N_HTX l)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt WDp.Dual.tables metaBase s) (hm : Mid.Clip.Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hr : Survive.RodataAt s)
    (frame : ∀ t, MemEqOutside [(0x1260,0x1260+8*htL l),stk s 64] s t →
      ub t 104 = wotsMetaAddress l ∧ Survive.RodataAt t) :
    ∃ t k cyc, k ≤ 13100 ∧ cyc ≤ 13730 ∧ Steps im s k cyc t ∧
      t.pc = (if admitWord l (word l i) then hitPC else uwP 36) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260,0x1260+8*htL l), stk s 64] s t ∧ WDigs t (word l i) (htL l) := by
  by_cases e : l.val = 0
  · have eq : l = 0 := Fin.ext e
    subst l
    obtain ⟨u,k,c,hk,hl,z,p,r,m,d⟩ := accept_run hc ho s hp h1 hx i hi hsp hlo hd hm h11 h12 h27 frame
    refine ⟨u,k,c,by omega,hl,z,?_,r,m,d⟩
    exact p.trans (zero_pc i hi).symm
  · have H : (wotsMetaAddress l).toNat % 8 = 0 ∧ RO_FOLD_ODD ≤ (wotsMetaAddress l).toNat ∧
        (wotsMetaAddress l).toNat + 128 ≤ MEMORY_BYTES := by fin_cases l <;> decide
    obtain ⟨u,z,pu,ru,mu⟩ := Mid.Clip.higher hc.gate s hp l e hx
    have sp := ru .x2 (by decide)
    have st : StackOK u 48 := by
      unfold StackOK
      rw [sp]
      exact ⟨hsp.1,le_trans (by decide : 0x200000+48 ≤ 0x200000+64) hsp.2.1,hsp.2.2⟩
    have lo : (u.getReg .x2).toNat ≤ RO_FOLD_ODD := by rw [sp]; exact hlo.trans (by decide)
    have ro : Survive.RodataAt u := fun j hj => (mu _).trans (hr j hj)
    obtain ⟨v,k,c,hk,hl,f,⟨q,y,g⟩,d⟩ := unrankWots_spec hu u pu l.val i _ l.isLt hi
      (ro.wotsMeta l) H.1 (lo.trans H.2.1) H.2.2 lo (ro.wotsTables l) st
      ((ru _ (by decide)).trans hx) ((ru _ (by decide)).trans h11) ((ru _ (by decide)).trans h12)
    have m : MemEqOutside [(0x1260,0x1260+8*htL l),stk s 64] s v := by
      intro a ha
      refine (g _ ?_).trans (mu a)
      simp only [stk,sp,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
      omega
    obtain ⟨a,b⟩ := frame v m
    rw [ru .x1 (by decide),h1,show uwP 5 &&& ~~~1#64 = uwP 5 by decide] at q
    obtain ⟨w,n,hn,z',p',r',g'⟩ := mask_upper ho v q l i hi
      ((y _ (by decide)).trans ((ru _ (by decide)).trans h27)) a b d
    simp only [word,admitWord,e,if_false]
    exact ⟨w,_,_,by omega,by omega,(z.trans f).trans z',p',
      fun x h => ((r' x h).trans (y x h)).trans (ru.mono (c₂ := callerClob) (by decide) x h),
      fun x h => (g' x).trans (m x h),fun j hj => (g' _).trans (d j hj)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Clipped

-- 2026-12-18, Kasimir. One complete offer with HT0 rank clipping.
-- Adapted from UOne and UOffer by PiHiker in PR 1008, 95b69c39d6fd,
-- originating in matejbester PR 974. The original Barrett estimate,
-- conversion and register conventions are retained.

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 8000
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2769.Machine.Survive ShrincsGolfCandidate.S2769.Machine.Survive.Link


set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def offR64 (F pt : Nat) : List (Nat × Nat) := [(pt, pt + 16), (UB + 64, UB + 96), (UB + 120, UB + 128), (0x1260, 0x1310), (F - 64, F), (F + 136, F + 144)]

structure OfferAt (im : Image) : Prop where
  init : CodeAt im constPC CODE_u_const
  offer : CodeAt im offerPC CODE_u_offer
  word : CodeAt im wordPC Clipped.wordCode
  clipped : Clipped.Installed im
  unrank : Survive.WotsAt im divPC

variable {im : Image}

abbrev uwC (i n : Nat) : List (BitVec 32) := (Clipped.wordCode.drop i).take n
theorem uo_steps (hc : OfferAt im) (i n : Nat) {r : Result} (h : symRun {} (uoC i n) (uoP i) 60 = some r) (hin : i + n ≤ CODE_u_offer.length) (s : MachineState)
    (hpc : s.pc = uoP i) (ho : r.obligs s) : Steps im s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub hc.offer i n hin) s hpc ho
theorem uw_steps (hc : OfferAt im) (i n : Nat) {r : Result} (h : symRun {} (uwC i n) (uwP i) 60 = some r) (hin : i + n ≤ Clipped.wordCode.length) (s : MachineState)
    (hpc : s.pc = uwP i) (ho : r.obligs s) : Steps im s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub hc.word i n hin) s hpc ho

shrincs_block oA := symRun {} (uoC 0 5) (uoP 0) 60
shrincs_block oB := symRun {} (uoC 6 17) (uoP 6) 60
shrincs_block oC := symRun {} (uoC 23 1) (uoP 23) 60
shrincs_block oD := symRun {} (uoC 24 1) (uoP 24) 60
shrincs_block oE := symRun {} (uoC 25 5) (uoP 25) 60
shrincs_block oG := symRun {} (uoC 30 1) (uoP 30) 60
shrincs_block oH := symRun {} (uoC 31 2) (uoP 31) 60
shrincs_block wA := symRun {} (uwC 0 1) (uwP 0) 60
shrincs_block wI := symRun {} (uwC 36 2) (uwP 36) 60
shrincs_block wJ := symRun {} (uwC 38 2) (uwP 38) 60
shrincs_block wK := symRun {} (uwC 40 2) (uwP 40) 60
shrincs_block kA := symRun {} (CODE_u_const.take 12) constPC 60

structure OfferFix (U : Up) (s : MachineState) : Prop where
  hd : ub s 0 = BitVec.ofNat 64 (TAG_H_WOTS + U.y * 2 ^ 8 + U.lf * 2 ^ 12)
  tree : ub s 8 = BitVec.ofNat 64 U.tree
  z6 : ub s 48 = 0#64
  z7 : ub s 56 = 0#64
  cr : ub s 96 = BitVec.ofNat 64 U.cr
  m : ub s 104 = BitVec.ofNat 64 U.m
  addr : U.m = RO_META + 128 * U.y
  ro : Survive.RodataAt s
  tables : DataAt WDp.Dual.tables WDp.Dual.metaBase s
  clip : Mid.Clip.Loaded s

theorem OfferFix.frame {U : Up} {F pt : Nat} {s t : MachineState} (_hU : UpOK U) (h : OfferFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32) (hF : MS_TAB_END + 64 ≤ F) (hF2 : F + 144 ≤ WDp.Dual.metaBase)
    (hm : MemEqOutside (offR64 F pt) s t) : OfferFix U t := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have lim : RO_FOLD_ODD < 2 ^ 64 := by decide
  have g : ∀ n, (n < 0x1260 ∨ UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 120) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have fixed (a : Word) (ha : WDp.Dual.metaBase ≤ a.toNat) : t.getMem a = s.getMem a := hm a (by
    simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega)
  refine ⟨(g _ (by omega)).trans h.hd, (g _ (by omega)).trans h.tree,
    (g _ (by omega)).trans h.z6, (g _ (by omega)).trans h.z7, (g _ (by omega)).trans h.cr,
    (g _ (by omega)).trans h.m, h.addr, ?_, ?_,
    (fixed _ (by decide)).trans h.clip.1,(fixed _ (by decide)).trans h.clip.2⟩
  · apply ro_frame h.ro hm
    have e : WDp.Dual.metaBase ≤ RO_FOLD_ODD := by decide
    simp only [offR64,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro j hj
    rw [WDp.Dual.lengths.2.1] at hj
    have small : WDp.Dual.metaBase < 2 ^ 24 := by decide
    rw [fixed _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact h.tables j (by rw [WDp.Dual.lengths.2.1]; exact hj)

theorem oA_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uoP 0) (pt e : Nat) (h16 : s.getReg .x16 = BitVec.ofNat 64 pt) (h21 : s.getReg .x21 = BitVec.ofNat 64 e)
    (hp : pt % 8 = 0 ∧ pt + 16 ≤ 2 ^ 24) (he : e % 8 = 0 ∧ e + 16 ≤ 2 ^ 24) : ∃ t, Steps im s 5 5 t ∧ t.pc = uoP 5 ∧
    t.getReg .x26 = s.getReg .x26 + 18446744073709551615#64 ∧ RegsPreserved [.x26, .x28, .x29] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (pt + 8) then s.getMem (BitVec.ofNat 64 (e + 8)) else if a = BitVec.ofNat 64 pt then s.getMem (BitVec.ofNat 64 e) else s.getMem a := by
  have e1 : BitVec.ofNat 64 pt + 8#64 = BitVec.ofNat 64 (pt + 8) := (BitVec.ofNat_add ..).symm
  have e2 : BitVec.ofNat 64 e + 8#64 = BitVec.ofNat 64 (e + 8) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uo_steps hc 0 5 oA (by decide) s hpc ?_, by simp only [Result.toState_pc, oA.res, E.eval]; decide, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligs, oA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16, h21, e1, e2, BitVec.add_zero, av hp.1 (by omega), av he.1 (by omega),
      av (n := pt + 8) (by omega) (by omega), av (n := e + 8) (by omega) (by omega), and_true]
  · rw [← e1, ← e2, ← h16, ← h21, ← BitVec.add_zero (s.getReg .x16), BitVec.add_zero (s.getReg .x16)]
    have : (oA.res.toState s).getMem a = if a = s.getReg .x16 + 8#64 then s.getMem (s.getReg .x21 + 8#64) else if a = s.getReg .x16 + 0#64 then s.getMem (s.getReg .x21) else s.getMem a := rfl
    rwa [BitVec.add_zero] at this

theorem div_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uoP 6) (ly A : Nat) (w0 w1 w2 : Word) (h12 : s.getReg .x12 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 24 ≤ 2 ^ 24)
    (m0 : s.getMem (BitVec.ofNat 64 A) = w0) (m1 : s.getMem (BitVec.ofNat 64 (A + 8)) = w1) (m2 : s.getMem (BitVec.ofNat 64 (A + 16)) = w2)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) (h14 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps im s k c t ∧ t.pc = uoP 30 ∧ X / N_HTX ly < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N_HTX ly) ∧
      t.getReg .x28 = BitVec.ofNat 64 (X % N_HTX ly % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N_HTX ly / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro X
  obtain ⟨q, R, hq, hX, hR, hN, eQ, er0, er1⟩ := div_est ly w0 w1 w2
  have hX : q * N_HTX ly + R = X := hX
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := (BitVec.ofNat_add ..).symm
  have e16 : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 16) := (BitVec.ofNat_add ..).symm
  have hNp := nHtx_pos ly
  set N := N_HTX ly
  have sB := uo_steps hc 6 17 oB (by decide) s hpc (by
    simp only [Result.obligs, oB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, e8, e16, BitVec.add_zero, av hA.1 (by omega),
      av (n := A + 8) (by omega) (by omega), av (n := A + 16) (by omega) (by omega), and_true])
  have u30 : (oB.res.toState s).getReg .x30 = BitVec.ofNat 64 q := by
    simp only [Result.toState_getReg, oB.res, RegFile.get, E.eval, BinOp.eval, h12, h15, e8, e16, m1, m2]; exact eQ
  have u28 : (oB.res.toState s).getReg .x28 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [Result.toState_getReg, oB.res, RegFile.get, E.eval, BinOp.eval, h12, h13, h15, e8, e16, m0, m1, m2]; exact er0
  have u29 : (oB.res.toState s).getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [Result.toState_getReg, oB.res, RegFile.get, E.eval, BinOp.eval, h12, h13, h14, h15, e8, e16, m0, m1, m2]; exact er1
  have up : (oB.res.toState s).pc = if (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N / 2 ^ 64)) = true then uoP 30 else uoP 23 := by
    rw [← u29, ← h14]; exact congrArg₂ (ite _) (by simp only [E.eval]; decide) (by simp only [E.eval]; decide)
  have ur : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s (oB.res.toState s) := SymState.regsPreserved rfl s _
  have um : ∀ a, (oB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sB : Steps im s 17 29 (oB.res.toState s) := sB
  generalize oB.res.toState s = u at *
  have hRh : R / 2 ^ 64 < 2 ^ 64 := by omega
  have hNh : N / 2 ^ 64 < 2 ^ 64 := by omega
  have hRl : R % 2 ^ 64 < 2 ^ 64 := by omega
  have hNl : N % 2 ^ 64 < 2 ^ 64 := by omega
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hRh, bv_ofNat_toNat_of_lt hNh, decide_eq_true_eq] at up
  have fin : ∀ (qF RF : Nat), RF < N → qF * N + RF = X → X / N = qF ∧ X % N = RF := fun qF RF h h' => by
    have : X = N * qF + RF := by rw [← h', Nat.mul_comm]
    exact ⟨by rw [this, Nat.mul_add_div hNp, Nat.div_eq_of_lt h, Nat.add_zero], by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
  -- no subtraction
  have small : ∀ (v : MachineState) (k c : Nat), R < N → k ≤ 24 → c ≤ 36 → Steps im s k c v → v.pc = uoP 30 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps im s k c t ∧ t.pc = uoP 30 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    fun v k c h hk hcy sv pv rv mv => by
      obtain ⟨f1, f2⟩ := fin q R h hX
      exact ⟨v, k, c, hk, hcy, sv, pv, by omega, by rw [rv, u30, f1], by rw [rv, u28, f2], by rw [rv, u29, f2], fun r hr => (rv r).trans (ur r hr), fun a => (mv a).trans (um a)⟩
  have big : ∀ (v : MachineState) (k c : Nat), N ≤ R → k ≤ 19 → c ≤ 31 → Steps im s k c v → v.pc = uoP 25 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps im s k c t ∧ t.pc = uoP 30 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := fun v k c h hk hcy sv pv rv mv => by
    obtain ⟨f1, f2⟩ := fin (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    obtain ⟨d0, d1⟩ := div_sub h (by omega)
    have v28 := (rv .x28).trans u28
    have v29 := (rv .x29).trans u29
    have v30 := (rv .x30).trans u30
    have v13 := ((rv .x13).trans (ur _ (by decide))).trans h13
    have v14 := ((rv .x14).trans (ur _ (by decide))).trans h14
    have sE : Steps im v 5 5 _ := uo_steps hc 25 5 oE (by decide) v pv (by simp [Result.obligs, oE.res, Oblig.all])
    have rE : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] v (oE.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_, _, _, by omega, by omega, sv.trans sE, by simp only [Result.toState_pc, oE.res, E.eval]; decide, by omega, ?_, ?_, ?_,
      fun r hr => (rE r hr).trans ((rv r).trans (ur r hr)), fun a => (SymState.memEq_of_nil rfl v _ a).trans ((mv a).trans (um a))⟩
    · simp only [Result.toState_getReg, oE.res, RegFile.get, E.eval, BinOp.eval, v30, f1]; exact (BitVec.ofNat_add ..).symm
    · simp only [Result.toState_getReg, oE.res, RegFile.get, E.eval, BinOp.eval, v28, v13, f2]; exact d0
    · simp only [Result.toState_getReg, oE.res, RegFile.get, E.eval, BinOp.eval, v28, v29, v13, v14, f2]; exact d1
  by_cases c1 : R / 2 ^ 64 < N / 2 ^ 64
  · rw [if_pos c1] at up
    exact small u 17 29 (by omega) (by decide) (by decide) sB up (fun _ => rfl) fun _ => rfl
  rw [if_neg c1] at up
  have sC : Steps im u 1 1 _ := uo_steps hc 23 1 oC (by decide) u up (by simp [Result.obligs, oC.res, Oblig.all])
  have pC : (oC.res.toState u).pc = if R / 2 ^ 64 = N / 2 ^ 64 then uoP 24 else uoP 25 := by
    have h14' := (ur .x14 (by decide)).trans h14
    simp only [Result.toState_pc, oC.res, E.eval, CmpOp.eval, u29, h14', bne_iff_ne]
    by_cases c2 : R / 2 ^ 64 = N / 2 ^ 64
    · rw [if_pos c2, if_neg (by rw [c2]; exact fun h => h rfl)]; decide
    · rw [if_neg c2, if_pos (ofN_ne hRh hNh c2)]; decide
  have rC : ∀ r, (oC.res.toState u).getReg r = u.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u _ r (by simp)
  have mC : ∀ a, (oC.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize oC.res.toState u = v at *
  by_cases c2 : R / 2 ^ 64 = N / 2 ^ 64
  · rw [if_pos c2] at pC
    have sD : Steps im v 1 1 _ := uo_steps hc 24 1 oD (by decide) v pC (by simp [Result.obligs, oD.res, Oblig.all])
    have pD : (oD.res.toState v).pc = if R % 2 ^ 64 < N % 2 ^ 64 then uoP 30 else uoP 25 := by
      have h13' := ((rC .x13).trans (ur .x13 (by decide))).trans h13
      simp only [Result.toState_pc, oD.res, E.eval, CmpOp.eval, (rC .x28).trans u28, h13', BitVec.ult, bv_ofNat_toNat_of_lt hRl, bv_ofNat_toNat_of_lt hNl, decide_eq_true_eq]
      by_cases c3 : R % 2 ^ 64 < N % 2 ^ 64
      · rw [if_pos c3, if_pos c3]; decide
      · rw [if_neg c3, if_neg c3]; decide
    have rD : ∀ r, (oD.res.toState v).getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
    have mD : ∀ a, (oD.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
    generalize oD.res.toState v = w at *
    by_cases c3 : R % 2 ^ 64 < N % 2 ^ 64
    · rw [if_pos c3] at pD
      exact small w 19 31 (by omega) (by decide) (by decide) ((sB.trans sC).trans sD) pD (fun r => (rD r).trans (rC r)) fun a => (mD a).trans (mC a)
    · rw [if_neg c3] at pD
      exact big w 19 31 (by omega) (by decide) (by decide) ((sB.trans sC).trans sD) pD (fun r => (rD r).trans (rC r)) fun a => (mD a).trans (mC a)
  · rw [if_neg c2] at pC
    exact big v 18 30 (by omega) (by decide) (by decide) (sB.trans sC) pC rC mC

/-- The two tests of the quotient `Q`. -/
theorem test_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uoP 30) (Q lim T cr : Nat) (hQ : Q < 2 ^ 64) (hl : lim < 2 ^ 64) (hT : 0 < T ∧ T < 2 ^ 64) (hcr : cr < 2 ^ 64)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h9 : s.getReg .x9 = BitVec.ofNat 64 lim) (h23 : s.getReg .x23 = BitVec.ofNat 64 T) (h17 : s.getReg .x17 = BitVec.ofNat 64 cr) :
    ∃ t k c, k ≤ 3 ∧ c ≤ 6 ∧ Steps im s k c t ∧ t.pc = (if Q < lim ∧ Q % T = cr then uwP 0 else uoP 33) ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sG : Steps im s 1 1 _ := uo_steps hc 30 1 oG (by decide) s hpc (by simp [Result.obligs, oG.res, Oblig.all])
  have pG : (oG.res.toState s).pc = if Q < lim then uoP 31 else uoP 33 := by
    simp only [Result.toState_pc, oG.res, E.eval, CmpOp.eval, h30, h9, BitVec.ult, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hl]
    by_cases c : Q < lim
    · rw [if_pos c, if_neg (by simp [c])]; decide
    · rw [if_neg c, if_pos (by simp [c])]; decide
  have rG : ∀ r, (oG.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mG : ∀ a, (oG.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize oG.res.toState s = u at *
  by_cases c : Q < lim
  · rw [if_pos c] at pG
    have sH : Steps im u 2 5 _ := uo_steps hc 31 2 oH (by decide) u pG (by simp [Result.obligs, oH.res, Oblig.all])
    refine ⟨_, 3, 6, le_rfl, le_rfl, sG.trans sH, ?_, fun r hr => (SymState.regsPreserved (clob := [.x6]) rfl u _ r hr).trans (rG r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mG a)⟩
    have hr : rv64_remu (BitVec.ofNat 64 Q) (BitVec.ofNat 64 T) = BitVec.ofNat 64 (Q % T) := by
      unfold rv64_remu
      rw [if_neg (by simpa using ofN_ne hT.2 (by decide) (by omega : T ≠ 0))]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hT.2, bv_ofNat_toNat_of_lt ((Nat.mod_le _ _).trans_lt hQ)]
    simp only [Result.toState_pc, oH.res, E.eval, BinOp.eval, CmpOp.eval, rG, h30, h23, h17, hr, beq_iff_eq]
    by_cases d : Q % T = cr
    · rw [if_pos (by rw [d]), if_pos ⟨c, d⟩]; decide
    · rw [if_neg (ofN_ne ((Nat.mod_le _ _).trans_lt hQ) hcr d), if_neg (fun h => d h.2)]; decide
  · rw [if_neg c] at pG
    exact ⟨u, 1, 1, by decide, by decide, sG, by rw [pG, if_neg fun h => c h.1], fun r _ => rG r, mG⟩


theorem wA_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 0) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = uwP 1 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (F + 136) then s.getReg .x1 else s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps hc 0 1 wA (by decide) s hpc ?_, by simp only [Result.toState_pc, wA.res, E.eval]; decide, fun r => SymState.regsPreserved (clob := []) rfl s _ r (List.not_mem_nil), fun a => ?_⟩
  · simp only [Result.obligs, wA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, e, av (n := F + 136) (by omega) (by omega), and_true]
  · rw [← e, ← h2]; rfl

theorem wI_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 36) (j : Nat) (hj : j < 2 ^ 64) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h : ub s 120 = BitVec.ofNat 64 j) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if j = 0 then failPC else uwP 38) ∧ t.getReg .x5 = BitVec.ofNat 64 j ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h' : s.getMem (BitVec.ofNat 64 UB + 120#64) = BitVec.ofNat 64 j := by rw [ubA]; exact h
  refine ⟨_, uw_steps hc 36 2 wI (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_pc, wI.res, E.eval, BinOp.eval, CmpOp.eval, h27, h', beq_iff_eq]
    by_cases c : j = 0
    · rw [if_pos c, if_pos (by rw [c])]; decide
    · rw [if_neg c, if_neg (ofN_ne hj (by decide) c)]; decide
  · simp only [Result.toState_getReg, wI.res, RegFile.get, E.eval, BinOp.eval, h27, h']

theorem wJ_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 38) (j : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h5 : s.getReg .x5 = BitVec.ofNat 64 (j + 1)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = uwP 40 ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 120) then BitVec.ofNat 64 j else s.getMem a := by
  refine ⟨_, uw_steps hc 38 2 wJ (by decide) s hpc ?_, by simp only [Result.toState_pc, wJ.res, E.eval]; decide, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligs, wJ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · rw [← ofN_dec (n := j), ← h5, ← ubA, ← h27]; rfl

theorem wK_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 40) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = constPC ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 136)) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps hc 40 2 wK (by decide) s hpc ?_, by simp only [Result.toState_pc, wK.res, E.eval] <;> decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wK.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, e, av (n := F + 136) (by omega) (by omega), and_true]
  · simp only [Result.toState_getReg, wK.res, RegFile.get, E.eval, BinOp.eval, h2, e]

theorem const_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = constPC) (U : Up) (pt : Nat) (hU : UpOK U) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (fx : OfferFix U s) (hp : ub s 136 = BitVec.ofNat 64 pt) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ RegsPreserved ucClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hmm := hU.m; have hy := hU.y
  have mv := offer_meta fx.ro ⟨U.y,hy.2⟩
  have addr : wotsMetaAddress ⟨U.y,hy.2⟩ = BitVec.ofNat 64 U.m := by rw [fx.addr]; rfl
  obtain ⟨_,_,T,lim,N0,N1,ba⟩ := mv
  have a1 : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 U.m := by rw [ubA]; exact fx.m
  have a2 : s.getMem (BitVec.ofNat 64 UB + 136#64) = BitVec.ofNat 64 pt := by rw [ubA]; exact hp
  have a3 : s.getMem (BitVec.ofNat 64 UB + 96#64) = BitVec.ofNat 64 U.cr := by rw [ubA]; exact fx.cr
  have eA : ∀ k, BitVec.ofNat 64 U.m + BitVec.ofNat 64 k = BitVec.ofNat 64 (U.m + k) := fun k => (BitVec.ofNat_add ..).symm
  simp only [addr,eA] at T lim N0 N1 ba
  have b : ∀ k, k % 8 = 0 → k ≤ 120 → accessValid (BitVec.ofNat 64 (U.m + k)) 8 = true := fun k h h' => av (by omega) (by omega)
  have sK := symRun_sound kA (CodeAt.sub hc.init 0 12 (by decide)) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, kA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, a1, eA, b 72 (by decide) (by decide), b 80 (by decide) (by decide), b 88 (by decide) (by decide),
      b 64 (by decide) (by decide), b 48 (by decide) (by decide), true_and, and_true]
    decide)
  have pK : (kA.res.toState s).pc = constPC + BitVec.ofNat 64 (4 * 12) := by simp only [Result.toState_pc, kA.res, E.eval]; decide
  have rK : RegsPreserved ucClob s (kA.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.trans (k₁ := 12) (c₁ := 12) sK (Steps.of_ret hc.init 12 rfl _ pK), ?_, ?_, fun r hr => by rw [MachineState.getReg_setPC]; exact rK r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a⟩
  · rw [← rK .x1 (by decide)]; rfl
  · constructor <;> simp only [MachineState.getReg_setPC, Result.toState_getReg, kA.res, RegFile.get, E.eval, BinOp.eval, h27, a1, a2, a3, eA, T, lim, N0, N1, ba, BitVec.add_zero]; rfl

theorem word_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 0) (U : Up) (F pt rk j : Nat) (hU : UpOK U) (fx : OfferFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : MS_TAB_END + 64 ≤ F) (hF2 : F + 144 ≤ WDp.Dual.metaBase) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y)) :
    ∃ t k c, k ≤ 13760 ∧ c ≤ 13760 ∧ Steps im s k c t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (offR64 F pt) s t ∧
      if Clipped.admitWord U.y (Clipped.word U.y rk) = true then t.pc = hitPC ∧ WDigs t (Clipped.word U.y rk) (htL U.y) ∧ ∀ y, UB ≤ y → y < UB + 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y)
      else if j = 0 then t.pc = failPC else t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ ub t 120 = BitVec.ofNat 64 (j - 1) := by
  have hB : UB = 0x4900 := rfl
  have maxBase : WDp.Dual.metaBase ≤ RO_FOLD_ODD := by decide
  have hE := tabE; have hR : RO_FOLD_ODD + 144 < 2 ^ 24 := by decide
  have hy := hU.y; have hmm := hU.m
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hn1, hn2, hn3, hn4, -⟩ := numU hy.2
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have em : (BitVec.ofNat 64 U.m).toNat = U.m := bv_ofNat_toNat_of_lt (by omega)
  -- save `ra`, call `unrank_wots`
  obtain ⟨a, sa, pa, ra, ma⟩ := wA_run hc s hpc F h2 h8 (by omega)
  have ma' : MemEqOutside (offR64 F pt) s a := fun x hx => by
    simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [ma, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  have fa := fx.frame hU hp hF hF2 ma'
  obtain ⟨b, sb, pb, b1, b10, b11, b12, rb, mb⟩ := Clipped.wB_run ⟨hc.word⟩ a pa ((ra _).trans h27)
  have b2 : b.getReg .x2 = BitVec.ofNat 64 F := ((rb _ (by decide)).trans (ra _)).trans h2
  have mb' : MemEqOutside (offR64 F pt) s b := fun x hx => (mb x).trans (ma' x hx)
  have fb := fx.frame hU hp hF hF2 mb'
  let layer : Fin 4 := ⟨U.y,hy.2⟩
  have addr : wotsMetaAddress layer = BitVec.ofNat 64 U.m := by rw [fb.addr]; rfl
  have stay (t : MachineState) (g : MemEqOutside [(0x1260,0x1260+8*htL layer),stk b 64] b t) :
      MemEqOutside (offR64 F pt) b t := by
    intro x hx
    apply g
    change htL U.y ≤ 22 at hn2
    unfold layer
    simp only [offR64, stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢
    omega
  obtain ⟨h,kh,ch,hkh,hch,sh,ph,rh,mh,dh⟩ := Clipped.decode_all hc.clipped hc.unrank ⟨hc.word⟩
    layer b pb b1 (b10.trans (fa.m.trans addr.symm)) rk hrk
    (by unfold StackOK; rw [b2];omega) (by rw [b2,eF];omega) fb.tables fb.clip
    (by rw [b11,ra,h28];rfl) (by rw [b12,ra,h29];rfl)
    ((rb _ (by decide)).trans ((ra _).trans h27)) fb.ro (by
      intro t g
      have ft := fb.frame hU hp hF hF2 (stay t g)
      exact ⟨ft.m.trans addr.symm,ft.ro⟩)
  have rsh : RegsPreserved callerClob s h := fun r hr =>
    (rh r hr).trans ((rb.mono (c₂ := callerClob) (by decide) r hr).trans (ra r))
  have msh : MemEqOutside (offR64 F pt) s h := fun x hx => ((stay h mh) x hx).trans (mb' x hx)
  have keep : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 64 ∨ F ≤ n) →
      h.getMem (BitVec.ofNat 64 n) = a.getMem (BitVec.ofNat 64 n) := fun n h0 h1 h2 => (mh _ (by
    rw [bv_ofNat_toNat_of_lt h0]
    simp only [layer,stk,b2,eF,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]; omega)).trans (mb _)
  have S := (sa.trans sb).trans sh
  change h.pc = (if Clipped.admitWord U.y (Clipped.word U.y rk) then hitPC else uwP 36) at ph
  by_cases ok : Clipped.admitWord U.y (Clipped.word U.y rk) = true
  · rw [if_pos ok] at ph
    exact ⟨h, _, _, by omega, by omega, S, rsh, msh, by rw [if_pos ok]; exact ⟨ph, dh, fun y y1 y2 => by
      rw [keep y (by omega) (by omega) (by omega), ma, if_neg (ofN_ne (by omega) (by omega) (by omega))]⟩⟩
  rw [if_neg ok] at ph
  simp only [if_neg ok]
  have k1 : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 64 ∨ F ≤ n) → n ≠ F + 136 → h.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n a1 a2 a3 a4 => by
    rw [keep n a1 a2 a3, ma, if_neg (ofN_ne a1 (by omega) a4)]
  -- one refused word more
  obtain ⟨i, si, pi, i5, ri, mi⟩ := wI_run hc h ph j (by omega) ((rsh _ (by decide)).trans h27) ((k1 _ (by omega) (by omega) (by omega) (by omega)).trans h120)
  have rsi : RegsPreserved callerClob s i := fun r hr => (ri.mono (c₂ := callerClob) (by decide) r hr).trans (rsh r hr)
  by_cases j0 : j = 0
  · rw [if_pos j0] at pi
    exact ⟨i, _, _, by omega, by omega, S.trans si, rsi, fun x hx => (mi x).trans (msh x hx), by rw [if_pos j0]; exact pi⟩
  rw [if_neg j0] at pi
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, sl, pl, rl, ml⟩ := wJ_run hc i pi j' ((rsi _ (by decide)).trans h27) i5
  have rsl : RegsPreserved callerClob s l := fun r hr => (rl.mono (c₂ := callerClob) (by decide) r hr).trans (rsi r hr)
  have msl : MemEqOutside (offR64 F pt) s l := fun x hx => by
    rw [ml, if_neg, mi, msh x hx]
    simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  obtain ⟨n, sn, pn, n1, rn, mn⟩ := wK_run hc l pl F ((rsl _ (by decide)).trans h2) h8 (by omega)
  have n1' : n.getReg .x1 = s.getReg .x1 := by
    rw [n1, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, keep _ (by omega) (by omega) (by omega), ma, if_pos rfl]
  have rsn : RegsPreserved callerClob s n := fun r hr => (rn.mono (c₂ := callerClob) (by decide) r hr).trans (rsl r hr)
  have msn : MemEqOutside (offR64 F pt) s n := fun x hx => (mn x).trans (msl x hx)
  obtain ⟨t, st, pt', ot, rt, mt⟩ := const_run hc n pn U pt hU ((rsn _ (by decide)).trans h27) (fx.frame hU hp hF hF2 msn)
    (by rw [ub, mn, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, k1 _ (by omega) (by omega) (by omega) (by omega)]; exact h136)
  refine ⟨t, _, _, ?_, ?_, (((S.trans si).trans sl).trans sn).trans st, fun r hr => ?_, fun x hx => (mt x).trans (msn x hx), ?_⟩
  · omega
  · omega
  · by_cases r9 : r = .x9
    · rw [r9, ot.s1, h9]
    by_cases r23 : r = .x23
    · rw [r23, ot.s7, h23]
    exact (rt r (uc_sub r hr r9 r23)).trans (rsn r hr)
  · rw [if_neg j0]
    exact ⟨by rw [pt', n1'], ot, by rw [ub, mt, mn, ml, if_pos rfl, Nat.add_sub_cancel]⟩

/-- The message block after the partner's value is written. -/
theorem msg_input (u : MachineState) (U : Up) (pt : Nat) (v w : Node) (hU : UpOK U) (fx : OfferFix U u) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 UB) (h11 : u.getReg .x11 = 64#64) (hw : Val u pt w) (hv : Val u (fixA pt) v) : hashInput u = msgQ U pt v w := by
  have hy := hU.y; have hlf := hU.lf
  have key : ∀ a b : Node, Val u (UB + 16) a → Val u (UB + 32) b → hashInput u = wireHWots U.y U.tree U.lf 0 a b := fun a b ha hb => by
    unfold wireHWots
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ h10 h11 (by decide) (by decide)
    intro j hj
    rw [ubA]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine fx.hd.trans ?_
      rw [if_pos rfl, ha.2.2, hb.2.2, Nat.mod_eq_of_lt (by omega : U.y < 16), Nat.mod_eq_of_lt hlf]
      simp
    exacts [fx.tree, ha.1, ha.2.1, hb.1, hb.2.1, fx.z6, fx.z7]
  rcases hp with rfl | rfl
  · exact key w v hw hv
  · exact key v w hv hw

/-- **One offer**: `u_offer` at `uo`, return address in `ra`, partner's value `w` at `s5`. -/
def OneSpec91 (image : Image) (uo hit fail : Word) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), s.pc = uo → UpOK U → OfferFix U s → OC U pt s → (pt = UB + 16 ∨ pt = UB + 32) → ub s 136 = BitVec.ofNat 64 pt →
    s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → MS_TAB_END + 64 ≤ F → F + 144 ≤ WDp.Dual.metaBase → s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 →
    s.getReg .x21 = BitVec.ofNat 64 e → e % 8 = 0 → 0x110000 ≤ e → e + 24 ≤ MS_TAB_END → Val s e w → Val s (fixA pt) v →
    s.getReg .x26 = BitVec.ofNat 64 (n + 1) → n < 2 ^ 32 → ub s 120 = BitVec.ofNat 64 j → j < 2 ^ 32 →
    Amt image s (hQuery (msgQ U pt v w)) (48 + cW1) fun t a κ m => m = 1 ∧ RegsPreserved offClob s t ∧ MemEqOutside (offR64 F pt) s t ∧
      match Clipped.readTarget U.y U.cr a with
      | none => κ ≤ 48 ∧ t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 j
      | some ds => if Clipped.admitWord U.y ds = true then t.pc = hit ∧ WDigs t ds (htL U.y) ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Val t pt w
        else if j = 0 then t.pc = fail
        else t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 (j - 1)

theorem oneSpec_of (hc : OfferAt im) : OneSpec91 im offerPC hitPC failPC := by
  intro s U F pt e n j v w hpc hU fx oc hp h136 h2 h8 hF hF2 h1 h21 he8 he1 he2 hw hv h26 hn h120 hj
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hy := hU.y; have hmm := hU.m
  have hc1 : cW1 = 13800 := rfl
  have hlast : MS_TAB_END ≤ 2 ^ 24 := by decide
  obtain ⟨-, -, -, -, hT0, hT, hlim, hN, -⟩ := numU hy.2
  obtain ⟨u, su, pu, u26, ru, mu⟩ := oA_run hc s (hpc.trans (by decide)) pt e oc.a6 h21 (by omega) (by omega)
  have mu' : MemEqOutside (offR64 F pt) s u := fun x hx => by
    simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [mu, if_neg, if_neg] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega)
  have ku : ∀ x, x < 2 ^ 64 → x ≠ pt → x ≠ pt + 8 → u.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 h2 => by
    rw [mu, if_neg (ofN_ne h0 (by omega) h2), if_neg (ofN_ne h0 (by omega) h1)]
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases hp with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  have wu : Val u pt w := ⟨by rw [mu, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, hw.1], by rw [mu, if_pos rfl, hw.2.1], hw.2.2⟩
  have vu : Val u (fixA pt) v := ⟨(ku _ (by omega) (by omega) (by omega)).trans hv.1, (ku _ (by omega) (by omega) (by omega)).trans hv.2.1, hv.2.2⟩
  have u12 := (ru .x12 (by decide)).trans oc.a2
  have u10 := (ru .x10 (by decide)).trans oc.a0
  have u11 := (ru .x11 (by decide)).trans oc.a1
  have hq := msg_input u U pt v w hU (fx.frame hU hp hF hF2 mu') hp u10 u11 wu vu
  have hbl : (msgQ U pt v w).blocks = 1 := by unfold msgQ; split <;> exact mkQuery_blocks _ _ _
  have hf : fetch im u = some (.base .ECALL) := by rw [CodeAt.fetch_at hc.offer 5 0x00000073#32 rfl u pu, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 u10 u11 u12 le_rfl (by decide) (by decide) (by decide) (by decide)
  refine Amt.hashS su hf ((ru .x5 (by decide)).trans oc.t0) hva hq hbl fun a => ?_
  -- the answer
  have hwo := writeHash_getMem_words u a
  rw [u12] at hwo
  have mz : ∀ x, x < 2 ^ 64 → (x < UB + 64 ∨ UB + 96 ≤ x) → (writeHash u a).getMem (BitVec.ofNat 64 x) = u.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    apply writeHash_getMem_ne <;> rw [u12] <;> (try rw [← BitVec.ofNat_add]) <;> exact ofN_ne h0 (by omega) (by omega)
  have mz' : MemEqOutside (offR64 F pt) u (writeHash u a) := fun x hx => by
    simp only [offR64, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    have := mz x.toNat x.isLt (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have pz : (writeHash u a).pc = uoP 6 := by rw [writeHash_pc, pu]; decide
  have rz := writeHash_getReg u a
  generalize writeHash u a = z at *
  have rsz : RegsPreserved [.x26, .x28, .x29] s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨d, kd, cd, hkd, hcd, sd, pd, hQ, d30, d28, d29, rd, md⟩ := div_run hc z pz U.y (UB + 64) _ _ _ ((rz _).trans u12) (by omega) hwo.1 hwo.2.1 hwo.2.2.1
    ((rsz _ (by decide)).trans oc.a3) ((rsz _ (by decide)).trans oc.a4) ((rsz _ (by decide)).trans oc.a5)
  rw [← xWords] at hQ d30 d28 d29
  have rsd : RegsPreserved [.x6, .x7, .x26, .x28, .x29, .x30, .x31] s d := fun r hr => by
    rw [rd.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr, rsz.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr]
  obtain ⟨t, kt, ct, hkt, hct, st, pt', rt, mt⟩ := test_run hc d pd _ _ _ _ hQ hlim ⟨hT0, hT⟩ hU.cr d30 ((rsd _ (by decide)).trans oc.s1) ((rsd _ (by decide)).trans oc.s7) ((rsd _ (by decide)).trans oc.a7)
  have rst : RegsPreserved [.x6, .x7, .x26, .x28, .x29, .x30, .x31] s t := fun r hr => (rt.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr).trans (rsd r hr)
  have mst : MemEqOutside (offR64 F pt) s t := fun x hx => by rw [mt, md, mz' x hx, mu' x hx]
  have t26 : t.getReg .x26 = BitVec.ofNat 64 n := by rw [rt _ (by decide), rd _ (by decide), rz, u26, h26, ofN_dec]
  have kt' : ∀ x, x < 2 ^ 64 → (x < UB ∨ UB + 96 ≤ x) → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    rw [mt, md, mz x h0 (by omega), ku x h0 (by omega) (by omega)]
  have t120 := (kt' (UB + 120) (by omega) (by omega)).trans h120
  have S := sd.trans st
  rw [Clipped.read_eq]
  by_cases hit : hWotsX a / N_HTX U.y < K_HIT_144 * htCarryT U.y ∧ hWotsX a / N_HTX U.y % htCarryT U.y = U.cr
  · rw [if_pos hit] at pt'
    obtain ⟨x, kx, cx, hkx, hcx, sx, rx, mx, Hx⟩ := word_run hc t pt' U F pt (hWotsX a % N_HTX U.y) j hU (fx.frame hU hp hF hF2 mst) hp ((rst _ (by decide)).trans h2) h8 hF hF2
      ((rst _ (by decide)).trans oc.s11) (Nat.mod_lt _ hN) (by rw [rt _ (by decide), d28]; apply BitVec.eq_of_toNat_eq; simp) (by rw [rt _ (by decide), d29])
      ((kt' (UB + 136) (by omega) (by omega)).trans h136) t120 hj ((rst _ (by decide)).trans oc.s1) ((rst _ (by decide)).trans oc.s7)
    refine ⟨x, _, _, 48 + cW1, S.trans sx, by omega, by omega, le_rfl, rfl, fun r hr => ?_, fun y hy => (mx y hy).trans (mst y hy), ?_⟩
    · rw [rx.mono (c₂ := offClob) (by decide) r hr, rst.mono (c₂ := offClob) (by decide) r hr]
    have x26 : x.getReg .x26 = BitVec.ofNat 64 n := (rx _ (by decide)).trans t26
    simp only [if_pos hit]
    split at Hx
    · next ok =>
      rw [if_pos ok]
      have kx : ∀ y, pt ≤ y → y < pt + 16 → x.getMem (BitVec.ofNat 64 y) = u.getMem (BitVec.ofNat 64 y) := fun y y1 y2 => by
        rw [Hx.2.2 y (by omega) (by omega), mt, md, mz y (by omega) (by omega)]
      exact ⟨Hx.1, Hx.2.1, x26, (kx _ (by omega) (by omega)).trans wu.1, (kx _ (by omega) (by omega)).trans wu.2.1, wu.2.2⟩
    · next ok =>
      rw [if_neg ok]
      split at Hx
      · next j0 => rw [if_pos j0]; exact Hx
      · next j0 => rw [if_neg j0]; exact ⟨by rw [Hx.1, rst _ (by decide), h1], Hx.2.1, x26, Hx.2.2⟩
  · rw [if_neg hit] at pt'
    have sr := Steps.of_ret hc.offer 33 rfl t pt'
    have ro : ∀ r, r ∉ [Reg.x6, .x7, .x26, .x28, .x29, .x30, .x31] → (t.setPC (t.getReg .x1 &&& ~~~1#64)).getReg r = s.getReg r := fun r hr => by rw [MachineState.getReg_setPC, rst r hr]
    refine ⟨_, _, _, 48, S.trans sr, by omega, by omega, by omega, rfl, fun r hr => ?_, fun y hy => by rw [MachineState.getMem_setPC]; exact mst y hy, ?_⟩
    · rw [MachineState.getReg_setPC, rst.mono (c₂ := offClob) (by decide) r hr]
    simp only [if_neg hit]
    refine ⟨le_rfl, ?_, ?_, by rw [MachineState.getReg_setPC, t26], by unfold ub; rw [MachineState.getMem_setPC]; exact t120⟩
    · change t.getReg .x1 &&& ~~~1#64 = _; rw [rst _ (by decide), h1]
    · exact ⟨(ro _ (by decide)).trans oc.t0, (ro _ (by decide)).trans oc.a0, (ro _ (by decide)).trans oc.a1, (ro _ (by decide)).trans oc.a2, (ro _ (by decide)).trans oc.a3,
        (ro _ (by decide)).trans oc.a4, (ro _ (by decide)).trans oc.a5, (ro _ (by decide)).trans oc.a6, (ro _ (by decide)).trans oc.a7, (ro _ (by decide)).trans oc.s1,
        (ro _ (by decide)).trans oc.s7, (ro _ (by decide)).trans oc.s11⟩



end ShrincsGolfCandidate.S2769.Machine.Sr.UO

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme Survive.Link Packed
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open Survive
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem valid_short {im : Image} (v : im.Valid ⟨2753⟩ layout69) :
    im.Valid ⟨2753⟩ layout69 := by
  have b : 2833 ≤ dataBase im := (v.2.1 (80,2753) (by decide)).2
  refine ⟨v.1,?_,by decide⟩
  intro p mem
  simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide,Nat.le_trans (by decide) b⟩

def offerPre := [0x6ac0006f#32] ++ (CODE_u_const ++ (CODE_u_offer ++
  (Clipped.wordCode ++ [0x5480006f#32,0x5480006f#32])))

def offerImage (mid post : List (BitVec 32)) (extra : List Byte) :=
  convertImage (wotsBody offerPre mid post) extra

abbrev startPC : Word := 0x1ed0#64

section Placement
variable (mid post : List (BitVec 32)) (extra : List Byte)

theorem offer_length (hm : mid.length = 207) :
    (wotsBody offerPre mid post).length = 427 + post.length :=
  wots_length _ _ _ hm

theorem offer_byteSize (hm : mid.length = 207) :
    (offerImage mid post extra).byteSize = 130208 + 4*post.length + extra.length := by
  rw [offerImage,wots_byteSize _ _ _ _ hm,show offerPre.length = 92 from rfl]
  omega

theorem offer_valid (hm : mid.length = 207)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 130208 + 4*post.length + extra.length < MAX_PROGRAM_BYTES) :
    (offerImage mid post extra).Valid ⟨2753⟩ layout69 := by
  apply valid_short
  apply convert_valid _ _ he ha
  rw [offer_length _ _ hm]
  omega

theorem offer_code (hm : mid.length = 207) (hb : 427 + post.length < 2 ^ 32) :
    (Clipped.Installed (offerImage mid post extra) → OfferAt (offerImage mid post extra)) ∧ CodeAt (offerImage mid post extra) startPC post := by
  have main := main_code (wotsBody offerPre mid post) extra (by rw [offer_length _ _ hm]; exact hb)
  have pre := CodeAt.sub main 0 offerPre.length (by simp [wotsBody])
  rw [List.drop_zero,wotsBody,List.take_left] at pre
  refine ⟨fun cl => ⟨?_,?_,?_,cl,wots_code offerPre mid post extra hm hb⟩,?_⟩
  · exact CodeAt.sub pre 1 13 (by decide)
  · exact CodeAt.sub pre 14 34 (by decide)
  · exact CodeAt.sub pre 48 42 (by decide)
  · have postAt := CodeAt.sub main 427 post.length (by rw [offer_length _ _ hm])
    have len : (offerPre ++ CODE_divmod_128_64 ++ mid ++ halfCode ++ unrankCode).length = 427 := by
      simp only [List.length_append,hm,show offerPre.length = 92 from rfl,
        show CODE_divmod_128_64.length = 18 from rfl,show unrankCode.length = 68 from rfl,
        show halfCode.length = 42 from rfl]
    rw [wotsBody,← List.append_assoc,← List.append_assoc,← List.append_assoc,← List.append_assoc,
      ← len,List.drop_left,List.take_length,len] at postAt
    simp only [List.append_assoc] at postAt
    exact postAt

private theorem offer_jump {image : Image} {p : Word} {w : BitVec 32}
    (atPC : CodeAt image p [w]) (d : BitVec 21)
    (decode : decodeInstruction w = some (.base (.JAL .x0 d)))
    (s : MachineState) (hp : s.pc = p) :
    Steps image s 1 1 (s.setPC (p + signExtend21 d)) := by
  have hf := (CodeAt.fetch_at atPC 0 w rfl s (hp.trans (BitVec.add_zero p).symm)).trans decode
  have hs := Steps.of_j hf
  rwa [hp] at hs

theorem offer_jumps (hm : mid.length = 207) (hb : 427 + post.length < 2 ^ 32)
    (s : MachineState) :
    let image := offerImage mid post extra
    (s.pc = 0x1000#64 → Steps image s 4 4 (s.setPC startPC)) ∧
    (s.pc = hitPC → Steps image s 1 1 (s.setPC (startPC+4))) ∧
    (s.pc = failPC → Steps image s 1 1 (s.setPC (startPC+8))) := by
  let image := offerImage mid post extra
  have main := main_code (wotsBody offerPre mid post) extra (by rw [offer_length _ _ hm]; exact hb)
  have p := CodeAt.sub main 0 offerPre.length (by simp [wotsBody])
  rw [List.drop_zero,wotsBody,List.take_left] at p
  have go : CodeAt image mainEntry [0x6ac0006f#32] := CodeAt.sub p 0 1 (by decide)
  have hit : CodeAt image hitPC [0x5480006f#32] := CodeAt.sub p 90 1 (by decide)
  have fail : CodeAt image failPC [0x5480006f#32] := CodeAt.sub p 91 1 (by decide)
  exact ⟨fun hp => (main_run _ extra s hp).trans (offer_jump go 0x6ac rfl _ rfl),
    offer_jump hit 0x548 rfl s,offer_jump fail 0x548 rfl s⟩

end Placement

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

-- 2026-12-18, Kasimir. Reach both decoder extensions at their actual
-- image addresses. Original rank storage sites follow SignTopAtt and
-- CodeWDigB at PR 1008, 95b69c39d6fd.

namespace ShrincsGolfCandidate.S2769.Machine.Mid.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open Survive (DataAt)
open WDp.Dual (metaBase)
open ShrincsGolfCandidate.CodeW.Dig.M (ranksCode)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def paddedRanksWith (jump : BitVec 32) (tail : List (BitVec 32)) := ranksCode.take 7 ++ [jump] ++ tail
def paddedRanks (jump : BitVec 32) := paddedRanksWith jump (List.replicate 13 (19#32))
def sRanksTail : List (BitVec 32) := [
  0x01000137#32, 0xa4010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32,
  0x00ff4537#32, 0xc9050513#32, 0xb39fa0ef#32, 0x03500613#32, 0x00600693#32, 0xb2dfa0ef#32,
  0xed0fe06f#32]
def sRanks := paddedRanksWith 0x7800006f#32 sRanksTail
def vRanks := paddedRanks 0x4180006f#32

theorem rank_lengths : sRanks.length = 21 ∧ vRanks.length = 21 := by decide +kernel

theorem sRanks_tail_at {im : Image} (r : CodeAt im 0x69f4#64 sRanks) :
    CodeAt im 0x6a14#64 sRanksTail := by
  have h := CodeAt.sub r 8 13 (by decide)
  have hpc : (0x69f4#64 : Word) + BitVec.ofNat 64 (4 * 8) = 0x6a14#64 := by decide
  have heq : (sRanks.drop 8).take 13 = sRanksTail := by decide +kernel
  rwa [hpc, heq] at h

theorem call_gate_with {im : Image} {p q : Word} {w : BitVec 32} {d : BitVec 21} {tail : List (BitVec 32)}
    (ht : tail.length = 13)
    (h : CodeAt im p (paddedRanksWith w tail)) (hcode : CodeAt im q Unpack.code)
    (dec : decodeInstruction w = some (.base (.JAL .x0 d)))
    (e : p + 28 + signExtend21 d = q) :
    CodeAt im p (ranksCode.take 7) ∧ Unpack.Link im (p+28) := by
  have n : (paddedRanksWith w tail).length = 21 := by
    simp [paddedRanksWith, ht]; decide
  have a := CodeAt.sub h 0 7 (by rw [n]; decide)
  have b := CodeAt.sub h 7 1 (by rw [n]; decide)
  rw [show p + BitVec.ofNat 64 (4*0) = p from BitVec.add_zero p] at a
  have ha : ((paddedRanksWith w tail).drop 0).take 7 = ranksCode.take 7 := by
    simp only [paddedRanksWith, List.drop_zero, List.append_assoc]
    rw [List.take_append_of_le_length (by decide : 7 ≤ (ranksCode.take 7).length),
      List.take_of_length_le (by decide : (ranksCode.take 7).length ≤ 7)]
  have hb : ((paddedRanksWith w tail).drop 7).take 1 = [w] := by
    simp [paddedRanksWith, show (ranksCode.take 7).length = 7 by decide]
  rw [ha] at a; rw [hb] at b
  exact ⟨a, w, d, b, dec, by rw [e]; exact hcode⟩

theorem call_gate {im : Image} {p q : Word} {w : BitVec 32} {d : BitVec 21}
    (h : CodeAt im p (paddedRanks w)) (hcode : CodeAt im q Unpack.code)
    (dec : decodeInstruction w = some (.base (.JAL .x0 d)))
    (e : p + 28 + signExtend21 d = q) :
    CodeAt im p (ranksCode.take 7) ∧ Unpack.Link im (p+28) :=
  call_gate_with rfl h hcode dec e

theorem sign_link {im : Image} (h : CodeAt im 0x7148#64 core)
    (r : CodeAt im 0x69f4#64 sRanks) :
    Sr.UO.Clipped.Installed im ∧ CodeAt im (0x4770#64 + 0x2284#64) (ranksCode.take 7) ∧
    Unpack.Link im (0x4770#64 + 0x2284#64 + BitVec.ofNat 64 (4*7)) := by
  obtain ⟨a,b,c⟩ := code_slices h
  exact ⟨⟨sign_gate h,a,b⟩,call_gate_with rfl (d := 0x780) (w := 0x7800006f) r c rfl rfl⟩

theorem verify_link {im : Image} (h : CodeAt im Survive.VF_PC_boot verifyCore)
    (r : CodeAt im 0x2b30#64 vRanks) :
    CodeAt im (Survive.VF_PC_decode_hmsg_fields + 0x1804#64) (ranksCode.take 7) ∧
    Unpack.Link im (Survive.VF_PC_decode_hmsg_fields + 0x1804#64 + BitVec.ofNat 64 (4*7)) :=
  call_gate (d := 0x418) (w := 0x4180006f) r (vcode_slices h).2.2 rfl rfl

def verifyLayout (front tail : List (BitVec 32))
    (hf : front.length = 1589) (ht : tail.length = 399) : Survive.Direct.Layout :=
  ⟨pool,Survive.Direct.disk pool,rfl,front,tail,verifyCore,hf,ht,verify_len,pool_len⟩

theorem boot (p : Survive.Direct.Layout) (pe : p.extra = pool) (pc : p.ext = verifyCore)
    (w : Survive.WotsAt p.image Survive.VF_PC_routines) (r : CodeAt p.image 0x2b30#64 vRanks)
    (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState p.sub .verify (msg,pk,sig)
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = Survive.VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 Survive.STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ Survive.RodataAt t ∧
      DataAt dataBytes bookBase t ∧ DataAt WDp.Dual.tables metaBase t ∧ Gate.ConstAt t ∧
      Survive.ClipVerify.Installed p.image ∧ CodeAt p.image 0x2fbc#64 pathEngine ∧
      CodeAt p.image 0x2b30#64 (ranksCode.take 7) ∧ Unpack.Link p.image 0x2b4c#64 ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  have h := p.sites.2.2
  rw [pc] at h
  obtain ⟨t,z,q,t1,t2,k,m,b,d,x,f⟩ := p.start msg pk sig
  rw [pe] at x
  obtain ⟨a,u,g,_⟩ := data_slices x
  obtain ⟨l,y⟩ := verify_slots h w
  obtain ⟨v,j⟩ := verify_link h r
  exact ⟨t,z,q,t1,t2,k,m,b,d,a,u,g,l,y,v,j,f⟩

end ShrincsGolfCandidate.S2769.Machine.Mid.Pack
