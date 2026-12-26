-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Check the layer-zero offer, including its refusal branch.
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.UOffer
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.WotsDp
set_option debug.skipKernelTC true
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
theorem div_sub {N R : Nat} (h : N ≤ R) (hR : R < 2 ^ 128) :
    let r0 := BitVec.ofNat 64 (R % 2 ^ 64)
    let n0 := BitVec.ofNat 64 (N % 2 ^ 64)
    let b : Word := if r0.ult n0 = true then 1 else 0
    r0 - n0 = BitVec.ofNat 64 ((R - N) % 2 ^ 64) ∧ BitVec.ofNat 64 (R / 2 ^ 64) - BitVec.ofNat 64 (N / 2 ^ 64) - b = BitVec.ofNat 64 ((R - N) / 2 ^ 64) := by
  have h1 := sub128_eq (X := R) (P := N) (R := R - N) (by omega) (by omega)
  rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]) : R / 2 ^ 64 < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega) : N / 2 ^ 64 < 2 ^ 64)] at h1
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
  0x08113423#32, 0x068db503#32, 0x000e0593#32, 0x000e8613#32, 0x3f5050ef#32, 0x068db283#32,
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
theorem wB_run (hc : OfferAt im) (s : MachineState) (hpc : s.pc = uwP 1) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps im s 4 4 t ∧ t.pc = 0x74e8#64 ∧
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
-- Signer-specific link of the dual decoder. Adapted from Kasimir's
-- Paired2753 WDp.Dual and CodeWDigB, with the low WOTS routines shared.
-- The straight-line blocks are the same; only the JALs and the PCs change.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
abbrev signBase : Word := 0x7398#64
def sharedCore : List (BitVec 32) :=
  ((core.set 34 0x948fa0ef#32).set 40 0xcb4fa0ef#32).set 50 0xc8cfa0ef#32
private def uwP : List (BitVec 32) := sharedCore.take 6
private def uwQ : List (BitVec 32) := (sharedCore.drop 6).take 11
private def uwA : List (BitVec 32) := (sharedCore.drop 17).take 5
private def uwB : List (BitVec 32) := (sharedCore.drop 22).take 1
private def uwC : List (BitVec 32) := (sharedCore.drop 23).take 1
private def uwD : List (BitVec 32) := (sharedCore.drop 24).take 7
private def uwF : List (BitVec 32) := (sharedCore.drop 31).take 3
private def uwG : List (BitVec 32) := (sharedCore.drop 35).take 5
private def uwH : List (BitVec 32) := (sharedCore.drop 41).take 9
private def uwR : List (BitVec 32) := (sharedCore.drop 51).take 6
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwBs := symRun {} uwB 0x1000#64 30
shrincs_block uwCs := symRun {} uwC 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwBi : allPcIndep uwB = true := rfl
private theorem uwCi : allPcIndep uwC = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
section
variable {image : Image} {b : Word} (hc : CodeAt image b sharedCore) (s : MachineState)
include hc
theorem uwP_run (hpc : s.pc = b) (hsp : StackOK s 48) : ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧
    t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
    t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧ t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧
    t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧ t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have h := symRun_reloc uwPs uwPi (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
  have hm : ∀ a, (uwPs.res.st.toState s (uwPs.res.pc.eval s + (b - 0x1000#64))).getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, uwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq b _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self
    simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) := fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)), if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)), if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]
theorem uwQ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) (u : Bool)
    (h10 : s.getReg .x10 = packed u) : ∃ t, Steps image s 11 11 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (HT0.len u) ∧
    t.getReg .x30 = 0#64 ∧ t.getReg .x31 = 52#64 ∧
    t.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x17 = BitVec.ofNat 64 (addr (side u) (HT0.len u) 0) ∧
    RegsPreserved [.x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwQs uwQi (CodeAt.sub hc 6 11 (by decide)) s hpc (by
    simp [Result.obligs, uwQs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwQs.res, E.eval]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h10] <;> clear h h10 <;>
    cases u <;> decide
theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x8) 8 = true) (v9 : accessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧ t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 17 5 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))) = true then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 22) :=
    br_pc (x := 4152#64) (y := 4116#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g28 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x28 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hst : uwAs.res.steps = 5 ∧ uwAs.res.cycles = 11 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e28] at g28
  rw [h9] at g15
  rw [h8, h9, e28, h12, ofNat_ult (by omega) (by omega)] at p
  simp only [decide_eq_true_eq] at p
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, h, by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have h' := symRun_reloc uwBs uwBi (CodeAt.sub hc 22 1 (by decide)) t p (by simp [Result.obligs, uwBs.res, Oblig.all])
  have p' : (uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then b + BitVec.ofNat 64 (4 * 24) else b + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t _ := SymState.regsPreserved (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have mp' := SymState.memEq_of_nil (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hst : uwBs.res.steps = 1 ∧ uwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_reloc uwCs uwCi (CodeAt.sub hc 23 1 (by decide)) u p' (by simp [Result.obligs, uwCs.res, Oblig.all])
    have p2 : (uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u _ := SymState.regsPreserved (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have mp2 := SymState.memEq_of_nil (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have hst : uwCs.res.steps = 1 ∧ uwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = v at *
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    rw [R, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at p2
    simp only [decide_eq_true_eq] at p2
    refine ⟨v, _, _, by omega, by omega, (h.trans h').trans h2, ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]
    by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64
    · rw [if_pos c3, if_pos (by omega)]
    · rw [if_neg c3, if_neg (by omega)]
  · rw [if_pos (bne_iff_ne.2 (ofNat_ne (by omega) (by omega) c2))] at p'
    exact ⟨u, _, _, by omega, by omega, h.trans h', by rw [p', if_neg (by omega)], (R _).trans g7, (R _).trans g28, (R _).trans g15,
      fun q hq => (R q).trans (rp q hq), fun a => (mp' a).trans (mp a)⟩
theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P) (h28 : s.getReg .x28 = BitVec.ofNat 64 (P / 2 ^ 64)) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 24 7 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7, h12, h28]
    exact hs.2
theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 31)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 34) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 31 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 35)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
    t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 35 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 41)) (u : Bool)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (HT0.len u)) :
    ∃ t, Steps image s 9 12 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 50) ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
    t.getReg .x14 = s.getReg .x18 ∧ t.getReg .x16 = s.getReg .x17 ∧
    t.getReg .x30 = BitVec.ofNat 64 (slide (side u) (HT0.len u - 1)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (mult (side u)) ∧
    RegsPreserved [.x10, .x11, .x14, .x16, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 41 9 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwHs.res, RegFile.get, E.eval, BinOp.eval, h18] <;> clear h h18 <;>
    cases u <;> decide
theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 51)) {S : Nat} (hS : S % 8 = 0) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (CodeAt.sub hc 51 6 (by decide)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have h' := Steps.of_ret hc 57 rfl (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 51) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end
theorem core_run {image : Image} {b : Word} (hc : CodeAt image b sharedCore) (u : Bool) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 → d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (addr .left 11 d) → s.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (sc u) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl,ht,hp,_,hg,hV⟩ := dims u
    obtain ⟨_,_,_,_,lb,ll,la,_⟩ := layout .left 11 (by decide)
    obtain ⟨_,_,_,_,rb,rl,ra,_⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧ addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧ addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧ 8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by
      unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _) (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by
        rw [h9]
        have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm)
        rw [hp] at e
        exact e) h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Shared
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
theorem unrank_run {image : Image} (hc : CodeAt image (signBase + WOTS_unrank_wots) sharedCore)
    (hW : Survive.WotsAt image 0x1994#64) (s : MachineState)
    (hpc : s.pc = signBase + WOTS_unrank_wots) (u : Bool) (rk : Nat)
    (hrk : rk < HT0.num u) (hlo : (s.getReg .x2).toNat ≤ base)
    (hdp : Table s .left) (hdr : Table s (side u)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = packed u) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10800 ∧ cyc ≤ 716 + 37 * (11 + HT0.len u) + 27 * HT0.target u ∧
      Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * (11 + HT0.len u)), stk s 48] ∧
      WDigs t (result u rk) (11 + HT0.len u) := by
  have hh := hW.unrank_half
  obtain ⟨hl, ht, hp, _, fg, fV⟩ := dims u
  have fg0 : 9 ≤ HT0.len u := by cases u <;> decide
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hrk
  have hRlt : ∀ j, count 54 8 (HT0.len u) j < 2 ^ 63 := by
    intro j
    refine (count_le ..).trans_lt ?_
    cases u <;> decide
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {a : Side} (h : Table s a) : Table t0 a := by
    intro k hk x hx
    obtain ⟨_,hsi,_,hV,_⟩ := limits a k hk
    have low : base ≤ start a k := by unfold start; omega
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold addr; omega)]
      simp only; unfold addr; omega)]
    exact h k hk x hx
  have d0 := keep hdp
  have dr := keep hdr
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc t0 p0 u ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := core_run hc u (HT0.target u + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc u) (HT0.target u + 1) 0 rk = x at *
  specialize hRlt (HT0.target u - x.1)
  generalize hRd : count 54 8 (HT0.len u) (HT0.target u - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := 0x948fa0ef#32) rfl rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    p4 (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := 0xcb4fa0ef#32) rfl rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide .left (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30] <;> rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (mult .left) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31] <;> rfl
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run hh .left 11 x.1 (x.2 / R) 0x1260 t7
    p7 (by decide) (by decide)
    (by decide) (by change x.1 ≤ 448; omega) (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
    b16' b30' b31'
  rw [n1, bv_ret_align hc] at p8
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (HT0.len u) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, u30, u31, r9, m9⟩ := uwH_run hc t8 p8 u k18
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run hc 50 (w := 0xc8cfa0ef#32) rfl rfl t9 p9
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have o30' := (r10 .x30 (by decide)).trans u30
  have o31' := (r10 .x31 (by decide)).trans u31
  have noSlide (x : Nat) : cursor (side u) (HT0.len u) x = addr (side u) (HT0.len u) x := by
    have e : slide (side u) (HT0.len u) = 0 := by cases u <;> decide
    rw [cursor, e, Nat.sub_zero]
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (cursor (side u) (HT0.len u) 0) := by
    rw [noSlide]
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ := half_run hh (side u) (HT0.len u) (HT0.target u - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    p10 (by omega) (by omega) hl.ge (by omega)
    (fun k hk y hy => by
      obtain ⟨hpl,hsi,_,hV,_⟩ := limits (side u) k hk
      rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by unfold addr; omega)]; unfold addr; omega)]
      exact dr k hk y hy) (by rw [hp,hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19))
    (by rw [noSlide]; exact (r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
    o16' o30' o31'
  rw [hp] at dg11
  rw [v1, bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11 p11 (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits 54 0 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, result, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    rw [show plain Side.left = 0 from rfl] at dg8
    dsimp only
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Shared
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem decoded {image : Image} (lowCode : Survive.WotsAt image 0x1994#64)
    (hW : CodeAt image (signBase + 0x42c#64) sharedCore) (hc : CodeAt image (entryPC signBase) entry)
    (s : MachineState) (hpc : s.pc = entryPC signBase)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hmeta : Survive.DataAt metadata metaBase s) (hdata : Survive.DataAt block base s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10835 ∧ cyc ≤ 13624 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260,0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨s0,S,hS,e0,p0,a2,r0,m0,saved⟩ := push_run hc s hpc hsp
  obtain ⟨halign,hs,hm⟩ := hsp
  have keep (d : List Byte) (z : Nat) (hz : metaBase ≤ z) (hd : z + d.length ≤ 2^24)
      (loaded : Survive.DataAt d z s) : Survive.DataAt d z s0 := by
    intro j hj
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq,bv_ofNat_toNat_of_lt (by omega)]
      simp only; omega)]
    exact loaded _ hj
  have hparams := meta_ok (keep _ _ le_rfl (by rw [metadata_len]; decide) hmeta)
  have blk := keep _ _ (by decide : metaBase ≤ base) (by rw [block_len]; decide) hdata
  obtain ⟨s1,k1,hk1,e1,p1,t10,t11,t12,r1,m1⟩ := select_run hc s0 p0 i hi hparams
    ((r0 _ (by decide)).trans h11) ((r0 _ (by decide)).trans h12)
  obtain ⟨s2,e2,p2,u1,r2,m2⟩ := invoke hc _ s1 p1
  have u2 : s2.getReg .x2 = BitVec.ofNat 64 S := by
    rw [r2 .x2 (by decide), r1 .x2 (by decide), a2]
  have sp2 : (s2.getReg .x2).toNat = S := by
    rw [u2,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
  have ds : Survive.DataAt block base s2 := by
    intro j hj
    rw [m2,m1]
    exact blk j hj
  obtain ⟨s3,k3,c3,hk3,hc3,e3,⟨p3,r3,m3⟩,hd3⟩ := unrank_run hW lowCode s2 p2 (tailRank i)
    (localRank i) (local_valid i hi) (by exact le_trans (show (s2.getReg .x2).toNat ≤ metaBase by omega) (by decide))
    (table_of_bytes ds _) (table_of_bytes ds _)
    (by unfold StackOK; rw [sp2]; omega)
    ((r2 _ (by decide)).trans t10) ((r2 _ (by decide)).trans t11) ((r2 _ (by decide)).trans t12)
  rw [u1, bv_ret_align hc] at p3
  obtain ⟨s4,k4,hk4,e4,p4,h4⟩ := finish_run hc (tailRank i) s3 p3
  have hd4 := restored i hi h4 hd3
  obtain ⟨r4,m4,-⟩ := h4
  have h2 : s4.getReg .x2 = BitVec.ofNat 64 S := by
    rw [r4 .x2 (by decide), r3 .x2 (by decide), u2]
  obtain ⟨s5,e5,p5,v2,r5,m5⟩ := pop_run hc s4 p4 S h2 (by omega) (by omega)
  have hg := (dims (tailRank i)).2.2.2.2
  have frame (a : Word) (ha : a.toNat < 0x1260 ∨ 0x1308 ≤ a.toNat)
      (hb : a.toNat < S-48 ∨ S ≤ a.toNat) :
      s4.getMem a = s0.getMem a := by
    rw [m4 _ (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha),
        m3 _ (fun q hq => by
          rcases List.mem_cons.1 hq with rfl|hq
          · simp only; omega
          · rw [List.mem_singleton.1 hq]; simp only [stk,sp2]; exact hb),m2,m1]
  refine ⟨s5,_,_,?_,?_,((((e0.trans e1).trans e2).trans e3).trans e4).trans e5,
      ⟨?_,fun a ha => ?_,fun a ha => ?_⟩,fun j hj => ?_⟩
  · omega
  · omega
  · rw [p5,frame _ (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega),saved]
  · by_cases h : a = .x2
    · rw [h,v2,← hS]
      exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    have n : a ≠ .x1 := by rintro rfl; exact ha (by decide)
    have na : a ∉ [.x5,.x6,.x7] := fun e => ha (by simp [callerClob] at e ⊢; tauto)
    have nb : a ∉ preClob := fun e => ha (by simp [callerClob,preClob] at e ⊢; tauto)
    rw [r5 a (by simp [h,n]),r4 a na,r3 a ha,r2 a (by simp [n]), r1 a nb,r0 a (by simp [h])]
  · have out := ha _ List.mem_cons_self
    have st := ha (stk s 64) (by simp)
    simp only [stk,hS] at st
    rw [m5,frame _ out (by omega),m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq]; simp only; omega)]
  · rw [m5]; exact hd4 j hj
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Shared
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Clip.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (goodLimit)
open WDp (ofNat_add ofNat_ult)
open WDp.Dual (low high entryPC)
open Survive (wotsMetaAddress)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev pc : Word := 0x74e8#64
def linkedCode : List (BitVec 32) := code.set 11 0x3980006f#32
abbrev atP (n : Nat) := pc + BitVec.ofNat 64 (4*n)
abbrev frag (a b : Nat) := (linkedCode.drop a).take b
shrincs_block first3 := symRun {} (frag 0 3) (atP 0) 12
shrincs_block normal := symRun {} (frag 3 1) (atP 3) 12
shrincs_block cmp6 := symRun {} (frag 4 6) (atP 4) 12
shrincs_block extra2 := symRun {} (frag 10 2) (atP 10) 12
shrincs_block end1 := symRun {} (frag 11 1) (atP 11) 12
def clob : List Reg := [.x1,.x5,.x6,.x7,.x28]
section
variable {image : Image} (hc : CodeAt image pc linkedCode)
include hc
theorem layer (s : MachineState) (hp : s.pc = pc)
    (l : Fin 4) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = (if l.val = 0 then atP 4 else atP 3) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound first3 (CodeAt.sub hc 0 3 (by decide)) s hp
    (by simp only [Result.obligs,first3.res,Oblig.all])
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc,first3.res,E.eval,CmpOp.eval,hx]
  fin_cases l <;> decide
theorem higher (s : MachineState) (hp : s.pc = pc)
    (l : Fin 4) (hl : l.val ≠ 0) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1994#64 + WOTS_unrank_wots ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,h,p,r,m⟩ := layer hc s hp l hx
  rw [if_neg hl] at p
  have f := symRun_sound normal (CodeAt.sub hc 3 1 (by decide)) u p
    (by simp only [Result.obligs,normal.res,Oblig.all])
  have rr : RegsPreserved [.x5] u (normal.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_,h.trans f,rfl,fun x a => (rr x a).trans (r x a),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
theorem check (s : MachineState) (hp : s.pc = atP 4)
    (i : Nat) (hi : i < N_HTX 0) (hm : Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = (if i < goodLimit then atP 11 else atP 10) ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound cmp6 (CodeAt.sub hc 4 6 (by decide)) s hp
    (by simp only [Result.obligs,cmp6.res,Oblig.all])
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  change (if (s.getReg .x12).ult (s.getMem 0xff2590#64 +
      (if (s.getReg .x11).ult (s.getMem 0xff2588#64) = true then (1:Word) else 0))
        = true then atP 11 else atP 10) = _
  simp only [h12,h11,hm.1,hm.2,rank_test i hi,decide_eq_true_eq]
theorem clipped (s : MachineState) (hp : s.pc = pc) (h1 : s.getReg .x1 = resume)
    (hx : s.getReg .x10 = wotsMetaAddress 0)
    (i : Nat) (hi : i < N_HTX 0) (hm : Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧ t.pc = entryPC WDp.Dual.Shared.signBase ∧
      t.getReg .x1 = (if i < goodLimit then resume else refuse) ∧
      RegsPreserved clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a,sa,pa,ra,ma⟩ := layer hc s hp 0 hx
  change a.pc = atP 4 at pa
  obtain ⟨b,sb,pb,rb,mb⟩ := check hc a pa i hi
    ⟨(ma _).trans hm.1,(ma _).trans hm.2⟩
    ((ra _ (by decide)).trans h11) ((ra _ (by decide)).trans h12)
  have b1 := (rb .x1 (by decide)).trans ((ra _ (by decide)).trans h1)
  have r : RegsPreserved clob s b := ra.trans rb (by decide) (by decide)
  by_cases e : i < goodLimit
  · rw [if_pos e] at pb
    have sc := symRun_sound end1 (CodeAt.sub hc 11 1 (by decide)) b pb
      (by simp only [Result.obligs,end1.res,Oblig.all])
    have rc : RegsPreserved clob b (end1.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_,10,by decide,(sa.trans sb).trans sc,rfl,?_,fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_pos e]
    exact b1
  · rw [if_neg e] at pb
    have sc := symRun_sound extra2 (CodeAt.sub hc 10 2 (by decide)) b pb
      (by simp only [Result.obligs,extra2.res,Oblig.all])
    have rc : RegsPreserved clob b (extra2.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_,11,by decide,(sa.trans sb).trans sc,rfl,?_,fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_neg e]
    change b.getReg .x1 + 124#64 = _
    rw [b1]; rfl
end
end ShrincsGolfCandidate.S2769.Machine.Mid.Clip.Shared
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WDp.Dual.Shared
set_option maxRecDepth 8000
-- Keep the DP builder and fold handoff fixed; remove the two unused
-- instructions and the second copy of the 42-word half decoder.
def shared : List (BitVec 32) :=
  ((core.take 223).set 51 0x3980006f#32) ++ sharedCore ++ WDp.Dual.entry
theorem shared_len : shared.length = 322 := by decide +kernel
theorem shared_slices {im : Image} (h : CodeAt im 0x7448#64 shared) :
    CodeAt im Clip.pc Clip.Shared.linkedCode ∧
    CodeAt im (signBase + 0x42c#64) sharedCore ∧
    CodeAt im (WDp.Dual.entryPC signBase) WDp.Dual.entry ∧
    CodeAt im (0x7448#64 + 72) Unpack.code := by
  have slice (i n : Nat) (hn : i+n ≤ 322) :=
    CodeAt.sub h i n (by rw [shared_len]; exact hn)
  refine ⟨?_,?_,?_,?_⟩
  · have e := slice 40 12 (by decide)
    rw [show (shared.drop 40).take 12 = Clip.Shared.linkedCode by decide +kernel] at e
    exact e
  · have e := slice 223 58 (by decide)
    rw [show (shared.drop 223).take 58 = sharedCore by decide +kernel] at e
    exact e
  · have e := slice 281 41 (by decide)
    rw [show (shared.drop 281).take 41 = WDp.Dual.entry by decide +kernel] at e
    exact e
  · have e := slice 18 22 (by decide)
    rw [show (shared.drop 18).take 22 = Unpack.code by decide +kernel] at e
    exact e
end ShrincsGolfCandidate.S2769.Machine.Mid.Pack
-- The other layers retain the ordinary WotsDp entry from PR 1008,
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
  gate : CodeAt image Mid.Clip.pc Mid.Clip.Shared.linkedCode
  routines : CodeAt image (WDp.Dual.Shared.signBase + 0x42c#64) WDp.Dual.Shared.sharedCore
  first : CodeAt image (entryPC WDp.Dual.Shared.signBase) WDp.Dual.entry
theorem dispatch_decode (hc : Installed image) (hu : Survive.WotsAt image divPC)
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
  obtain ⟨u,k,hk,e,p,x,r,m⟩ := Mid.Clip.Shared.clipped hc.gate s hp h1 hx i hi hm h11 h12
  have sp := r .x2 (by decide)
  have st : StackOK u 64 := by unfold StackOK at hsp ⊢; rw [sp]; exact hsp
  have dat : DataAt WDp.Dual.tables metaBase u := fun j hj => (m _).trans (hd j hj)
  obtain ⟨ha,hb⟩ := WDp.Dual.split_loaded (a := WDp.Dual.metadata) (b := WDp.Dual.block)
    dat (by rw [WDp.Dual.metadata_len])
  rw [WDp.Dual.metadata_len] at hb
  obtain ⟨v,n,c,hn,hc',f,⟨q,y,g⟩,d⟩ := WDp.Dual.Shared.decoded hu hc.routines hc.first u p i hi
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
theorem accept_run (hc : Installed image) (hu : Survive.WotsAt image divPC) (ho : OfferAt image)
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
  obtain ⟨u,k,c,hk,hl,e,p,r,m,d⟩ := dispatch_decode hc hu s hp h1 hx i hi hsp hlo hd hm h11 h12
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
    obtain ⟨u,k,c,hk,hl,z,p,r,m,d⟩ := accept_run hc hu ho s hp h1 hx i hi hsp hlo hd hm h11 h12 h27 frame
    refine ⟨u,k,c,by omega,hl,z,?_,r,m,d⟩
    exact p.trans (zero_pc i hi).symm
  · have H : (wotsMetaAddress l).toNat % 8 = 0 ∧ RO_FOLD_ODD ≤ (wotsMetaAddress l).toNat ∧
        (wotsMetaAddress l).toNat + 128 ≤ MEMORY_BYTES := by fin_cases l <;> decide
    obtain ⟨u,z,pu,ru,mu⟩ := Mid.Clip.Shared.higher hc.gate s hp l e hx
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
def paddedRanks (jump : BitVec 32) := ranksCode.take 7 ++ [jump] ++
  (if jump = 0x2810006f#32 then BootPack.poolBody else List.replicate 13 (19#32))
def sRanks := paddedRanks 0x2810006f#32
def vRanks := paddedRanks 0x4180006f#32
theorem rank_lengths : sRanks.length = 21 ∧ vRanks.length = 21 := by decide +kernel
theorem call_gate {im : Image} {p q : Word} {w : BitVec 32} {d : BitVec 21}
    (h : CodeAt im p (paddedRanks w)) (hcode : CodeAt im q Unpack.code)
    (dec : decodeInstruction w = some (.base (.JAL .x0 d)))
    (e : p + 28 + signExtend21 d = q) :
    CodeAt im p (ranksCode.take 7) ∧ Unpack.Link im (p+28) := by
  have n : (paddedRanks w).length = 21 := by
    unfold paddedRanks; split <;> rfl
  have a : CodeAt im (p + BitVec.ofNat 64 (4*0)) (ranksCode.take 7) := by
    have slice : ((paddedRanks w).drop 0).take 7 = ranksCode.take 7 := by
      unfold paddedRanks; split <;> rfl
    exact slice ▸ CodeAt.sub h 0 7 (by rw [n];decide)
  have b : CodeAt im (p+28) [w] := by
    have slice : ((paddedRanks w).drop 7).take 1 = [w] := by
      unfold paddedRanks; split <;> rfl
    exact slice ▸ CodeAt.sub h 7 1 (by rw [n];decide)
  rw [show p + BitVec.ofNat 64 (4*0) = p from BitVec.add_zero p] at a
  exact ⟨a,w,d,b,dec,by rw [e];exact hcode⟩
theorem sign_link {im : Image} (h : CodeAt im 0x7448#64 shared)
    (r : CodeAt im 0x69f4#64 sRanks) :
    Sr.UO.Clipped.Installed im ∧ CodeAt im (0x4770#64 + 0x2284#64) (ranksCode.take 7) ∧
    Unpack.Link im (0x4770#64 + 0x2284#64 + BitVec.ofNat 64 (4*7)) := by
  obtain ⟨g,a,b,c⟩ := shared_slices h
  exact ⟨⟨g,a,b⟩,call_gate (d := 0xa80) (w := 0x2810006f) r c rfl rfl⟩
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
