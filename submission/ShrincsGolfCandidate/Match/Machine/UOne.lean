import ShrincsGolfCandidate.Match.Machine.UOffer
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.WotsDp

/-! # 2,762: one offer (`u_offer`, `u_word`, `u_const`, `u_hit`) on `emuSignImage` + cold VM: `oneSpec_SG` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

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
  have hM_lt : M < 2 ^ 64 := htBarrettM_lt ly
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

open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Scheme

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev uoP (i : Nat) : Word := NAT_PC_u_offer + BitVec.ofNat 64 (4 * i)
abbrev uoC (i n : Nat) : List (BitVec 32) := (CODE_u_offer.drop i).take n
abbrev uwP (i : Nat) : Word := SG_PC_u_word + BitVec.ofNat 64 (4 * i)
abbrev uwC (i n : Nat) : List (BitVec 32) := (CODE_u_word.drop i).take n
/-- `u_fail` on `emuSignImage`. -/
abbrev ufP : Word := NAT_PC_u_fail
/-- `u_fail` on `signImage` (cold sentinel `0x3c98#64` -> `NAT_PC_u_fail`). -/
abbrev ufP_cold : Word := SG_PC_u_stop + BitVec.ofNat 64 (4 * 7)

theorem uo_steps (i n : Nat) {r : Result} (h : symRun {} (uoC i n) (uoP i) 60 = some r) (hin : i + n ≤ CODE_u_offer.length) (s : MachineState)
    (hpc : s.pc = uoP i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_NAT_u_offer i n hin) s hpc ho

theorem uw_cold (i n : Nat) {r : Result} (h : symRun {} (uwC i n) (uwP i) 60 = some r) (hin : i + n ≤ CODE_u_word.length) (s : MachineState)
    (hpc : s.pc = uwP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (uwC i n) (uwP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (uwP i) (uwC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_u_word i n hin) s hpc ho hcs hcold

shrincs_block oA := symRun {} (uoC 0 5) (uoP 0) 60
shrincs_block oB := symRun {} (uoC 6 17) (uoP 6) 60
shrincs_block oC := symRun {} (uoC 23 1) (uoP 23) 60
shrincs_block oD := symRun {} (uoC 24 1) (uoP 24) 60
shrincs_block oE := symRun {} (uoC 25 5) (uoP 25) 60
shrincs_block oG := symRun {} (uoC 30 1) (uoP 30) 60
shrincs_block oH := symRun {} (uoC 31 2) (uoP 31) 60
shrincs_block wA := symRun {} (uwC 0 1) (uwP 0) 60
shrincs_block wB := symRun {} (uwC 1 4) (uwP 1) 60
shrincs_block wC := symRun {} (uwC 5 3) (uwP 5) 60
shrincs_block wD := symRun {} (uwC 8 6) (uwP 8) 60
shrincs_block wE := symRun {} (uwC 14 2) (uwP 14) 60
shrincs_block wF := symRun {} (uwC 16 1) (uwP 16) 60
shrincs_block wG := symRun {} (uwC 17 3) (uwP 17) 60
shrincs_block wH := symRun {} (uwC 20 1) (uwP 20) 60
shrincs_block wI := symRun {} (uwC 21 2) (uwP 21) 60
shrincs_block wJ := symRun {} (uwC 23 2) (uwP 23) 60
shrincs_block wK := symRun {} (uwC 25 2) (uwP 25) 60
shrincs_block kA := symRun {} (CODE_u_const.take 12) SG_PC_u_const 60
shrincs_block kANat := symRun {} CODE_u_const NAT_PC_u_const 60

abbrev uhP_cold (i : Nat) : Word := SG_PC_u_hit + BitVec.ofNat 64 (4 * i)
abbrev uhC_cold (i n : Nat) : List (BitVec 32) := (CODE_u_hit.drop i).take n

theorem uhit_cold (i n : Nat) {r : Result} (h : symRun {} (uhC_cold i n) (uhP_cold i) 60 = some r) (hin : i + n ≤ CODE_u_hit.length) (s : MachineState)
    (hpc : s.pc = uhP_cold i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (uhC_cold i n) (uhP_cold i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (uhP_cold i) (uhC_cold i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_u_hit i n hin) s hpc ho hcs hcold

shrincs_block hAc := symRun {} (uhC_cold 0 8) (uhP_cold 0) 60
shrincs_block hBc := symRun {} (uhC_cold 8 3) (uhP_cold 8) 60
shrincs_block hCc := symRun {} (uhC_cold 11 2) (uhP_cold 11) 60
shrincs_block hDc := symRun {} (uhC_cold 13 1) (uhP_cold 13) 60
shrincs_block hEc := symRun {} (uhC_cold 14 2) (uhP_cold 14) 60
shrincs_block hQc := symRun {} (uhC_cold 16 4) (uhP_cold 16) 60
shrincs_block hUc := symRun {} (uhC_cold 21 2) (uhP_cold 21) 60

/-! ### Tools -/

theorem av {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hn) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

private theorem safeAv {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) (hs : n < VM_LO ∨ VM_HI ≤ n) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold MEMORY_BYTES; omega) hs

theorem ofN_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofN_dec {n : Nat} : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem tabE : 0x200000 ≤ MS_TAB_END := by decide
theorem roLo : RODATA_LO % 8 = 0 ∧ RODATA_LO + 512 ≤ 2 ^ 24 := by decide

/-- The words of a metadata row that the offers use. -/
structure MetaU (s : MachineState) (m l : Nat) : Prop where
  L : s.getMem (BitVec.ofNat 64 (m + 24)) = BitVec.ofNat 64 (htL l)
  w : s.getMem (BitVec.ofNat 64 (m + 32)) = BitVec.ofNat 64 (htW l)
  T : s.getMem (BitVec.ofNat 64 (m + 48)) = BitVec.ofNat 64 (htCarryT l)
  lim : s.getMem (BitVec.ofNat 64 (m + 64)) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  N0 : s.getMem (BitVec.ofNat 64 (m + 72)) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  N1 : s.getMem (BitVec.ofNat 64 (m + 80)) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  ba : s.getMem (BitVec.ofNat 64 (m + 88)) = BitVec.ofNat 64 (htBarrettM l)

theorem metaU {s : MachineState} {m l : Nat} (hl : l < 4) (h : MetaAt s (BitVec.ofNat 64 m) l) : MetaU s m l := by
  have g : ∀ i < 16, s.getMem (BitVec.ofNat 64 (m + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by rw [BitVec.ofNat_add]; exact h.get hl hi
  exact ⟨g 3 (by decide), g 4 (by decide), g 6 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide), g 11 (by decide)⟩

theorem numU {l : Nat} (hl : l < 4) : 1 ≤ htL l ∧ htL l ≤ 22 ∧ 2 ≤ htW l ∧ htW l ≤ 64 ∧ 0 < htCarryT l ∧ htCarryT l < 2 ^ 64 ∧
    K_HIT_144 * htCarryT l < 2 ^ 64 ∧ 0 < N_HTX l ∧ htV l ≤ 1000 := by
  interval_cases l <;> decide +kernel

theorem UFix.frame {U : Up} {F pt : Nat} {s t : MachineState} (hU : UpOK U) (h : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32) (hF : 0xfe0000 + 48 ≤ F) (hF2 : F + 144 ≤ U.m)
    (hm : MemEqOutside (offR F pt) s t) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have g : ∀ n, (n < 0x1260 ∨ UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 120 ∨ 0x10000 ≤ n ∧ n < 0x200000 ∨ 0xfd0000 ≤ n ∧ n < 0xfd8208 ∨ U.m ≤ n ∧ n < 2 ^ 64) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(g _ (by omega)).trans h.hd, (g _ (by omega)).trans h.tree, (g _ (by omega)).trans h.z6, (g _ (by omega)).trans h.z7, (g _ (by omega)).trans h.cr, (g _ (by omega)).trans h.m, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [← h.mt i hi, ← BitVec.ofNat_add]; exact g _ (by omega)
  · intro k hk x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← h.dp k hk x hx]; exact g _ (by omega)
  · intro idx u hi hu
    have heq : SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (0xfd0000 + 8 * idx) := by
      rw [show SG_VM_UOPS = BitVec.ofNat 64 0xfd0000 from rfl, ← BitVec.ofNat_add]
    rw [heq]; exact (g _ (by omega)).trans (heq ▸ h.uops idx u hi hu)
  · exact (g 0xfd8200 (by omega)).trans h.cb0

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

/-! ### Cold-VM lifting helpers (`divmod_128_64`, `fold_ok`, `unrank_half`, `unrank_wots`) -/

private def isNoMemInstr : Instruction → Bool
  | .base j => (memAccess ({ pc := 0#64, regs := fun _ => 0#64, mem := fun _ => 0#64 } : MachineState) j).isNone
  | _ => true

private def isNoMemWord (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some i => isNoMemInstr i
  | none => false

private theorem isNoMem_safe {s : MachineState} {i : Instruction} (h : isNoMemInstr i = true) : SafeInstr s i := by
  cases i with
  | base j => cases j <;> simp [isNoMemInstr, SafeInstr, memAccess] at h ⊢
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-- Minimal isolated image containing only `CODE_divmod_128_64` at `SG_PC_divmod_128_64` (`idx = 1343`, 18 words). -/
private def dmColdImg : Image :=
  { code := List.replicate 1343 0#32 ++ CODE_divmod_128_64, data := [] }

private theorem codeAt_dmColdImg : CodeAt dmColdImg SG_PC_divmod_128_64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [show (SG_PC_divmod_128_64.toNat - 4096) / 4 = 1343 from by decide]
  simp only [dmColdImg, List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le le_rfl, List.nil_append]
  exact List.prefix_rfl

private theorem dm_all_nomem_cold :
    (List.range 18).all (fun j =>
      match CODE_divmod_128_64[j]? with
      | some w => isNoMemWord w && coldPCBool (SG_PC_divmod_128_64 + BitVec.ofNat 64 (4 * j))
      | none => false) = true := by decide

private theorem steps_dmCold_to_cold {s t : MachineState} {k c : Nat}
    (h : Steps dmColdImg s k c t) : ColdSteps s k c t := by
  induction h with
  | refl s => exact .refl s
  | @step s m u i k c hf hs _ ih =>
    unfold fetch at hf
    by_cases hpc : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
    case neg => simp [hpc] at hf
    simp only [hpc, and_self, ↓reduceIte] at hf
    set idx := (s.pc.toNat - 0x1000) / 4
    have hidx : 1343 ≤ idx ∧ idx < 1361 := by
      by_cases hlt : idx < 1343
      · have h0 : dmColdImg.code[idx]? = some 0#32 := by
          change (List.replicate 1343 0#32 ++ CODE_divmod_128_64)[idx]? = some 0#32
          rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, if_pos hlt]
        rw [h0] at hf; simp [show decodeInstruction 0#32 = none from by decide] at hf
      · by_cases hge : idx < 1361
        · omega
        · have hnone : dmColdImg.code[idx]? = none := by
            rw [List.getElem?_eq_none_iff]; simp only [dmColdImg, List.length_append, List.length_replicate]; show 1343 + CODE_divmod_128_64.length ≤ idx
            have : CODE_divmod_128_64.length = 18 := rfl; omega
          rw [hnone] at hf; cases hf
    set j := idx - 1343
    have hj : j < 18 := by omega
    have hdm_eq : dmColdImg.code[idx]? = CODE_divmod_128_64[j]? := by
      change (List.replicate 1343 0#32 ++ CODE_divmod_128_64)[idx]? = CODE_divmod_128_64[j]?
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
    have hsg_eq : signImage.code[idx]? = CODE_divmod_128_64[j]? := by
      obtain ⟨r, hr⟩ := codeAt_SG_divmod_128_64.2.2.2
      rw [show (SG_PC_divmod_128_64.toNat - 4096) / 4 = 1343 from by decide] at hr
      have hlen : CODE_divmod_128_64.length = 18 := rfl
      have hdrop : (signImage.code.drop 1343)[j]? = CODE_divmod_128_64[j]? := by
        rw [← hr, List.getElem?_append_left (by omega)]
      rw [← hdrop, List.getElem?_drop, show 1343 + j = idx by omega]
    rw [hdm_eq] at hf
    have hok := List.all_eq_true.mp dm_all_nomem_cold j (List.mem_range.mpr hj)
    cases hcw : CODE_divmod_128_64[j]? with
    | none => simp [hcw] at hf
    | some w =>
      rw [hcw] at hf hok
      simp only [Bool.and_eq_true] at hok
      have hdec : decodeInstruction w = some i := hf
      have hnm : isNoMemInstr i = true := by unfold isNoMemWord at hok; rw [hdec] at hok; exact hok.1
      have hpc_eq : s.pc = SG_PC_divmod_128_64 + BitVec.ofNat 64 (4 * j) := by
        apply BitVec.eq_of_toNat_eq; simp only [SG_PC_divmod_128_64, BitVec.toNat_add, BitVec.toNat_ofNat]
        have hlt := s.pc.isLt; omega
      have hfs : fetch signImage s = some i := by
        unfold fetch; simp only [hpc, and_self, ↓reduceIte]
        change (match signImage.code[idx]? with | some word => decodeInstruction word | none => none) = some i
        rw [hsg_eq, hcw]; exact hdec
      exact PSteps.step hfs hs (isNoMem_safe hnm) (hpc_eq ▸ hok.2) ih

/-- Cold `divmod_128_64` on `signImage` (`ColdSteps`, zero edits to `LeafMathSpecs.lean`!). -/
theorem divmod128_64_cold (s : MachineState) (hpc : s.pc = SG_PC_divmod_128_64)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (ha0 : s.getReg .x10 = lo) (ha1 : s.getReg .x11 = hi) (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    let V : Nat := lo.toNat + hi.toNat * 2 ^ 64
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 648 ∧ cyc ≤ 654 ∧
      ColdSteps s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 ((V / d) % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((V / d) / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, k, cyc, hk, hc, st, rest⟩ :=
    divmod128_64_spec codeAt_dmColdImg s hpc lo hi d hd0 hd63 ha0 ha1 ha2
  exact ⟨t, k, cyc, hk, hc, steps_dmCold_to_cold st, rest⟩

/-! ### Cold `fold_ok` on `signImage` (`SG_PC_fold_ok = 0x405c`, `idx = 3095`, 27 words) -/

private abbrev foP (i : Nat) : Word := SG_PC_fold_ok + BitVec.ofNat 64 (4 * i)
private abbrev foC (i n : Nat) : List (BitVec 32) := (CODE_fold_ok.drop i).take n
shrincs_block foHeadC := symRun {} (foC 0 8) (foP 0) 30

/-- Minimal isolated image containing all 27 words of `CODE_fold_ok` at `SG_PC_fold_ok` (`idx = 3095`). -/
private def foldColdImg : Image :=
  { code := List.replicate 3095 0#32 ++ CODE_fold_ok, data := [] }

private theorem codeAt_foldColdImg : CodeAt foldColdImg SG_PC_fold_ok CODE_fold_ok := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [show (SG_PC_fold_ok.toNat - 4096) / 4 = 3095 from by decide]
  simp only [foldColdImg, List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le le_rfl, List.nil_append]
  exact List.prefix_rfl

private theorem steps_drop_prefix {image : Image} {s u t : MachineState} {k1 c1 k2 c2 : Nat}
    (h1 : Steps image s k1 c1 u) (h2 : Steps image s k2 c2 t) (hle : k1 ≤ k2) :
    Steps image u (k2 - k1) (c2 - c1) t ∧ c1 ≤ c2 := by
  induction h1 generalizing k2 c2 with
  | refl s => exact ⟨by simpa using h2, Nat.zero_le _⟩
  | @step s m u i k c hf hs _ ih =>
    cases h2 with
    | refl => omega
    | @step _ m' _ i' k' c' hf' hs' tail =>
      rw [hf] at hf'; cases hf'
      rw [hs] at hs'; cases hs'
      obtain ⟨hrem, hcle⟩ := ih tail (by omega)
      refine ⟨?_, by omega⟩
      have heq1 : k' + 1 - (k + 1) = k' - k := by omega
      have heq2 : instructionCycles i + c' - (instructionCycles i + c) = c' - c := by omega
      rw [heq1, heq2]; exact hrem

private theorem fold_tail_ok :
    (List.range 19).all (fun d =>
      match CODE_fold_ok[8 + d]? with
      | some w => isNoMemWord w && coldPCBool (foP (8 + d))
      | none => false) = true := by decide

private def foldTailInstrOK (j : Nat) : Instruction → Bool
  | .base (.BGEU _ _ off) | .base (.BLTU _ _ off) =>
      let tgt := (foP j + signExtend13 off).toNat
      decide (SG_PC_fold_ok.toNat + 32 ≤ tgt ∧ tgt < SG_PC_fold_ok.toNat + 108 ∧ tgt % 4 = 0)
  | .base (.ADDI rd _ _) => rd != .x1
  | _ => false

private theorem fold_tail_instrs_ok :
    (List.range 19).all (fun d =>
      let j := 8 + d
      if j = 24 || j = 26 then true
      else match CODE_fold_ok[j]? with
      | some w => match decodeInstruction w with | some i => foldTailInstrOK j i | none => false
      | none => false) = true := by decide

private theorem fold_tail_step_in_range (s m : MachineState) (j : Nat) (hj1 : 8 ≤ j) (hj2 : j < 26)
    (hne24 : j ≠ 24) (hpc : s.pc = foP j) (i : Instruction) (hok : foldTailInstrOK j i = true)
    (hs : ordinaryStep s i = some m) :
    (SG_PC_fold_ok.toNat + 32 ≤ m.pc.toNat ∧ m.pc.toNat < SG_PC_fold_ok.toNat + 108 ∧ m.pc.toNat % 4 = 0) ∧
    m.getReg .x1 = s.getReg .x1 := by
  have hnext : SG_PC_fold_ok.toNat + 32 ≤ (foP j + 4#64).toNat ∧ (foP j + 4#64).toNat < SG_PC_fold_ok.toNat + 108 ∧ (foP j + 4#64).toNat % 4 = 0 := by
    have hfo : SG_PC_fold_ok.toNat = 16476 := by decide
    have h4 : (foP j + 4#64).toNat = 16476 + 4 * j + 4 := by
      unfold foP SG_PC_fold_ok; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  cases i with
  | word _ _ _ _ => simp [foldTailInstrOK] at hok
  | sraiw _ _ _ => simp [foldTailInstrOK] at hok
  | base b =>
    cases b <;> simp only [foldTailInstrOK, Bool.false_eq_true, decide_eq_true_eq] at hok
    · rename_i rd rs1 imm
      have hne : rd ≠ .x1 := by simpa using hok
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨by simp only [MachineState.setPC, hpc]; exact hnext,
        by simp only [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hne⟩
    · rename_i rs1 rs2 off
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte, Option.some.injEq] at hs
      split at hs <;> (subst hs; refine ⟨by simp only [MachineState.setPC, hpc]; first | exact hok | exact hnext,
        by simp only [MachineState.getReg_setPC]⟩)
    · rename_i rs1 rs2 off
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte, Option.some.injEq] at hs
      split at hs <;> (subst hs; refine ⟨by simp only [MachineState.setPC, hpc]; first | exact hok | exact hnext,
        by simp only [MachineState.getReg_setPC]⟩)

private theorem steps_foldTail_to_cold {s t : MachineState} {k c : Nat}
    (h : Steps foldColdImg s k c t)
    (hpc : SG_PC_fold_ok.toNat + 32 ≤ s.pc.toNat ∧ s.pc.toNat < SG_PC_fold_ok.toNat + 108 ∧ s.pc.toNat % 4 = 0)
    (hret_out : (s.getReg .x1 &&& ~~~1#64).toNat < SG_PC_fold_ok.toNat ∨ SG_PC_fold_ok.toNat + 108 ≤ (s.getReg .x1 &&& ~~~1#64).toNat) :
    ColdSteps s k c t := by
  induction h with
  | refl s => exact .refl s
  | @step s m u i k c hf hs tail ih =>
    have hfo : SG_PC_fold_ok.toNat = 16476 := by decide
    have hpc0 : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := ⟨by omega, hpc.2.2⟩
    set idx := (s.pc.toNat - 0x1000) / 4
    have hidx_rng : 3095 + 8 ≤ idx ∧ idx < 3095 + 27 := by omega
    set j := idx - 3095
    have hj : 8 ≤ j ∧ j < 27 := by omega
    have hpc_eq : s.pc = foP j := by
      apply BitVec.eq_of_toNat_eq; simp only [foP, SG_PC_fold_ok, BitVec.toNat_add, BitVec.toNat_ofNat] at hpc ⊢; omega
    have hw_fc : foldColdImg.code[idx]? = CODE_fold_ok[j]? := by
      change (List.replicate 3095 0#32 ++ CODE_fold_ok)[idx]? = CODE_fold_ok[j]?
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
    have hw_sg : signImage.code[idx]? = CODE_fold_ok[j]? := by
      obtain ⟨r, hr⟩ := codeAt_SG_fold_ok.2.2.2
      rw [show (SG_PC_fold_ok.toNat - 4096) / 4 = 3095 from by decide] at hr
      have hlen : CODE_fold_ok.length = 27 := rfl
      have hdrop : (signImage.code.drop 3095)[j]? = CODE_fold_ok[j]? := by rw [← hr, List.getElem?_append_left (by omega)]
      rw [← hdrop, List.getElem?_drop, show 3095 + j = idx by omega]
    unfold fetch at hf; simp only [hpc0, and_self, ↓reduceIte] at hf
    change (match foldColdImg.code[idx]? with | some word => decodeInstruction word | none => none) = some i at hf
    rw [hw_fc] at hf
    have hok := List.all_eq_true.mp fold_tail_ok (j - 8) (List.mem_range.mpr (by omega))
    rw [show 8 + (j - 8) = j by omega] at hok
    cases hcw : CODE_fold_ok[j]? with
    | none => rw [hcw] at hf; cases hf
    | some w =>
      rw [hcw] at hf hok
      simp only [Bool.and_eq_true] at hok
      have hdec : decodeInstruction w = some i := hf
      have hnm : isNoMemInstr i = true := by unfold isNoMemWord at hok; rw [hdec] at hok; exact hok.1
      have hfs : fetch signImage s = some i := by
        unfold fetch; simp only [hpc0, and_self, ↓reduceIte]
        change (match signImage.code[idx]? with | some word => decodeInstruction word | none => none) = some i
        rw [hw_sg, hcw]; exact hdec
      by_cases hjret : j = 24 ∨ j = 26
      · have hw_ret : w = 0x00008067#32 := by
          rcases hjret with hj' | hj'
          · rw [hj', show CODE_fold_ok[24]? = some 0x00008067#32 from rfl] at hcw; exact (Option.some.inj hcw).symm
          · rw [hj', show CODE_fold_ok[26]? = some 0x00008067#32 from rfl] at hcw; exact (Option.some.inj hcw).symm
        rw [hw_ret, decode_ret] at hdec; cases hdec
        have hz12 : BitVec.signExtend 64 0#12 = 0#64 := rfl
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12,
          hz12, BitVec.add_zero, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        cases tail with
        | refl => exact PSteps.step hfs (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]) trivial (hpc_eq ▸ hok.2) (PSteps.refl _)
        | @step _ _ _ _ _ _ hf2 _ _ =>
          exfalso; unfold fetch at hf2
          by_cases hm : 0x1000 ≤ (s.getReg .x1 &&& ~~~1#64).toNat ∧ (s.getReg .x1 &&& ~~~1#64).toNat % 4 = 0
          case neg => simp only [MachineState.setPC, hm, ↓reduceIte] at hf2; cases hf2
          simp only [hm, and_self, ↓reduceIte, MachineState.setPC] at hf2
          set idx2 := ((s.getReg .x1 &&& ~~~1#64).toNat - 0x1000) / 4
          have hout2 : idx2 < 3095 ∨ 3122 ≤ idx2 := by omega
          rcases hout2 with hlt2 | hge2
          · have h0 : foldColdImg.code[idx2]? = some 0#32 := by
              change (List.replicate 3095 0#32 ++ CODE_fold_ok)[idx2]? = some 0#32
              rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hlt2), List.getElem?_replicate, if_pos hlt2]
            rw [h0] at hf2; simp [show decodeInstruction 0#32 = none from by decide] at hf2
          · have hnone : foldColdImg.code[idx2]? = none := by
              rw [List.getElem?_eq_none_iff]; simp only [foldColdImg, List.length_append, List.length_replicate]
              have : CODE_fold_ok.length = 27 := rfl; omega
            rw [hnone] at hf2; cases hf2
      · have hne24 : j ≠ 24 := fun h => hjret (Or.inl h)
        have hne26 : j ≠ 26 := fun h => hjret (Or.inr h)
        have hti : foldTailInstrOK j i = true := by
          have h1 := List.all_eq_true.mp fold_tail_instrs_ok (j - 8) (List.mem_range.mpr (by omega))
          dsimp only at h1
          rw [show 8 + (j - 8) = j by omega, if_neg (by simp [hne24, hne26]), hcw] at h1
          dsimp only at h1; rw [hdec] at h1; exact h1
        obtain ⟨hmpc, hmx1⟩ := fold_tail_step_in_range s m j hj.1 (by omega) hne24 hpc_eq i hti hs
        exact PSteps.step hfs hs (isNoMem_safe hnm) (hpc_eq ▸ hok.2) (ih hmpc (by rw [hmx1]; exact hret_out))

/-- Cold `fold_ok` on `signImage` (`ColdSteps`, reusing `foldOk_of`!). -/
theorem foldOk_cold (s : MachineState) (l : Nat) (ds : List Nat)
    (hpc : s.pc = SG_PC_fold_ok) (hl : l < 4)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (htL l))
    (hw : WDigs s ds (htL l)) (hds : ∀ i < htL l, ds.getD i 0 < 2 ^ 64)
    (hret_out : (s.getReg .x1 &&& ~~~1#64).toNat < SG_PC_fold_ok.toNat ∨ SG_PC_fold_ok.toNat + 108 ≤ (s.getReg .x1 &&& ~~~1#64).toNat) :
    ∃ t k, k ≤ 37 ∧ ColdSteps s k k t ∧
      t.getReg .x10 = (if Fold.FoldOK l ds then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, k, hk, st_all, h10', htpc, hreg, hmem⟩ :=
    foldOk_of codeAt_foldColdImg s l ds hpc hl h10 hw hds
  have hobl : foHeadC.res.obligsSafe s := by
    simp only [Result.obligsSafe, foHeadC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide
  have hobl0 : foHeadC.res.obligs s := by
    simp only [Result.obligs, foHeadC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide
  have st_hd_cold : ColdSteps s 8 8 (foHeadC.res.toState s) :=
    symRun_cold_sound foHeadC (CodeAt.sub codeAt_SG_fold_ok 0 8 (by decide)) s (hpc.trans (by decide)) hobl
  have st_hd_fi : Steps foldColdImg s 8 8 (foHeadC.res.toState s) :=
    symRun_sound foHeadC (CodeAt.sub codeAt_foldColdImg 0 8 (by decide)) s (hpc.trans (by decide)) hobl0
  set u := foHeadC.res.toState s
  have hu_pc : u.pc = SG_PC_fold_ok + 32#64 := by simp only [u, Result.toState_pc, foHeadC.res, E.eval]; decide
  have hu_x1 : u.getReg .x1 = s.getReg .x1 := by simp only [u, Result.toState_getReg, foHeadC.res, RegFile.get, E.eval]
  have hk8 : 8 ≤ k := by
    by_contra hlt
    have hfo : SG_PC_fold_ok.toNat = 16476 := by decide
    have hrem : ∃ d c', 0 < d ∧ Steps foldColdImg t d c' u := ⟨8 - k, 8 - k, by omega, (steps_drop_prefix st_all st_hd_fi (by omega)).1⟩
    obtain ⟨d, c', hd0, hrem⟩ := hrem
    generalize hu' : u = u0 at hrem
    cases hrem with
    | refl => omega
    | @step _ _ _ _ _ _ hf' _ _ =>
      unfold fetch at hf'
      by_cases hm : 0x1000 ≤ t.pc.toNat ∧ t.pc.toNat % 4 = 0
      case neg => simp [hm] at hf'
      simp only [hm, and_self, ↓reduceIte] at hf'
      rw [htpc] at hm hf'
      set idx2 := ((s.getReg .x1 &&& ~~~1#64).toNat - 0x1000) / 4
      have hout2 : idx2 < 3095 ∨ 3122 ≤ idx2 := by omega
      rcases hout2 with hlt2 | hge2
      · have h0 : foldColdImg.code[idx2]? = some 0#32 := by
          change (List.replicate 3095 0#32 ++ CODE_fold_ok)[idx2]? = some 0#32
          rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hlt2), List.getElem?_replicate, if_pos hlt2]
        rw [h0] at hf'; simp [show decodeInstruction 0#32 = none from by decide] at hf'
      · have hnone : foldColdImg.code[idx2]? = none := by
          rw [List.getElem?_eq_none_iff]; simp only [foldColdImg, List.length_append, List.length_replicate]
          have : CODE_fold_ok.length = 27 := rfl; omega
        rw [hnone] at hf'; cases hf'
  obtain ⟨st_tail_fi, _⟩ := steps_drop_prefix st_hd_fi st_all hk8
  have st_tail_cold := steps_foldTail_to_cold st_tail_fi (by rw [hu_pc]; unfold SG_PC_fold_ok; decide) (by rw [hu_x1]; exact hret_out)
  exact ⟨t, k, hk, (st_hd_cold.trans st_tail_cold).of_eq (by omega) (by omega), h10', htpc, hreg, hmem⟩

/-! ### Cold `unrank_half` on `signImage` (`SG_PC_unrank_half = 0x29fc`, 15 words) -/

private abbrev uhP (i : Nat) : Word := SG_PC_unrank_half + BitVec.ofNat 64 (4 * i)
private abbrev uhC (i n : Nat) : List (BitVec 32) := (CODE_unrank_half.drop i).take n
shrincs_block uhIc := symRun {} (uhC 0 1) (uhP 0) 30
shrincs_block uhAc := symRun {} (uhC 1 2) (uhP 1) 30
shrincs_block uhBc := symRun {} (uhC 3 2) (uhP 3) 30
shrincs_block uhCc := symRun {} (uhC 5 3) (uhP 5) 30
shrincs_block uhDc := symRun {} (uhC 8 6) (uhP 8) 30

private theorem uh_cold (i n : Nat) {r : Result} (h : symRun {} (uhC i n) (uhP i) 30 = some r)
    (hin : i + n ≤ CODE_unrank_half.length) (s : MachineState) (hpc : s.pc = uhP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (uhC i n) (uhP i) 30 SymState.init = true := by decide)
    (hcold : coldRangeBool (uhP i) (uhC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_unrank_half i n hin) s hpc ho hcs hcold

private theorem scan_run_cold {tbl w V k sm : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (hsm : sm ≤ V)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState),
    s.pc = uhP 3 → DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, WDp.dc w k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl k (sm - d)) →
    ∃ t, ColdSteps s (5 * ((WotsCode.find (WDp.dc w k sm) fuel d r).1 - d) + 2) (5 * ((WotsCode.find (WDp.dc w k sm) fuel d r).1 - d) + 2) t ∧
      t.pc = uhP 8 ∧ t.getReg .x10 = BitVec.ofNat 64 (WotsCode.find (WDp.dc w k sm) fuel d r).2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl k (sm - (WotsCode.find (WDp.dc w k sm) fuel d r).1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr64, h10, h11 => by
    have hd := WDp.dc_le hr
    have he : 8 ≤ WDp.ent tbl k (sm - d) ∧ WDp.ent tbl k (sm - d) < 0x100000 ∧ WDp.ent tbl k (sm - d) % 8 = 0 := by unfold WDp.ent; omega
    have s1 := uh_cold 3 2 uhBc (by decide) s hpc (by
      simp only [Result.obligsSafe, uhBc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h11, BitVec.add_zero]
      exact safeAv he.2.2 (by omega) (Or.inl (by unfold VM_LO; omega)))
    set t1 := uhBc.res.toState s
    have hmem : s.getMem (s.getReg .x11) = BitVec.ofNat 64 (WDp.dc w k sm d) := by
      rw [h11, WDp.dc, if_pos hd]; exact hdp k (by omega) (sm - d) (by omega)
    have hlt : WDp.dc w k sm d < 2 ^ 64 := by rw [WDp.dc, if_pos hd]; exact WDp.cnt_lt64 hw (by omega) _
    have p1 : t1.pc = if r < WDp.dc w k sm d then uhP 8 else uhP 5 := by
      simp only [t1, Result.toState_pc, uhBc.res, E.eval, CmpOp.eval, hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt, decide_eq_true_eq]
      split <;> decide
    have r1 : RegsPreserved [.x5] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have v1 : t1.getReg .x5 = BitVec.ofNat 64 (WDp.dc w k sm d) := by
      simp only [t1, Result.toState_getReg, uhBc.res, RegFile.get, E.eval, hmem]
    rw [WotsCode.find]
    by_cases hlt' : r < WDp.dc w k sm d
    · rw [if_pos hlt'] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp [uhBc.res]) (by simp [uhBc.res]), p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hlt'] at p1 ⊢
      have hr' := WDp.sum_shift hr hlt'
      have hd' := WDp.dc_le hr'
      have s2 := uh_cold 5 3 uhCc (by decide) t1 p1 (by simp [Result.obligsSafe, uhCc.res, Oblig.allSafe])
      set t2 := uhCc.res.toState t1
      have p2 : t2.pc = uhP 3 := by simp only [t2, Result.toState_pc, uhCc.res, E.eval]; decide
      have r2 : RegsPreserved [.x10, .x11] t1 t2 := SymState.regsPreserved rfl t1 _
      have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
      have v10 : t2.getReg .x10 = t1.getReg .x10 - t1.getReg .x5 := rfl
      have v11 : t2.getReg .x11 = t1.getReg .x11 - 8#64 := by
        simp only [t2, Result.toState_getReg, uhCc.res, RegFile.get, E.eval, BinOp.eval]; bv_omega
      have hf := WotsCode.find_spec (WDp.dc w k sm) fuel (d + 1) _ hr'
      obtain ⟨t3, s3, p3, w10, w11, r3, m3⟩ := scan_run_cold hw hk hsm hV ht8 htb fuel (d + 1) (r - WDp.dc w k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)]
            congr 1; unfold WDp.ent; omega)
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by dsimp only [uhBc.res, uhCc.res]; omega) (by dsimp only [uhBc.res, uhCc.res]; omega), p3, w10, w11, ?_, fun a => by rw [m3, m2, m1]⟩
      exact (r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide)

private theorem digits_run_cold {tbl w V : Nat} (hw : w ≤ 54) (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) :
    ∀ (k sm r p : Nat) (s : MachineState), s.pc = uhP 1 → k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm →
    p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
    ∃ t, ColdSteps s (10 * (k + 1) + 5 * sm) (10 * (k + 1) + 5 * sm) t ∧ t.pc = uhP 14 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ RegsPreserved WDp.halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w (k + 1) sm r).getD i 0) := by
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = uhP 1 →
      k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      let x := digFind w k sm w 0 r
      x.1 ≤ sm ∧ x.2 < cntW w k (sm - x.1) ∧ ∃ t, ColdSteps s (10 + 5 * x.1) (10 + 5 * x.1) t ∧
        t.pc = (if k = 0 then uhP 14 else uhP 1) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
        RegsPreserved WDp.halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14 x
    have hxe : x = WotsCode.find (WDp.dc w k sm) w 0 r := WotsCode.digFind_eq ..
    have hr' : r < ∑ j ∈ Finset.range w, WDp.dc w k sm (0 + j) := by simp only [Nat.zero_add]; exact hr
    obtain ⟨-, -, f3, -⟩ := WotsCode.find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [WDp.dc, if_neg h] at f3; omega
    rw [WDp.dc, if_pos hx1] at f3
    have s1 := uh_cold 1 2 uhAc (by decide) s hpc (by simp [Result.obligsSafe, uhAc.res, Oblig.allSafe])
    set t1 := uhAc.res.toState s
    have p1 : t1.pc = uhP 3 := by simp only [t1, Result.toState_pc, uhAc.res, E.eval]; decide
    have r1 : RegsPreserved [.x11, .x28] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have a11 : t1.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl k sm) := by
      change s.getReg .x11 - s.getReg .x7 = _
      rw [h11, h7, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_sub (by unfold WDp.ent; omega) (by unfold WDp.ent; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold WDp.ent; omega)
    have a28 : t1.getReg .x28 = BitVec.ofNat 64 (WDp.ent tbl k sm) := a11
    obtain ⟨t2, s2, p2, b10, b11, r2, m2⟩ := scan_run_cold hw hk hsm hV ht8 htb w 0 r t1 p1 (fun i hi y hy => by rw [m1]; exact hdp i hi y hy) hr'
      (hr.trans (WDp.cnt_lt64 hw (by omega) _)) ((r1 _ (by decide)).trans h10) a11
    rw [← hxe] at s2 b10 b11
    have t2_13 : t2.getReg .x13 = BitVec.ofNat 64 p := (r2 .x13 (by decide)).trans ((r1 .x13 (by decide)).trans h13)
    have t2_14 : t2.getReg .x14 = BitVec.ofNat 64 (k + 1) := (r2 .x14 (by decide)).trans ((r1 .x14 (by decide)).trans h14)
    have t2_28 : t2.getReg .x28 = BitVec.ofNat 64 (WDp.ent tbl k sm) := (r2 .x28 (by decide)).trans a28
    have s3 := uh_cold 8 6 uhDc (by decide) t2 p2 (by
      simp only [Result.obligsSafe, uhDc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t2_13, BitVec.add_zero]
      exact safeAv hp (by omega) (Or.inl (by unfold VM_LO; omega)))
    set t3 := uhDc.res.toState t2
    have r3 : RegsPreserved [.x6, .x13, .x14] t2 t3 := SymState.regsPreserved rfl t2 _
    have c14 : t3.getReg .x14 = BitVec.ofNat 64 k := by
      simp only [t3, Result.toState_getReg, uhDc.res, RegFile.get, E.eval, BinOp.eval, t2_14, ofN_dec]
    have c13 : t3.getReg .x13 = BitVec.ofNat 64 (p + 8) := by
      simp only [t3, Result.toState_getReg, uhDc.res, RegFile.get, E.eval, BinOp.eval, t2_13]; exact (BitVec.ofNat_add ..).symm
    have p3 : t3.pc = if k = 0 then uhP 14 else uhP 1 := by
      simp only [t3, Result.toState_pc, uhDc.res, E.eval, BinOp.eval, CmpOp.eval, t2_14, ofN_dec, bne_iff_ne]
      by_cases h0 : k = 0
      · rw [if_pos h0, if_neg (by rw [h0]; exact fun h => h rfl)]; decide
      · rw [if_neg h0, if_pos (ofN_ne (by omega) (by decide) h0)]; decide
    have hdig : (t2.getReg .x28 - t2.getReg .x11) >>> 3 = BitVec.ofNat 64 x.1 := by
      rw [t2_28, b11, bv_ofNat_sub (by unfold WDp.ent; omega) (by unfold WDp.ent; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold WDp.ent; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold WDp.ent; omega
    refine ⟨hx1, f3, t3, ((s1.trans s2).trans s3).of_eq (by dsimp only [uhAc.res, uhDc.res]; omega) (by dsimp only [uhAc.res, uhDc.res]; omega),
      p3, (r3 _ (by decide)).trans b10, (r3 _ (by decide)).trans b11, c13, c14,
      (r1.trans r2 (c := WDp.halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    simp only [t3, Result.toState_getMem, uhDc.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, t2_13, m2, m1]
    change (if a = BitVec.ofNat 64 p then (t2.getReg .x28 - t2.getReg .x11) >>> 3 else s.getMem a) = _
    rw [hdig]
  intro k
  induction k with
  | zero =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, -, -, c13, -, r1, m1⟩ := key 0 sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w 0 sm w 0 r = x at *
    have hsx : sm = x.1 := by simp only [cntW] at h2; split_ifs at h2 <;> omega
    refine ⟨t, s1.of_eq (by omega) (by omega), p1, c13, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]; rintro rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, unrankHalf, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, c10, c11, c13, c14, r1, m1⟩ := key (k + 1) sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w (k + 1) sm w 0 r = x at *
    obtain ⟨u, s2, p2, d13, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega)
      (fun i hi y hy => by rw [m1, if_neg (ofN_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7) c10 c11 c13 c14
    refine ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, d13.trans (by congr 1; omega), r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self; simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [unrankHalf, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl

private theorem half_run_cold {tbl w V : Nat} (hw : w ≤ 54) (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl)
    (k sm r p : Nat) (s : MachineState) (hpc : s.pc = SG_PC_unrank_half)
    (hk : 0 < k) (hk' : k ≤ 11) (hsm : sm ≤ V) (hdp : DpInMem s tbl w V) (hr : r < cntW w k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (WDp.ent tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k) :
    ∃ t, ColdSteps s (10 * k + 5 * sm + 2) (10 * k + 5 * sm + 2) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ RegsPreserved (.x7 :: WDp.halfClob) s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have s1 := uh_cold 0 1 uhIc (by decide) s (hpc.trans (by decide)) (by simp [Result.obligsSafe, uhIc.res, Oblig.allSafe])
  set t1 := uhIc.res.toState s
  have p1 : t1.pc = uhP 1 := by simp only [t1, Result.toState_pc, uhIc.res, E.eval]; decide
  have r1 : RegsPreserved [.x7] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨t2, s2, p2, b13, r2, m2, dg⟩ := digits_run_cold hw hV ht8 htb htl k sm r p t1 p1 (by omega) hsm (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr hp hpe
    (by simp only [t1, Result.toState_getReg, uhIc.res, RegFile.get, E.eval])
    ((r1 _ (by decide)).trans h10) ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13) ((r1 _ (by decide)).trans h14)
  have hret_c : ColdPC (uhP 14) := coldRangeBool_spec (pc := SG_PC_unrank_half) (n := CODE_unrank_half.length) (by decide) 14 (by decide)
  have s3 := PSteps.of_ret (P := ColdPC) codeAt_SG_unrank_half 14 rfl t2 p2 (by rw [p2]; exact hret_c)
  have hr' := r1.trans r2 (c := .x7 :: WDp.halfClob) (by decide) (by decide)
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by dsimp only [uhIc.res]; omega) (by dsimp only [uhIc.res]; omega), ?_,
    MachineState.getReg_setPC.trans b13, fun r h => MachineState.getReg_setPC.trans (hr' r h),
    fun a ha => (m2 a ha).trans (m1 a), dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _; rw [hr' .x1 (by decide)]

/-! ### Cold `unrank_wots` on `signImage` (`SG_PC_unrank_wots = 0x2928`, 53 words, `k ≤ 13000`) -/

private abbrev uwrP (i : Nat) : Word := SG_PC_unrank_wots + BitVec.ofNat 64 (4 * i)
private abbrev uwrC (i n : Nat) : List (BitVec 32) := (CODE_unrank_wots.drop i).take n
shrincs_block uwrPc := symRun {} (uwrC 0 6) (uwrP 0) 30
shrincs_block uwrQc := symRun {} (uwrC 6 12) (uwrP 6) 30
shrincs_block uwrAc := symRun {} (uwrC 18 5) (uwrP 18) 30
shrincs_block uwrBc := symRun {} (uwrC 23 1) (uwrP 23) 30
shrincs_block uwrCc := symRun {} (uwrC 24 1) (uwrP 24) 30
shrincs_block uwrDc := symRun {} (uwrC 25 7) (uwrP 25) 30
shrincs_block uwrFc := symRun {} (uwrC 32 3) (uwrP 32) 30
shrincs_block uwrGc := symRun {} (uwrC 36 5) (uwrP 36) 30
shrincs_block uwrHc := symRun {} (uwrC 42 3) (uwrP 42) 30
shrincs_block uwrRc := symRun {} (uwrC 46 6) (uwrP 46) 30

private theorem uwr_cold (i n : Nat) {r : Result} (h : symRun {} (uwrC i n) (uwrP i) 30 = some r)
    (hin : i + n ≤ CODE_unrank_wots.length) (s : MachineState) (hpc : s.pc = uwrP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (uwrC i n) (uwrP i) 30 SymState.init = true := by decide)
    (hcold : coldRangeBool (uwrP i) (uwrC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_unrank_wots i n hin) s hpc ho hcs hcold

private theorem cmp_run_cold (s : MachineState) (hpc : s.pc = uwrP 18) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : safeAccessValid (s.getReg .x8) 8 = true) (v9 : safeAccessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ ColdSteps s k c t ∧ t.pc = (if r < x * y then uwrP 32 else uwrP 25) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧ t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; rw [mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have s1 := uwr_cold 18 5 uwrAc (by decide) s hpc (by
    simp only [Result.obligsSafe, uwrAc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨v9, v8⟩)
  set t := uwrAc.res.toState s
  have g7 : t.getReg .x7 = BitVec.ofNat 64 (x * y) := by simp only [t, Result.toState_getReg, uwrAc.res, RegFile.get, E.eval, BinOp.eval, h8, h9, e7]
  have g28 : t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) := by simp only [t, Result.toState_getReg, uwrAc.res, RegFile.get, E.eval, BinOp.eval, h8, h9, e28]
  have g15 : t.getReg .x15 = BitVec.ofNat 64 y := by simp only [t, Result.toState_getReg, uwrAc.res, RegFile.get, E.eval, h9]
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s t := SymState.regsPreserved rfl s _
  have mp : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p : t.pc = if r / 2 ^ 64 < x * y / 2 ^ 64 then uwrP 32 else uwrP 23 := by
    simp only [t, Result.toState_pc, uwrAc.res, E.eval, BinOp.eval, CmpOp.eval, h8, h9, e28, h12, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : r / 2 ^ 64 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : x * y / 2 ^ 64 < 2 ^ 64), decide_eq_true_eq]
    split <;> decide
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, s1.of_eq (by dsimp only [uwrAc.res]) (by dsimp only [uwrAc.res]), by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have s2 := uwr_cold 23 1 uwrBc (by decide) t p (by simp [Result.obligsSafe, uwrBc.res, Oblig.allSafe])
  set u := uwrBc.res.toState t
  have rp' : RegsPreserved [] t u := SymState.regsPreserved rfl t _
  have mp' : ∀ a, u.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  have p' : u.pc = if r / 2 ^ 64 = x * y / 2 ^ 64 then uwrP 24 else uwrP 25 := by
    simp only [u, Result.toState_pc, uwrBc.res, E.eval, CmpOp.eval, g28, rp .x12 (by decide), h12, bne_iff_ne]
    by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
    · rw [if_pos c2, if_neg (by rw [c2]; exact fun h => h rfl)]; decide
    · rw [if_neg c2, if_pos (ofN_ne (by omega) (by omega) c2)]; decide
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [if_pos c2] at p'
    have s3 := uwr_cold 24 1 uwrCc (by decide) u p' (by simp [Result.obligsSafe, uwrCc.res, Oblig.allSafe])
    set v := uwrCc.res.toState u
    have rp2 : RegsPreserved [] u v := SymState.regsPreserved rfl u _
    have mp2 : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    have p2 : v.pc = if r % 2 ^ 64 < x * y % 2 ^ 64 then uwrP 32 else uwrP 25 := by
      simp only [v, Result.toState_pc, uwrCc.res, E.eval, CmpOp.eval, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      split <;> decide
    refine ⟨v, 7, 13, le_rfl, le_rfl, ((s1.trans s2).trans s3).of_eq (by dsimp only [uwrAc.res, uwrBc.res, uwrCc.res]) (by dsimp only [uwrAc.res, uwrBc.res, uwrCc.res]),
      ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]; by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64 <;> simp [c3, show r < x * y ↔ r % 2 ^ 64 < x * y % 2 ^ 64 by omega]
  · rw [if_neg c2] at p'
    exact ⟨u, 6, 12, by omega, by omega, (s1.trans s2).of_eq (by dsimp only [uwrAc.res, uwrBc.res]) (by dsimp only [uwrAc.res, uwrBc.res]),
      by rw [p', if_neg (by omega)], (R _).trans g7, (R _).trans g28, (R _).trans g15,
      fun q hq => (R q).trans (rp q hq), fun a => (mp' a).trans (mp a)⟩

private theorem split_run_cold {tbl w g V : Nat} (hw : w ≤ 54) (hg : g ≤ 11) (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = uwrP 18 →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, WDp.sc w g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (WDp.ent tbl 11 d) → s.getReg .x9 = BitVec.ofNat 64 (WDp.ent tbl g (V - d)) →
    let x := WotsCode.find (WDp.sc w g V) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ ColdSteps s k c t ∧
      t.pc = uwrP 32 ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (WDp.ent tbl 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (WDp.ent tbl g (V - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (cntW w g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    have he : WDp.ent tbl 11 d + 16 < 0x100000 ∧ WDp.ent tbl 11 d % 8 = 0 ∧ WDp.ent tbl g (V - d) + 16 < 0x100000 ∧ WDp.ent tbl g (V - d) % 8 = 0 ∧ 8 ≤ WDp.ent tbl g (V - d) := by
      unfold WDp.ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run_cold s hpc (x := cntW w 11 d) (y := cntW w g (V - d)) hr128
      (WDp.cnt_lt64 hw (by omega) _) (WDp.cnt_lt64 hw hg _)
      (by rw [h8]; exact safeAv he.2.1 (by omega) (Or.inl (by unfold VM_LO; omega)))
      (by rw [h9]; exact safeAv he.2.2.2.1 (by omega) (Or.inl (by unfold VM_LO; omega)))
      (by rw [h8]; exact hdp 11 (by omega) d (by omega)) (by rw [h9]; exact hdp g hg (V - d) (by omega)) h11 h12
    change t1.pc = if r < WDp.sc w g V d then _ else _ at p1
    by_cases hlt : r < WDp.sc w g V d
    · have hx : x = (d, r) := by simp only [x]; rw [WotsCode.find, if_pos hlt]
      rw [if_pos hlt] at p1; rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = WotsCode.find (WDp.sc w g V) fuel (d + 1) (r - WDp.sc w g V d) := by simp only [x]; rw [WotsCode.find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := WDp.sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := WotsCode.find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      have s2 := uwr_cold 25 7 uwrDc (by decide) t1 p1 (by simp [Result.obligsSafe, uwrDc.res, Oblig.allSafe])
      set t2 := uwrDc.res.toState t1
      have p2 : t2.pc = uwrP 18 := by simp only [t2, Result.toState_pc, uwrDc.res, E.eval]; decide
      have r2 : RegsPreserved [.x8, .x9, .x11, .x12, .x29] t1 t2 := SymState.regsPreserved rfl t1 _
      have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
      have hs := div_sub (N := WDp.sc w g V d) (R := r) (by omega) hr128
      dsimp only [WDp.sc] at hs
      have hmod_id : ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := fun n => BitVec.eq_of_toNat_eq (by simp)
      have b11 : t2.getReg .x11 = BitVec.ofNat 64 (r - WDp.sc w g V d) := by
        simp only [t2, Result.toState_getReg, uwrDc.res, RegFile.get, E.eval, BinOp.eval, r1 .x11 (by decide), h11, a7]
        simpa only [hmod_id, WDp.sc] using hs.1
      have b12 : t2.getReg .x12 = BitVec.ofNat 64 ((r - WDp.sc w g V d) / 2 ^ 64) := by
        simp only [t2, Result.toState_getReg, uwrDc.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, r1 .x11 (by decide), r1 .x12 (by decide), h11, h12, a7, a28]
        simpa only [hmod_id, WDp.sc] using hs.2
      have b8 : t2.getReg .x8 = BitVec.ofNat 64 (WDp.ent tbl 11 (d + 1)) := by
        simp only [t2, Result.toState_getReg, uwrDc.res, RegFile.get, E.eval, BinOp.eval, r1 .x8 (by decide), h8]
        rw [← BitVec.ofNat_add]; congr 1
      have b9 : t2.getReg .x9 = BitVec.ofNat 64 (WDp.ent tbl g (V - (d + 1))) := by
        simp only [t2, Result.toState_getReg, uwrDc.res, RegFile.get, E.eval, BinOp.eval, r1 .x9 (by decide), h9]
        have hsub : BitVec.ofNat 64 (WDp.ent tbl g (V - d)) + 18446744073709551608#64 = BitVec.ofNat 64 (WDp.ent tbl g (V - d)) - BitVec.ofNat 64 8 := by bv_omega
        rw [hsub, bv_ofNat_sub (by omega) (by omega)]; congr 1; unfold WDp.ent; omega
      have H := split_run_cold hw hg hV ht8 htb fuel (d + 1) (r - WDp.sc w g V d) t2 p2
        (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy) hr' (by omega) (by omega) b11 b12 b8 b9
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by dsimp only [uwrDc.res]; omega, by dsimp only [uwrDc.res]; omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

theorem unrankWots_cold (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmlo : (s.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48) (hsp_hi : 0xfe0000 + 48 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ ColdSteps s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have F : htW l ≤ 54 ∧ htV l ≤ 445 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := WDp.split_math hl hrk
  have hRlt := WDp.cnt_right_lt hl (htV l - (WotsCode.find (WDp.sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have eSp : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hS, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · omega
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := eSp 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := eSp 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := eSp 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := eSp 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := eSp 16 (by omega)
  have s0 := uwr_cold 0 6 uwrPc (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, uwrPc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)))
  set t0 := uwrPc.res.toState s
  have p0 : t0.pc = uwrP 6 := by simp only [t0, Result.toState_pc, uwrPc.res, E.eval]; decide
  have a2 : t0.getReg .x2 = BitVec.ofNat 64 S := e0
  have r0 : RegsPreserved [.x2] s t0 := SymState.regsPreserved rfl s _
  have m0_eq : ∀ a, t0.getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [t0, Result.toState_getMem, uwrPc.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  have m0 : MemEqOutside [(S, S + 48)] s t0 := fun a ha => by
    have := ha _ List.mem_cons_self; simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have n0 : a ≠ BitVec.ofNat 64 S := by simpa using n 0 (by omega)
    rw [m0_eq, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg n0]
  have q1 : t0.getMem (BitVec.ofNat 64 S) = s.getReg .x1 := by
    rw [m0_eq, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)),
      if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  have q8 : t0.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 := by
    rw [m0_eq, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)),
      if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  have q9 : t0.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 := by
    rw [m0_eq, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  have q18 : t0.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 := by
    rw [m0_eq, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  have q19 : t0.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by rw [m0_eq, if_pos rfl]
  have d0 : DpInMem t0 (dpA l) (htW l) (htV l) := fun k hk x hx => by
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]; exact hdp k hk x hx
  have hmt : MetaAt t0 m l := fun i hi => by
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega)]; exact hm i hi
  have g1 : t0.getMem (m + 96#64) = BitVec.ofNat 64 (dpA l) := hmt.get (i := 12) hl (by decide)
  have g2 : t0.getMem (m + 24#64) = BitVec.ofNat 64 (htL l) := hmt.get (i := 3) hl (by decide)
  have g3 : t0.getMem (m + 40#64) = BitVec.ofNat 64 (htV l) := hmt.get (i := 5) hl (by decide)
  have mv : ∀ j, j % 8 = 0 → j < 128 → safeAccessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have hto : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact safeAccessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)
      (Or.inr (by rw [hto]; unfold VM_HI; omega))
  have t0_10 : t0.getReg .x10 = m := (r0 _ (by decide)).trans ha0
  have s1 := uwr_cold 6 12 uwrQc (by decide) t0 p0 (by
    simp only [Result.obligsSafe, uwrQc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t0_10]
    exact ⟨mv 40 (by decide) (by decide), mv 24 (by decide) (by decide), mv 96 (by decide) (by decide)⟩)
  set t1 := uwrQc.res.toState t0
  have p1 : t1.pc = uwrP 18 := by simp only [t1, Result.toState_pc, uwrQc.res, E.eval]; decide
  have r1 : RegsPreserved [.x5, .x6, .x8, .x9, .x18] t0 t1 := SymState.regsPreserved rfl t0 _
  have m1 : ∀ a, t1.getMem a = t0.getMem a := SymState.memEq_of_nil rfl t0 _
  have b8 : t1.getReg .x8 = BitVec.ofNat 64 (WDp.ent (dpA l) 11 0) := by
    simp only [t1, Result.toState_getReg, uwrQc.res, RegFile.get, E.eval, BinOp.eval, t0_10, g1, g2, g3]; clear * - hl; interval_cases l <;> decide
  have b9 : t1.getReg .x9 = BitVec.ofNat 64 (WDp.ent (dpA l) (htRight l) (htV l)) := by
    simp only [t1, Result.toState_getReg, uwrQc.res, RegFile.get, E.eval, BinOp.eval, t0_10, g1, g2, g3]; clear * - hl; interval_cases l <;> decide
  have b18 : t1.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    simp only [t1, Result.toState_getReg, uwrQc.res, RegFile.get, E.eval, BinOp.eval, t0_10, g1, g2, g3]; clear * - hl; interval_cases l <;> decide
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ :=
    split_run_cold fw fg' fV f8 fb (htV l + 1) 0 rk t1 p1
      (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) ms mr (by omega)
      ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
      ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize WotsCode.find (WDp.sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  have s3 := uwr_cold 32 3 uwrFc (by decide) t2 p2 (by simp [Result.obligsSafe, uwrFc.res, Oblig.allSafe])
  set t3 := uwrFc.res.toState t2
  have p3 : t3.pc = uwrP 35 := by simp only [t3, Result.toState_pc, uwrFc.res, E.eval]; decide
  have r3 : RegsPreserved [.x10, .x11, .x12] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have e10_3 : t3.getReg .x10 = BitVec.ofNat 64 x.2 := c11
  have e11_3 : t3.getReg .x11 = BitVec.ofNat 64 (x.2 / 2 ^ 64) := c12
  have e12_3 : t3.getReg .x12 = BitVec.ofNat 64 R := c15
  have hdec35 : decodeInstruction 0xb49ff0ef#32 = some (.base (.JAL .x1 0x1ffb48#21)) := rfl
  have hcold35 : ColdPC (uwrP 35) := coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 35 (by decide)
  have s4 := PSteps.of_jal (P := ColdPC)
    ((CodeAt.fetch_at codeAt_SG_unrank_wots 35 0xb49ff0ef#32 rfl t3 p3).trans hdec35)
    (by rw [p3]; exact hcold35)
  set t4 := (t3.setReg .x1 (t3.pc + 4#64)).setPC (t3.pc + signExtend21 (0x1ffb48#21))
  have p4 : t4.pc = SG_PC_divmod_128_64 := by change t3.pc + _ = _; rw [p3]; decide
  have g1_4 : t4.getReg .x1 = uwrP 36 := by change t3.pc + 4#64 = _; rw [p3]; decide
  have r4 : RegsPreserved [.x1] t3 t4 := fun r hr => by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have m4 : ∀ a, t4.getMem a = t3.getMem a := fun _ => rfl
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ :=
    divmod128_64_cold t4 p4 (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
      ((r4 _ (by decide)).trans e10_3) ((r4 _ (by decide)).trans e11_3) ((r4 _ (by decide)).trans e12_3)
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (WDp.cnt_lt64 fw (by omega) _))] at i10
  have p5' : t5.pc = uwrP 36 := by rw [p5, g1_4]; decide
  have s6 := uwr_cold 36 5 uwrGc (by decide) t5 p5' (by simp [Result.obligsSafe, uwrGc.res, Oblig.allSafe])
  set t6 := uwrGc.res.toState t5
  have p6 : t6.pc = uwrP 41 := by simp only [t6, Result.toState_pc, uwrGc.res, E.eval]; decide
  have r6 : RegsPreserved [.x11, .x13, .x14, .x19] t5 t6 := SymState.regsPreserved rfl t5 _
  have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
  have j19 : t6.getReg .x19 = t5.getReg .x12 := rfl
  have j11 : t6.getReg .x11 = t5.getReg .x8 := rfl
  have j13 : t6.getReg .x13 = BitVec.ofNat 64 0x1260 := rfl
  have j14 : t6.getReg .x14 = BitVec.ofNat 64 11 := rfl
  have hdec41 : decodeInstruction 0x030000ef#32 = some (.base (.JAL .x1 0x30#21)) := rfl
  have hcold41 : ColdPC (uwrP 41) := coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 41 (by decide)
  have s7 := PSteps.of_jal (P := ColdPC)
    ((CodeAt.fetch_at codeAt_SG_unrank_wots 41 0x030000ef#32 rfl t6 p6).trans hdec41)
    (by rw [p6]; exact hcold41)
  set t7 := (t6.setReg .x1 (t6.pc + 4#64)).setPC (t6.pc + signExtend21 (0x30#21))
  have p7 : t7.pc = SG_PC_unrank_half := by change t6.pc + _ = _; rw [p6]; decide
  have n1 : t7.getReg .x1 = uwrP 42 := by change t6.pc + 4#64 = _; rw [p6]; decide
  have r7 : RegsPreserved [.x1] t6 t7 := fun r hr => by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have m7 : ∀ a, t7.getMem a = t6.getMem a := fun _ => rfl
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := half_run_cold fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 p7 (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by omega) (by omega)
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  have p8' : t8.pc = uwrP 42 := by rw [p8, n1]; decide
  have s9 := uwr_cold 42 3 uwrHc (by decide) t8 p8' (by simp [Result.obligsSafe, uwrHc.res, Oblig.allSafe])
  set t9 := uwrHc.res.toState t8
  have p9 : t9.pc = uwrP 45 := by simp only [t9, Result.toState_pc, uwrHc.res, E.eval]; decide
  have r9 : RegsPreserved [.x10, .x11, .x14] t8 t9 := SymState.regsPreserved rfl t8 _
  have m9 : ∀ a, t9.getMem a = t8.getMem a := SymState.memEq_of_nil rfl t8 _
  have hdec45 : decodeInstruction 0x020000ef#32 = some (.base (.JAL .x1 0x20#21)) := rfl
  have hcold45 : ColdPC (uwrP 45) := coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 45 (by decide)
  have s10 := PSteps.of_jal (P := ColdPC)
    ((CodeAt.fetch_at codeAt_SG_unrank_wots 45 0x020000ef#32 rfl t9 p9).trans hdec45)
    (by rw [p9]; exact hcold45)
  set t10 := (t9.setReg .x1 (t9.pc + 4#64)).setPC (t9.pc + signExtend21 (0x20#21))
  have p10 : t10.pc = SG_PC_unrank_half := by change t9.pc + _ = _; rw [p9]; decide
  have v1 : t10.getReg .x1 = uwrP 46 := by change t9.pc + 4#64 = _; rw [p9]; decide
  have r10 : RegsPreserved [.x1] t9 t10 := fun r hr => by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have m10 : ∀ a, t10.getMem a = t9.getMem a := fun _ => rfl
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := half_run_cold fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    p10 (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact d0 k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans k19) ((r10 _ (by decide)).trans (k9.trans c9))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans k18)
  have p11' : t11.pc = uwrP 46 := by rw [p11, v1]; decide
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R68 : RegsPreserved WDp.midClob t2 t8 :=
    (((((r3.trans r4 (c := WDp.midClob) (by decide) (by decide)).trans r5 (c := WDp.midClob) (by decide) (by decide)).trans r6 (c := WDp.midClob) (by decide) (by decide)).trans r7
      (c := WDp.midClob) (by decide) (by decide)).trans r8 (c := WDp.midClob) (by decide) (by decide))
  have R11 : RegsPreserved WDp.midClob t0 t11 :=
    ((((r1.trans r2 (c := WDp.midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := WDp.midClob) (fun _ h => h) (by decide)).trans r10
      (c := WDp.midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  have t11_2 : t11.getReg .x2 = BitVec.ofNat 64 S := (R11 _ (by decide)).trans a2
  have eS : ∀ j, t11.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [t11_2, ← BitVec.ofNat_add]
  have s12a := uwr_cold 46 6 uwrRc (by decide) t11 p11' (by
    simp only [Result.obligsSafe, uwrRc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eS 32]; exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
    · rw [eS 24]; exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
    · rw [eS 16]; exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
    · rw [eS 8]; exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
    · rw [t11_2]; exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)))
  set t12a := uwrRc.res.toState t11
  have p12a : t12a.pc = uwrP 52 := by simp only [t12a, Result.toState_pc, uwrRc.res, E.eval]; decide
  have hret52 : ColdPC (uwrP 52) := coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 52 (by decide)
  have s12b := PSteps.of_ret (P := ColdPC) codeAt_SG_unrank_wots 52 rfl t12a p12a (by rw [p12a]; exact hret52)
  set t12 := t12a.setPC (t12a.getReg .x1 &&& ~~~1#64)
  have r12a : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] t11 t12a := SymState.regsPreserved rfl t11 _
  have m12a : ∀ a, t12a.getMem a = t11.getMem a := SymState.memEq_of_nil rfl t11 _
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans (s12a.trans s12b),
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · dsimp only [uwrPc.res, uwrQc.res, uwrFc.res, uwrGc.res, uwrHc.res, uwrRc.res]; omega
  · dsimp only [uwrPc.res, uwrQc.res, uwrFc.res, uwrGc.res, uwrHc.res, uwrRc.res]; omega
  · change t12a.getReg .x1 &&& ~~~1#64 = _
    have hx1 : t12a.getReg .x1 = t11.getMem (BitVec.ofNat 64 S) := by
      simp only [t12a, Result.toState_getReg, uwrRc.res, RegFile.get, E.eval, BitVec.add_zero, t11_2]
    rw [hx1, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · rw [MachineState.getReg_setPC]
    by_cases e2 : r = .x2
    · rw [e2]; change t11.getReg .x2 + 48#64 = _; rw [eS 48, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8]; change t11.getMem (t11.getReg .x2 + 8#64) = _; rw [eS 8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9]; change t11.getMem (t11.getReg .x2 + 16#64) = _; rw [eS 16, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18]; change t11.getMem (t11.getReg .x2 + 24#64) = _; rw [eS 24, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19]; change t11.getMem (t11.getReg .x2 + 32#64) = _; rw [eS 32, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12a r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [WDp.midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [MachineState.getMem_setPC, m12a, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [MachineState.getMem_setPC, m12a, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from (BitVec.ofNat_add ..).symm]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega

/-! ### The offer (`NAT_PC_u_offer`, native on `emuSignImage`) -/

theorem oA_run (s : MachineState) (hpc : s.pc = uoP 0) (pt e : Nat) (h16 : s.getReg .x16 = BitVec.ofNat 64 pt) (h21 : s.getReg .x21 = BitVec.ofNat 64 e)
    (hp : pt % 8 = 0 ∧ pt + 16 ≤ 2 ^ 24) (he : e % 8 = 0 ∧ e + 16 ≤ 2 ^ 24) : ∃ t, Steps emuSignImage s 5 5 t ∧ t.pc = uoP 5 ∧
    t.getReg .x26 = s.getReg .x26 + 18446744073709551615#64 ∧ RegsPreserved [.x26, .x28, .x29] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (pt + 8) then s.getMem (BitVec.ofNat 64 (e + 8)) else if a = BitVec.ofNat 64 pt then s.getMem (BitVec.ofNat 64 e) else s.getMem a := by
  have e1 : BitVec.ofNat 64 pt + 8#64 = BitVec.ofNat 64 (pt + 8) := (BitVec.ofNat_add ..).symm
  have e2 : BitVec.ofNat 64 e + 8#64 = BitVec.ofNat 64 (e + 8) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uo_steps 0 5 oA (by decide) s hpc ?_, by simp only [Result.toState_pc, oA.res, E.eval]; decide, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligs, oA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16, h21, e1, e2, BitVec.add_zero, av hp.1 (by omega), av he.1 (by omega),
      av (n := pt + 8) (by omega) (by omega), av (n := e + 8) (by omega) (by omega), and_true]
  · rw [← e1, ← e2, ← h16, ← h21, ← BitVec.add_zero (s.getReg .x16), BitVec.add_zero (s.getReg .x16)]
    have : (oA.res.toState s).getMem a = if a = s.getReg .x16 + 8#64 then s.getMem (s.getReg .x21 + 8#64) else if a = s.getReg .x16 + 0#64 then s.getMem (s.getReg .x21) else s.getMem a := rfl
    rwa [BitVec.add_zero] at this

theorem div_run (s : MachineState) (hpc : s.pc = uoP 6) (ly A : Nat) (w0 w1 w2 : Word) (h12 : s.getReg .x12 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 24 ≤ 2 ^ 24)
    (m0 : s.getMem (BitVec.ofNat 64 A) = w0) (m1 : s.getMem (BitVec.ofNat 64 (A + 8)) = w1) (m2 : s.getMem (BitVec.ofNat 64 (A + 16)) = w2)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) (h14 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps emuSignImage s k c t ∧ t.pc = uoP 30 ∧ X / N_HTX ly < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N_HTX ly) ∧
      t.getReg .x28 = BitVec.ofNat 64 (X % N_HTX ly % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N_HTX ly / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro X
  obtain ⟨q, R, hq, hX, hR, hN, eQ, er0, er1⟩ := div_est ly w0 w1 w2
  have hX : q * N_HTX ly + R = X := hX
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := (BitVec.ofNat_add ..).symm
  have e16 : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 16) := (BitVec.ofNat_add ..).symm
  have hNp := nHtx_pos ly
  set N := N_HTX ly
  have sB := uo_steps 6 17 oB (by decide) s hpc (by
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
  have sB : Steps emuSignImage s 17 29 (oB.res.toState s) := sB
  generalize oB.res.toState s = u at *
  have hRh : R / 2 ^ 64 < 2 ^ 64 := by omega
  have hNh : N / 2 ^ 64 < 2 ^ 64 := by omega
  have hRl : R % 2 ^ 64 < 2 ^ 64 := by omega
  have hNl : N % 2 ^ 64 < 2 ^ 64 := by omega
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hRh, bv_ofNat_toNat_of_lt hNh, decide_eq_true_eq] at up
  have fin : ∀ (qF RF : Nat), RF < N → qF * N + RF = X → X / N = qF ∧ X % N = RF := fun qF RF h h' => by
    have : X = N * qF + RF := by rw [← h', Nat.mul_comm]
    exact ⟨by rw [this, Nat.mul_add_div hNp, Nat.div_eq_of_lt h, Nat.add_zero], by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
  have small : ∀ (v : MachineState) (k c : Nat), R < N → k ≤ 24 → c ≤ 36 → Steps emuSignImage s k c v → v.pc = uoP 30 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps emuSignImage s k c t ∧ t.pc = uoP 30 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    fun v k c h hk hc sv pv rv mv => by
      obtain ⟨f1, f2⟩ := fin q R h hX
      exact ⟨v, k, c, hk, hc, sv, pv, by omega, by rw [rv, u30, f1], by rw [rv, u28, f2], by rw [rv, u29, f2], fun r hr => (rv r).trans (ur r hr), fun a => (mv a).trans (um a)⟩
  have big : ∀ (v : MachineState) (k c : Nat), N ≤ R → k ≤ 19 → c ≤ 31 → Steps emuSignImage s k c v → v.pc = uoP 25 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps emuSignImage s k c t ∧ t.pc = uoP 30 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := fun v k c h hk hc sv pv rv mv => by
    obtain ⟨f1, f2⟩ := fin (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    obtain ⟨d0, d1⟩ := div_sub h (by omega)
    have v28 := (rv .x28).trans u28
    have v29 := (rv .x29).trans u29
    have v30 := (rv .x30).trans u30
    have v13 := ((rv .x13).trans (ur _ (by decide))).trans h13
    have v14 := ((rv .x14).trans (ur _ (by decide))).trans h14
    have sE : Steps emuSignImage v 5 5 _ := uo_steps 25 5 oE (by decide) v pv (by simp [Result.obligs, oE.res, Oblig.all])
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
  have sC : Steps emuSignImage u 1 1 _ := uo_steps 23 1 oC (by decide) u up (by simp [Result.obligs, oC.res, Oblig.all])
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
    have sD : Steps emuSignImage v 1 1 _ := uo_steps 24 1 oD (by decide) v pC (by simp [Result.obligs, oD.res, Oblig.all])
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

/-- The two tests of the quotient `Q` (branches to `NAT_PC_vm_cb_word` on hit, `uoP 33` on miss). -/
theorem test_run (s : MachineState) (hpc : s.pc = uoP 30) (Q lim T cr : Nat) (hQ : Q < 2 ^ 64) (hl : lim < 2 ^ 64) (hT : 0 < T ∧ T < 2 ^ 64) (hc : cr < 2 ^ 64)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h9 : s.getReg .x9 = BitVec.ofNat 64 lim) (h23 : s.getReg .x23 = BitVec.ofNat 64 T) (h17 : s.getReg .x17 = BitVec.ofNat 64 cr) :
    ∃ t k c, k ≤ 3 ∧ c ≤ 6 ∧ Steps emuSignImage s k c t ∧ t.pc = (if Q < lim ∧ Q % T = cr then NAT_PC_vm_cb_word else uoP 33) ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sG : Steps emuSignImage s 1 1 _ := uo_steps 30 1 oG (by decide) s hpc (by simp [Result.obligs, oG.res, Oblig.all])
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
    have sH : Steps emuSignImage u 2 5 _ := uo_steps 31 2 oH (by decide) u pG (by simp [Result.obligs, oH.res, Oblig.all])
    refine ⟨_, 3, 6, le_rfl, le_rfl, sG.trans sH, ?_, fun r hr => (SymState.regsPreserved (clob := [.x6]) rfl u _ r hr).trans (rG r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mG a)⟩
    have hr : rv64_remu (BitVec.ofNat 64 Q) (BitVec.ofNat 64 T) = BitVec.ofNat 64 (Q % T) := by
      unfold rv64_remu
      rw [if_neg (by simpa using ofN_ne hT.2 (by decide) (by omega : T ≠ 0))]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hT.2, bv_ofNat_toNat_of_lt ((Nat.mod_le _ _).trans_lt hQ)]
    simp only [Result.toState_pc, oH.res, E.eval, BinOp.eval, CmpOp.eval, rG, h30, h23, h17, hr, beq_iff_eq]
    by_cases d : Q % T = cr
    · rw [if_pos (by rw [d]), if_pos ⟨c, d⟩]
    · rw [if_neg (ofN_ne ((Nat.mod_le _ _).trans_lt hQ) hc d), if_neg (fun h => d h.2)]; decide
  · rw [if_neg c] at pG
    exact ⟨u, 1, 1, by decide, by decide, sG, by rw [pG, if_neg fun h => c h.1], fun r _ => rG r, mG⟩

/-! ### The cold word (`u_word` at `SG_PC_u_word` on `signImage`, 27 words) -/

private theorem ucnt_tail_cold (u : MachineState) (hu : u.pc = uwP 17) (c n : Nat) (hn : n + 1 < 100)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (n + 1)) : ∃ t, ColdSteps u 3 3 t ∧
      t.pc = (if n = 0 then uwP 20 else uwP 14) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x5, .x6] u t ∧ ∀ a, t.getMem a = u.getMem a := by
  refine ⟨_, uw_cold 17 3 wG (by decide) u hu (by simp [Result.obligsSafe, wG.res, Oblig.allSafe]), ?_, ?_, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · simp only [Result.toState_pc, wG.res, E.eval, BinOp.eval, CmpOp.eval, h6, ofN_dec, bne_iff_ne]
    by_cases h0 : n = 0
    · rw [if_pos h0, if_neg (by rw [h0]; exact fun h => h rfl)]; decide
    · rw [if_neg h0, if_pos (ofN_ne (by omega) (by decide) h0)]; decide
  · change u.getReg .x5 + 8#64 = _; rw [h5]; exact (BitVec.ofNat_add ..).symm
  · change u.getReg .x6 + 18446744073709551615#64 = _; rw [h6, ofN_dec]

private theorem ucnt_cmp_cold (s : MachineState) (hpc : s.pc = uwP 14) (c d w1 : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if d = w1 then uwP 16 else uwP 17) ∧ RegsPreserved [.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e5 : s.getReg .x5 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [h5, ← BitVec.ofNat_add, show 0x1000 + 8 * c + 608 = 0x1260 + 8 * c by omega]
  refine ⟨_, uw_cold 14 2 wE (by decide) s hpc (by
      simp only [Result.obligsSafe, wE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e5]
      exact safeAv (by omega) (by omega) (Or.inl (by unfold VM_LO; omega))), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wE.res, E.eval, BinOp.eval, CmpOp.eval, e5, h7, hm, bne_iff_ne]
  by_cases h : d = w1
  · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]; decide
  · rw [if_neg h, if_pos (ofN_ne hd hw h)]; decide

private theorem ucnt_inc_cold (s : MachineState) (hpc : s.pc = uwP 16) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = uwP 17 ∧ t.getReg .x28 = s.getReg .x28 + 1#64 ∧
    RegsPreserved [.x28] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uw_cold 16 1 wF (by decide) s hpc (by simp [Result.obligsSafe, wF.res, Oblig.allSafe]), by simp only [Result.toState_pc, wF.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem ucnt_step_cold (s : MachineState) (hpc : s.pc = uwP 14) (c d w1 n k : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64) (hn : n + 1 < 100)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : s.getReg .x6 = BitVec.ofNat 64 (n + 1)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 k) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t j, j ≤ 6 ∧ ColdSteps s j j t ∧ t.pc = (if n = 0 then uwP 20 else uwP 14) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ t.getReg .x28 = BitVec.ofNat 64 (k + if d = w1 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t1, s1, p1, r1, m1⟩ := ucnt_cmp_cold s hpc c d w1 hc hd hw h5 h7 hm
  by_cases h : d = w1
  · rw [if_pos h] at p1
    obtain ⟨t2, s2, p2, v2, r2, m2⟩ := ucnt_inc_cold t1 p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := ucnt_tail_cold t2 p2 c n hn (by rw [r2 _ (by decide), r1 _ (by decide), h5]) (by rw [r2 _ (by decide), r1 _ (by decide), h6])
    refine ⟨t, 6, le_rfl, (s1.trans s2).trans s3, p3, v5, v6, ?_, ?_, fun a => by rw [m3, m2, m1]⟩
    · rw [r3 _ (by decide), v2, r1 _ (by decide), h28, if_pos h]; exact (BitVec.ofNat_add ..).symm
    · exact (r1.trans r2 (c := [.x5, .x6, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide)
  · rw [if_neg h] at p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := ucnt_tail_cold t1 p1 c n hn (by rw [r1 _ (by decide), h5]) (by rw [r1 _ (by decide), h6])
    exact ⟨t, 5, by decide, s1.trans s3, p3, v5, v6, by rw [r3 _ (by decide), r1 _ (by decide), h28, if_neg h, Nat.add_zero],
      r1.trans r3 (by decide) (by decide), fun a => by rw [m3, m1]⟩

private theorem ucnt_loop_cold (w1 : Nat) (hw : w1 < 2 ^ 64) (v : List Nat) (hv : v.length ≤ 22) (hvl : ∀ x ∈ v, x < 2 ^ 64) :
    ∀ (n c k : Nat) (s : MachineState), c + n + 1 = v.length → k + n + 1 ≤ 22 → s.pc = uwP 14 →
      (∀ i < v.length, s.getMem (BitVec.ofNat 64 (0x1260 + 8 * i)) = BitVec.ofNat 64 (v.getD i 0)) →
      s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c) → s.getReg .x6 = BitVec.ofNat 64 (n + 1) → s.getReg .x7 = BitVec.ofNat 64 w1 → s.getReg .x28 = BitVec.ofNat 64 k →
      ∃ t j, j ≤ 6 * (n + 1) ∧ ColdSteps s j j t ∧ t.pc = uwP 20 ∧ t.getReg .x28 = BitVec.ofNat 64 (k + (v.drop c).count w1) ∧
        RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, c, k, s, hlen, hk, hpc, hm, h5, h6, h7, h28 => by
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, -, -, v28, r, m⟩ := ucnt_step_cold s hpc c (v.getD c 0) w1 0 k (by omega) (by rw [List.getD_eq_getElem _ _ hcl]; exact hvl _ (List.getElem_mem hcl)) hw (by decide) h5 h6 h7 h28 (hm c hcl)
    refine ⟨t, j, hj, st, by simpa using p, ?_, r, m⟩
    have hdrop : v.drop c = [v[c]] := by
      have h1 := List.drop_eq_getElem_cons hcl
      have h2 : v.drop (c + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2]
    rw [v28, hdrop, List.count_singleton, ← List.getElem_eq_getD (h := hcl)]; simp only [beq_iff_eq]
  | n + 1, c, k, s, hlen, hk, hpc, hm, h5, h6, h7, h28 => by
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step_cold s hpc c (v.getD c 0) w1 (n + 1) k (by omega) (by rw [List.getD_eq_getElem _ _ hcl]; exact hvl _ (List.getElem_mem hcl)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at p
    obtain ⟨t', j', hj', st', p', w28, r', m'⟩ := ucnt_loop_cold w1 hw v hv hvl n (c + 1) _ t (by omega) (by split <;> omega) p (fun c h => (m _).trans (hm c h)) v5 v6 ((r _ (by decide)).trans h7) v28
    refine ⟨t', j + j', by omega, st.trans st', p', ?_, r.trans r' (fun _ h => h) (fun _ h => h), fun a => (m' a).trans (m a)⟩
    rw [w28, List.drop_eq_getElem_cons hcl, List.count_cons, ← List.getElem_eq_getD (h := hcl)]
    simp only [beq_iff_eq]; congr 1; omega

theorem ubA (k : Nat) : BitVec.ofNat 64 UB + BitVec.ofNat 64 k = BitVec.ofNat 64 (UB + k) := (BitVec.ofNat_add ..).symm

private theorem wA_run_cold (s : MachineState) (hpc : s.pc = uwP 0) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h8 : F % 8 = 0) (hF : 0xfe0000 + 48 ≤ F) (hFhi : F + 144 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = uwP 1 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (F + 136) then s.getReg .x1 else s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 0 1 wA (by decide) s hpc ?_, by simp only [Result.toState_pc, wA.res, E.eval]; decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (List.not_mem_nil), fun a => ?_⟩
  · simp only [Result.obligsSafe, wA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h2, e]
    exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
  · rw [← e, ← h2]; rfl

private theorem wB_run_cold (s : MachineState) (hpc : s.pc = uwP 1) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_unrank_wots ∧
      t.getReg .x1 = uwP 5 ∧ t.getReg .x10 = ub s 104 ∧ t.getReg .x11 = s.getReg .x28 ∧ t.getReg .x12 = s.getReg .x29 ∧
      RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_cold 1 4 wB (by decide) s hpc ?_, by simp only [Result.toState_pc, wB.res, E.eval],
    by simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, h27, ubA]
  all_goals simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

private theorem wC_run_cold (s : MachineState) (hpc : s.pc = uwP 5) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmlo : 0xfe0000 ≤ m) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_fold_ok ∧ t.getReg .x1 = uwP 8 ∧ t.getReg .x10 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      RegsPreserved [.x1, .x6, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 5 3 wC (by decide) s hpc ?_, by simp only [Result.toState_pc, wC.res, E.eval],
    by simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h27, hm', e]
    exact ⟨safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), by decide⟩
  · simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval, BinOp.eval, h27, hm', e]

private theorem wD_run_cold (s : MachineState) (hpc : s.pc = uwP 8) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmlo : 0xfe0000 ≤ m) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = uwP 14 ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      t.getReg .x7 = s.getMem (BitVec.ofNat 64 (m + 32)) + 18446744073709551615#64 ∧ t.getReg .x28 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  have e' : BitVec.ofNat 64 m + 32#64 = BitVec.ofNat 64 (m + 32) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 8 6 wD (by decide) s hpc ?_, by simp only [Result.toState_pc, wD.res, E.eval]; decide, rfl, ?_, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wD.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h27, hm', e, e']
    exact ⟨safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), by decide⟩
  all_goals simp only [Result.toState_getReg, wD.res, RegFile.get, E.eval, BinOp.eval, h27, hm', e, e']

private theorem wH_run_cold (s : MachineState) (hpc : s.pc = uwP 20) (k : Nat) (hk : k < 2 ^ 64) (P : Prop) [Decidable P] (h28 : s.getReg .x28 = BitVec.ofNat 64 k)
    (h10 : s.getReg .x10 = if P then 3#64 else 0#64) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if k < 3 ∧ P then SG_PC_u_hit else uwP 21) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_cold 20 1 wH (by decide) s hpc (by simp [Result.obligsSafe, wH.res, Oblig.allSafe]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wH.res, E.eval, CmpOp.eval, h28, h10, BitVec.ult, bv_ofNat_toNat_of_lt hk, decide_eq_true_eq]
  by_cases hP : P
  · by_cases h : k < 3
    · rw [if_pos hP, if_pos (show k < (3#64 : Word).toNat from h), if_pos ⟨h, hP⟩] <;> decide
    · rw [if_pos hP, if_neg (show ¬ k < (3#64 : Word).toNat from h), if_neg (fun q => h q.1)]; decide
  · rw [if_neg hP, if_neg (show ¬ k < (0#64 : Word).toNat from Nat.not_lt_zero k), if_neg (fun q => hP q.2)]; decide

private theorem wI_run_cold (s : MachineState) (hpc : s.pc = uwP 21) (j : Nat) (hj : j < 2 ^ 64) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h : ub s 120 = BitVec.ofNat 64 j) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if j = 0 then ufP_cold else uwP 23) ∧ t.getReg .x5 = BitVec.ofNat 64 j ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h' : s.getMem (BitVec.ofNat 64 UB + 120#64) = BitVec.ofNat 64 j := by rw [ubA]; exact h
  refine ⟨_, uw_cold 21 2 wI (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wI.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_pc, wI.res, E.eval, BinOp.eval, CmpOp.eval, h27, h', beq_iff_eq]
    by_cases c : j = 0
    · rw [if_pos c, if_pos (by rw [c])]; decide
    · rw [if_neg c, if_neg (ofN_ne hj (by decide) c)]; decide
  · simp only [Result.toState_getReg, wI.res, RegFile.get, E.eval, BinOp.eval, h27, h']

private theorem wJ_run_cold (s : MachineState) (hpc : s.pc = uwP 23) (j : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h5 : s.getReg .x5 = BitVec.ofNat 64 (j + 1)) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = uwP 25 ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 120) then BitVec.ofNat 64 j else s.getMem a := by
  refine ⟨_, uw_cold 23 2 wJ (by decide) s hpc ?_, by simp only [Result.toState_pc, wJ.res, E.eval]; decide, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligsSafe, wJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h27]; decide
  · rw [← ofN_dec (n := j), ← h5, ← ubA, ← h27]; rfl

private theorem wK_run_cold (s : MachineState) (hpc : s.pc = uwP 25) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h8 : F % 8 = 0) (hF : 0xfe0000 + 48 ≤ F) (hFhi : F + 144 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_u_const ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 136)) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 25 2 wK (by decide) s hpc ?_, by simp only [Result.toState_pc, wK.res, E.eval], ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wK.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2, e]
    exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
  · simp only [Result.toState_getReg, wK.res, RegFile.get, E.eval, BinOp.eval, h2, e]

/-- Registers of `u_const` (cold & callback). -/
def ucClobCold : List Reg := [.x5, .x6, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23]
def ucClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x30, .x31]

/-- Cold `u_const` on `signImage` (12 instructions, stopping at sentinel `0x1eec`). -/
theorem const_run_cold (s : MachineState) (hpc : s.pc = SG_PC_u_const) (U : Up) (pt : Nat)
    (hU : UpOK U) (hUm : 0xfe0000 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (fx : UFix U s) (hp : ub s 136 = BitVec.ofNat 64 pt) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = 0x1eec#64 ∧ OC U pt t ∧ RegsPreserved ucClobCold s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := roLo; have hmm := hU.m; have hy := hU.y
  have mv := metaU hy.2 fx.mt
  have a1 : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 U.m := by rw [ubA]; exact fx.m
  have a2 : s.getMem (BitVec.ofNat 64 UB + 136#64) = BitVec.ofNat 64 pt := by rw [ubA]; exact hp
  have a3 : s.getMem (BitVec.ofNat 64 UB + 96#64) = BitVec.ofNat 64 U.cr := by rw [ubA]; exact fx.cr
  have eA : ∀ k, BitVec.ofNat 64 U.m + BitVec.ofNat 64 k = BitVec.ofNat 64 (U.m + k) := fun k => (BitVec.ofNat_add ..).symm
  have b : ∀ k, k % 8 = 0 → k ≤ 120 → safeAccessValid (BitVec.ofNat 64 (U.m + k)) 8 = true := fun k h h' =>
    safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
  have sK := symRun_cold_sound kA (CodeAt.sub codeAt_SG_u_const 0 12 (by decide)) s hpc (by
    simp only [Result.obligsSafe, kA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h27, a1, eA,
      b 72 (by decide) (by decide), b 80 (by decide) (by decide), b 88 (by decide) (by decide),
      b 64 (by decide) (by decide), b 48 (by decide) (by decide), true_and, and_true]
    decide) (by decide) (by decide)
  have pK : (kA.res.toState s).pc = 0x1eec#64 := by simp only [Result.toState_pc, kA.res, E.eval]
  have rK : RegsPreserved ucClobCold s (kA.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_, sK, pK, ?_, rK, SymState.memEq_of_nil rfl s _⟩
  constructor <;> simp only [Result.toState_getReg, kA.res, RegFile.get, E.eval, BinOp.eval, h27, a1, a2, a3, eA, mv.T, mv.lim, mv.N0, mv.N1, mv.ba, BitVec.add_zero]; rfl

/-- Standalone native `u_const` on `emuSignImage` at `NAT_PC_u_const` (13 cycles!). -/
theorem const_run (s : MachineState) (hpc : s.pc = NAT_PC_u_const) (U : Up) (pt : Nat)
    (hU : UpOK U) (_hUm : 0xfe0000 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fx : UFix U s) (hp : ub s 136 = BitVec.ofNat 64 pt) :
    ∃ t, Steps emuSignImage s 13 13 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      OC U pt t ∧ RegsPreserved ucClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := roLo; have hmm := hU.m; have hy := hU.y
  have mv := metaU hy.2 fx.mt
  have a1 : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 U.m := by rw [ubA]; exact fx.m
  have a2 : s.getMem (BitVec.ofNat 64 UB + 136#64) = BitVec.ofNat 64 pt := by rw [ubA]; exact hp
  have a3 : s.getMem (BitVec.ofNat 64 UB + 96#64) = BitVec.ofNat 64 U.cr := by rw [ubA]; exact fx.cr
  have eA : ∀ k, BitVec.ofNat 64 U.m + BitVec.ofNat 64 k = BitVec.ofNat 64 (U.m + k) := fun k => (BitVec.ofNat_add ..).symm
  have b : ∀ k, k % 8 = 0 → k ≤ 120 → accessValid (BitVec.ofNat 64 (U.m + k)) 8 = true := fun k h h' => av (by omega) (by omega)
  have sK := symRun_sound kANat codeAt_NAT_u_const s hpc (by
    simp only [Result.obligs, kANat.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, a1, eA,
      b 72 (by decide) (by decide), b 80 (by decide) (by decide), b 88 (by decide) (by decide),
      b 64 (by decide) (by decide), b 48 (by decide) (by decide), true_and, and_true]
    decide)
  have pK : (kANat.res.toState s).pc = s.getReg .x1 &&& ~~~1#64 := by simp only [Result.toState_pc, kANat.res, E.eval]; rfl
  have rK : RegsPreserved ucClob s (kANat.res.toState s) := (SymState.regsPreserved (clob := ucClobCold) rfl s _).mono (by decide)
  refine ⟨_, sK, pK, ?_, rK, SymState.memEq_of_nil rfl s _⟩
  constructor <;> simp only [Result.toState_getReg, kANat.res, RegFile.get, E.eval, BinOp.eval, h27, a1, a2, a3, eA, mv.T, mv.lim, mv.N0, mv.N1, mv.ba, BitVec.add_zero]; rfl

theorem quot24 (x : Nat) (hx : x < 2 ^ 32) : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  have : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 = BitVec.ofNat 64 (x + 1) := by
    unfold rv64_divu
    rw [if_neg (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega : 24 * (x + 1) < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : x + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left (x + 1) (show 0 < 24 by decide)
  rw [this, ofN_dec]

/-- Cold `u_hit` on `signImage` (`≤ 22` guest instructions, stopping at `0x3e08` if `w144 = 0` or `0x3e14` if `w144 = 3`). -/
theorem hit_run_cold (s : MachineState) (hpc : s.pc = SG_PC_u_hit)
    (H F tb EB y x pt : Nat) (w144 : Word) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h136 : ub s 136 = BitVec.ofNat 64 pt) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (hF1 : 0xfe0000 + 48 ≤ F)
    (hc : HitCtx H F tb EB y x pt w144 s) :
    ∃ t k c, k ≤ 22 ∧ c ≤ 85 ∧ ColdSteps s k c t ∧
      t.pc = (if w144 = 0#64 then 0x3e08#64 else 0x3e14#64) ∧
      t.getReg .x9 = BitVec.ofNat 64 tb ∧
      t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧
      (w144 = 3#64 → t.getReg .x18 = ub s 176 ∧ t.getReg .x22 = BitVec.ofNat 64 0x110000) ∧
      RegsPreserved (if w144 = 0#64 then [.x5, .x6, .x7, .x9, .x21, .x23, .x28] else [.x5, .x6, .x7, .x9, .x18, .x21, .x22, .x23, .x28]) s t ∧
      ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (UB + 144) then 1#64
        else if a = BitVec.ofNat 64 (H + 120) then BitVec.ofNat 64 (hitPair pt x y).2
        else if a = BitVec.ofNat 64 (H + 88) then BitVec.ofNat 64 (hitPair pt x y).1
        else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have hH := hc.hH; have ht := hc.ht; have hy := hc.hy
  have d : s.getReg .x21 - s.getReg .x25 = BitVec.ofNat 64 (24 * (y + 1)) := by
    rw [hc.h21, BitVec.ofNat_add, ← hc.h25, show 24 * (y + 1) = 24 * y + 24 by omega, BitVec.ofNat_add]; bv_omega
  have m1 : s.getMem (s.getReg .x27 + 128#64) = BitVec.ofNat 64 x := by rw [h27, ubA]; exact hc.hx
  have m2 : s.getMem (s.getReg .x27 + 136#64) = BitVec.ofNat 64 pt := by rw [h27, ubA]; exact h136
  have sA := uhit_cold 0 8 hAc (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, hAc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h27]; decide)
  have hAc_b : hAc.res.steps = 8 ∧ hAc.res.cycles ≤ 67 := by decide
  have a5 : (hAc.res.toState s).getReg .x5 = BitVec.ofNat 64 y := by
    change rv64_divu (s.getReg .x21 - s.getReg .x25) 24#64 + 18446744073709551615#64 = _; rw [d, quot24 y hy]
  have a6 : (hAc.res.toState s).getReg .x6 = BitVec.ofNat 64 x := m1
  have aP : (hAc.res.toState s).pc = if pt = UB + 32 then uhP_cold 11 else uhP_cold 8 := by
    have : (hAc.res.toState s).pc = if (s.getMem (s.getReg .x27 + 136#64) == s.getReg .x27 + 32#64) = true then uhP_cold 11 else uhP_cold 8 :=
      congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, m2, h27, ubA]
    rcases hp with rfl | rfl <;> decide
  have aR : RegsPreserved [.x5, .x6, .x7, .x28] s (hAc.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (hAc.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, k1, c1, hk1, hc1, s1, p1, u1_6, u1_5, r1, m1'⟩ :
      ∃ u1 k1 c1, k1 ≤ 11 ∧ c1 ≤ 70 ∧ ColdSteps s k1 c1 u1 ∧ u1.pc = uhP_cold 11 ∧
        u1.getReg .x6 = BitVec.ofNat 64 (hitPair pt x y).1 ∧ u1.getReg .x5 = BitVec.ofNat 64 (hitPair pt x y).2 ∧
        RegsPreserved [.x5, .x6, .x7, .x28] s u1 ∧ ∀ a, u1.getMem a = s.getMem a := by
    by_cases hpt32 : pt = UB + 32
    · rw [if_pos hpt32] at aP
      exact ⟨_, _, _, by omega, by omega, sA, aP, by simp [hitPair, hpt32, a6], by simp [hitPair, hpt32, a5], aR, aM⟩
    · rw [if_neg hpt32] at aP
      have sB := uhit_cold 8 3 hBc (by decide) (hAc.res.toState s) aP (by simp [Result.obligsSafe, hBc.res, Oblig.allSafe])
      have hBc_b : hBc.res.steps = 3 ∧ hBc.res.cycles = 3 := by decide
      refine ⟨_, _, _, by omega, by omega, sA.trans sB, by simp only [Result.toState_pc, hBc.res, E.eval] <;> decide, ?_, ?_,
        fun r hr => (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x28]) rfl _ _ r hr).trans (aR r hr),
        fun a => (SymState.memEq_of_nil rfl _ _ a).trans (aM a)⟩
      · simp only [hitPair, if_neg hpt32, Result.toState_getReg, hBc.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a5]
      · simp only [hitPair, if_neg hpt32, Result.toState_getReg, hBc.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a6]
  have u1_19 : u1.getReg .x19 = BitVec.ofNat 64 H := (r1 .x19 (by decide)).trans hc.h19
  have u1_27 : u1.getReg .x27 = BitVec.ofNat 64 UB := (r1 .x27 (by decide)).trans h27
  have u1_2 : u1.getReg .x2 = BitVec.ofNat 64 F := (r1 .x2 (by decide)).trans h2
  have e1 : u1.getReg .x19 + 88#64 = BitVec.ofNat 64 (H + 88) := by rw [u1_19]; exact (BitVec.ofNat_add ..).symm
  have e2 : u1.getReg .x19 + 120#64 = BitVec.ofNat 64 (H + 120) := by rw [u1_19]; exact (BitVec.ofNat_add ..).symm
  have sC := uhit_cold 11 2 hCc (by decide) u1 p1 (by
    simp only [Result.obligsSafe, hCc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2,
      safeAv (n := H + 88) (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)),
      safeAv (n := H + 120) (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)), and_true])
  have cP : (hCc.res.toState u1).pc = uhP_cold 13 := by simp only [Result.toState_pc, hCc.res, E.eval] <;> decide
  have cR : ∀ r, (hCc.res.toState u1).getReg r = u1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u1 _ r (by simp)
  have cM : ∀ a, (hCc.res.toState u1).getMem a = if a = BitVec.ofNat 64 (H + 120) then u1.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then u1.getReg .x6 else u1.getMem a := fun a => by
    rw [← e1, ← e2]; rfl
  generalize hCc.res.toState u1 = u2 at *
  have u2_27 := (cR .x27).trans u1_27
  have sD := uhit_cold 13 1 hDc (by decide) u2 cP (by simp only [Result.obligsSafe, hDc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u2_27]; decide)
  have dP : (hDc.res.toState u2).pc = uhP_cold 14 := by simp only [Result.toState_pc, hDc.res, E.eval] <;> decide
  have dR : RegsPreserved [.x5] u2 (hDc.res.toState u2) := SymState.regsPreserved rfl u2 _
  have dM : ∀ a, (hDc.res.toState u2).getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have d5 : (hDc.res.toState u2).getReg .x5 = w144 := by
    change u2.getMem (u2.getReg .x27 + 144#64) = _
    rw [u2_27, ubA, cM, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), m1']; exact hc.hw144
  generalize hDc.res.toState u2 = u3 at *
  have u3_27 := (dR .x27 (by decide)).trans u2_27
  have sE := uhit_cold 14 2 hEc (by decide) u3 dP (by simp only [Result.obligsSafe, hEc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u3_27]; decide)
  have eP : (hEc.res.toState u3).pc = uhP_cold 16 := by simp only [Result.toState_pc, hEc.res, E.eval] <;> decide
  have eR : RegsPreserved [.x6] u3 (hEc.res.toState u3) := SymState.regsPreserved rfl u3 _
  have eM : ∀ a, (hEc.res.toState u3).getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else u3.getMem a := fun a => by rw [← ubA, ← u3_27]; rfl
  generalize hEc.res.toState u3 = u4 at *
  have k4 : ∀ z, z < 2 ^ 64 → z ≠ UB + 144 → z ≠ H + 120 → z ≠ H + 88 → u4.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 z3 => by
    rw [eM, if_neg (ofN_ne z0 (by omega) z1), dM, cM, if_neg (ofN_ne z0 (by omega) z2), if_neg (ofN_ne z0 (by omega) z3), m1']
  have u4_2 : u4.getReg .x2 + 104#64 = BitVec.ofNat 64 (F + 104) := by rw [eR _ (by decide), dR _ (by decide), cR, u1_2]; exact (BitVec.ofNat_add ..).symm
  have f1 : u4.getMem (u4.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by rw [u4_2, k4 _ (by omega) (by omega) (by omega) (by omega)]; exact hc.hF104
  have f0 : safeAccessValid (u4.getReg .x2 + 104#64) 8 = true := by
    rw [u4_2]; exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega))
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  have sQ := uhit_cold 16 4 hQc (by decide) u4 eP (by
    simp only [Result.obligsSafe, hQc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2,
      safeAv (n := tb + 8) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)),
      safeAv (n := tb + 16) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), and_true])
  set u5 := hQc.res.toState u4
  have u5_9 : u5.getReg .x9 = BitVec.ofNat 64 tb := f1
  have u5_21 : u5.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) := by
    change u4.getMem (u4.getMem (u4.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k4 _ (by omega) (by omega) (by omega) (by omega)]
  have u5_23 : u5.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) := by
    change u4.getMem (u4.getMem (u4.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k4 _ (by omega) (by omega) (by omega) (by omega)]
  have r5 : RegsPreserved [.x5, .x6, .x7, .x9, .x21, .x23, .x28] s u5 := fun r hr => by
    refine (SymState.regsPreserved (clob := [.x9, .x21, .x23]) rfl u4 _ r (fun h => hr (by revert h; cases r <;> decide))).trans ?_
    rw [eR r (fun h => hr (by revert h; cases r <;> decide)), dR r (fun h => hr (by revert h; cases r <;> decide)), cR,
      r1 r (fun h => hr (by revert h; cases r <;> decide))]
  have qM : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  have m5 : ∀ a, u5.getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else if a = BitVec.ofNat 64 (H + 120) then BitVec.ofNat 64 (hitPair pt x y).2 else if a = BitVec.ofNat 64 (H + 88) then BitVec.ofNat 64 (hitPair pt x y).1 else s.getMem a := fun a => by
    rw [qM, eM, dM, cM, u1_5, u1_6, m1']
  have st5 : ColdSteps s (k1 + 2 + 1 + 2 + 4) (c1 + 2 + 1 + 2 + 4) u5 := (((s1.trans sC).trans sD).trans sE).trans sQ
  rcases hc.w144_ok with rfl | rfl
  · have p5 : u5.pc = 0x3e08#64 := by
      simp only [u5, Result.toState_pc, hQc.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5]; decide
    exact ⟨u5, _, _, by omega, by omega, st5, by rw [if_pos rfl]; exact p5, u5_9, u5_21, u5_23,
      fun h => absurd h (by decide), by rw [if_pos rfl]; exact r5, m5⟩
  · have p5 : u5.pc = uhP_cold 21 := by
      simp only [u5, Result.toState_pc, hQc.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5]; decide
    have u5_27 : u5.getReg .x27 = BitVec.ofNat 64 UB := (r5 .x27 (by decide)).trans h27
    have sU := uhit_cold 21 2 hUc (by decide) u5 p5 (by simp only [Result.obligsSafe, hUc.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u5_27]; decide)
    set u6 := hUc.res.toState u5
    have rU : RegsPreserved [.x18, .x22] u5 u6 := SymState.regsPreserved rfl u5 _
    have mU : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
    have u6_18 : u6.getReg .x18 = ub s 176 := by
      change u5.getMem (u5.getReg .x27 + 176#64) = _
      rw [u5_27, ubA, m5, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega))]
    have u6_22 : u6.getReg .x22 = BitVec.ofNat 64 0x110000 := by
      simp only [u6, Result.toState_getReg, hUc.res, RegFile.get, E.eval]
    have hUc_b : hUc.res.steps = 2 ∧ hUc.res.cycles = 2 := by decide
    refine ⟨u6, _, _, by omega, by omega, st5.trans sU, ?_, (rU .x9 (by decide)).trans u5_9,
      (rU .x21 (by decide)).trans u5_21, (rU .x23 (by decide)).trans u5_23, fun _ => ⟨u6_18, u6_22⟩, ?_, fun a => (mU a).trans (m5 a)⟩
    · rw [if_neg (by decide)]; simp only [u6, Result.toState_pc, hUc.res, E.eval]
    · rw [if_neg (by decide)]
      intro r hr
      exact (rU r (fun h => hr (by revert h; cases r <;> decide))).trans (r5 r (fun h => hr (by revert h; cases r <;> decide)))

theorem skip_eq {l W : Nat} (hW : htW l = W + 1) (ds : List Nat) : skipOK l ds = decide (ds.count W < 3 ∧ Fold.FoldOK l ds) := by
  unfold skipOK startsOf START_MAX; rw [hW, Nat.add_sub_cancel]; exact decide_eq_decide.mpr (and_congr_left' Nat.lt_succ_iff.symm)

theorem uc_sub (r : Reg) : r ∉ callerClob → r ≠ .x9 → r ≠ .x23 → r ∉ ucClob := by cases r <;> decide

/-- Cold `u_word` on `signImage` (`k ≤ 13400` guest instructions, stopping at `SG_PC_u_hit`, `ufP_cold`, or `SG_PC_u_const`). -/
private theorem word_run_cold (s : MachineState) (hpc : s.pc = uwP 0) (U : Up) (F pt rk j : Nat) (hU : UpOK U) (fx : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : 0xfe0000 + 48 ≤ F) (hF2 : F + 144 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32) :
    ∃ t k c, k ≤ 13400 ∧ c ≤ 13900 ∧ ColdSteps s k c t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (offR F pt) s t ∧
      if skipOK U.y (unrankWots U.y rk) = true then t.pc = SG_PC_u_hit ∧ WDigs t (unrankWots U.y rk) (htL U.y) ∧ ∀ y, UB ≤ y → y < UB + 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y)
      else if j = 0 then t.pc = ufP_cold else t.pc = SG_PC_u_const ∧ t.getReg .x1 = s.getReg .x1 ∧ ub t 120 = BitVec.ofNat 64 (j - 1) ∧ ub t 136 = BitVec.ofNat 64 pt := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hn1, hn2, hn3, hn4, -⟩ := numU hy.2
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have em : (BitVec.ofNat 64 U.m).toNat = U.m := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨a, sa, pa, ra, ma⟩ := wA_run_cold s hpc F h2 h8 hF (by omega)
  have ma' : MemEqOutside (offR F pt) s a := fun x hx => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [ma, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  have fa := fx.frame hU hp hF hF2 ma'
  obtain ⟨b, sb, pb, b1, b10, b11, b12, rb, mb⟩ := wB_run_cold a pa ((ra _).trans h27)
  have b2 : b.getReg .x2 = BitVec.ofNat 64 F := ((rb _ (by decide)).trans (ra _)).trans h2
  have mb' : MemEqOutside (offR F pt) s b := fun x hx => (mb x).trans (ma' x hx)
  have fb := fx.frame hU hp hF hF2 mb'
  obtain ⟨c, kc, cc, hkc, hcc, sc, ⟨pc, rc, mc⟩, dc⟩ := unrankWots_cold b pb U.y rk (BitVec.ofNat 64 U.m) hy.2 hrk fb.mt (by rw [em]; exact hmm.1) (by rw [b2, eF, em]; omega) (by rw [em]; omega) fb.dp
    (by unfold StackOK; rw [b2, eF]; omega) (by rw [b2, eF]; omega) (b10.trans fa.m) (b11.trans ((ra _).trans h28)) (b12.trans ((ra _).trans h29))
  have rsc : RegsPreserved callerClob s c := fun r hr => by
    rw [rc r hr, rb.mono (c₂ := callerClob) (by decide) r hr, ra r]
  have mc' : MemEqOutside (offR F pt) b c := fun x hx => mc x (by
    simp only [offR, stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)
  have msc : MemEqOutside (offR F pt) s c := fun x hx => (mc' x hx).trans (mb' x hx)
  have fc := fx.frame hU hp hF hF2 msc
  have keep : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → c.getMem (BitVec.ofNat 64 n) = a.getMem (BitVec.ofNat 64 n) := fun n h0 h1 h2 =>
    (mc _ (by rw [bv_ofNat_toNat_of_lt h0]; simp only [stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (mb _)
  rw [b1] at pc
  have pc : c.pc = uwP 5 := pc.trans (by decide)
  obtain ⟨d, sd, pd, d1, d10, rd, md⟩ := wC_run_cold c pc U.m ((rsc _ (by decide)).trans h27) fc.m hmm.1 (by omega) (by omega)
  have mv_c := metaU hy.2 fc.mt
  obtain ⟨hlen, hlt, _⟩ := Bud.unrankWots_ok hy.2 hrk
  obtain ⟨e, ke, hke, se, e10, pe, re, me⟩ := foldOk_cold d U.y (unrankWots U.y rk) pd hy.2
    (d10.trans mv_c.L) (fun i hi => (md _).trans (dc i hi))
    (fun i hi => by rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]; have := hlt _ (List.getElem_mem (by rw [hlen]; exact hi)); omega)
    (by rw [d1]; decide)
  rw [d1] at pe
  have pe : e.pc = uwP 8 := pe.trans (by decide)
  have mce : ∀ a, e.getMem a = c.getMem a := fun a => (me a).trans (md a)
  have fe := fc.frame hU hp hF hF2 (fun x _ => mce x)
  have mv_e := metaU hy.2 fe.mt
  obtain ⟨f, sf, pf, f5, f6, f7, f28, rf, mf⟩ := wD_run_cold e pe U.m ((re _ (by decide)).trans ((rd _ (by decide)).trans ((rsc _ (by decide)).trans h27))) fe.m hmm.1 (by omega) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, htL U.y = L + 1 := ⟨htL U.y - 1, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, htW U.y = W + 1 := ⟨htW U.y - 1, by omega⟩
  obtain ⟨g, kg, hkg, sg, pg, g28, rg, mg⟩ := ucnt_loop_cold W (by omega) (unrankWots U.y rk) (by omega) (fun x hx => by have := hlt x hx; omega) L 0 0 f (by omega) (by omega) pf
    (fun i hi => by
      rw [mf, mce]; have := dc i (by omega)
      rwa [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm] at this)
    f5 (by rw [f6, mv_e.L, hL]) (by rw [f7, mv_e.w, hW, ofN_dec]) f28
  rw [Nat.zero_add, List.drop_zero] at g28
  obtain ⟨h, sh, ph, rh, mh⟩ := wH_run_cold g pg _ (lt_of_le_of_lt List.count_le_length (by omega)) (Fold.FoldOK U.y (unrankWots U.y rk)) g28 (by rw [rg _ (by decide), rf _ (by decide), e10])
  have rsh : RegsPreserved callerClob s h := fun r hr => by
    rw [rh.mono (c₂ := callerClob) (by decide) r hr, rg.mono (c₂ := callerClob) (by decide) r hr, rf.mono (c₂ := callerClob) (by decide) r hr,
      re.mono (c₂ := callerClob) (by decide) r hr, rd.mono (c₂ := callerClob) (by decide) r hr, rsc r hr]
  have mch : ∀ a, h.getMem a = c.getMem a := fun a => (mh a).trans ((mg a).trans ((mf a).trans (mce a)))
  have msh : MemEqOutside (offR F pt) s h := fun x hx => (mch x).trans (msc x hx)
  have S := ((((((sa.trans sb).trans sc).trans sd).trans se).trans sf).trans sg).trans sh
  have hsk : ((unrankWots U.y rk).count W < 3 ∧ Fold.FoldOK U.y (unrankWots U.y rk)) ↔ skipOK U.y (unrankWots U.y rk) = true := by rw [skip_eq hW, decide_eq_true_eq]
  simp only [hsk] at ph
  by_cases ok : skipOK U.y (unrankWots U.y rk) = true
  · rw [if_pos ok] at ph
    exact ⟨h, _, _, by omega, by omega, S, rsh, msh, by rw [if_pos ok]; exact ⟨ph, fun i hi => (mch _).trans (dc i hi), fun y y1 y2 => by
      rw [mch, keep y (by omega) (by omega) (by omega), ma, if_neg (ofN_ne (by omega) (by omega) (by omega))]⟩⟩
  rw [if_neg ok] at ph
  simp only [if_neg ok]
  have k1 : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → n ≠ F + 136 → h.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n a1 a2 a3 a4 => by
    rw [mch, keep n a1 a2 a3, ma, if_neg (ofN_ne a1 (by omega) a4)]
  obtain ⟨i, si, pi, i5, ri, mi⟩ := wI_run_cold h ph j (by omega) ((rsh _ (by decide)).trans h27) ((k1 _ (by omega) (by omega) (by omega) (by omega)).trans h120)
  have rsi : RegsPreserved callerClob s i := fun r hr => (ri.mono (c₂ := callerClob) (by decide) r hr).trans (rsh r hr)
  by_cases j0 : j = 0
  · rw [if_pos j0] at pi
    exact ⟨i, _, _, by omega, by omega, S.trans si, rsi, fun x hx => (mi x).trans (msh x hx), by rw [if_pos j0]; exact pi⟩
  rw [if_neg j0] at pi
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, sl, pl, rl, ml⟩ := wJ_run_cold i pi j' ((rsi _ (by decide)).trans h27) i5
  have rsl : RegsPreserved callerClob s l := fun r hr => (rl.mono (c₂ := callerClob) (by decide) r hr).trans (rsi r hr)
  have msl : MemEqOutside (offR F pt) s l := fun x hx => by
    rw [ml, if_neg, mi, msh x hx]
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  obtain ⟨n, sn, pn, n1, rn, mn⟩ := wK_run_cold l pl F ((rsl _ (by decide)).trans h2) h8 hF (by omega)
  have n1' : n.getReg .x1 = s.getReg .x1 := by
    rw [n1, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, mch, keep _ (by omega) (by omega) (by omega), ma, if_pos rfl]
  have rsn : RegsPreserved callerClob s n := fun r hr => (rn.mono (c₂ := callerClob) (by decide) r hr).trans (rsl r hr)
  have msn : MemEqOutside (offR F pt) s n := fun x hx => (mn x).trans (msl x hx)
  exact ⟨n, _, _, by omega, by omega, (((S.trans si).trans sl).trans sn), rsn, msn, by
    rw [if_neg j0]
    exact ⟨pn, n1', by rw [ub, mn, ml, if_pos rfl, Nat.add_sub_cancel],
      by rw [ub, mn, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, k1 _ (by omega) (by omega) (by omega) (by omega)]; exact h136⟩⟩

/-- `u_word` on `emuSignImage` via `NAT_PC_vm_cb_word`, continuing in cold VM through `u_hit` or `u_const`. -/
theorem word_run (s : MachineState) (hpc : s.pc = NAT_PC_vm_cb_word)
    (U : Up) (H F tb EB y x pt rk j : Nat) (w144 : Word) (hU : UpOK U) (fx : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : 0xfe0000 + 48 ≤ F) (hF2 : F + 144 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y))
    (hc : HitCtx H F tb EB y x pt w144 s) :
    ∃ t k c, k ≤ 369900 ∧ c ≤ 369900 ∧ Steps emuSignImage s k c t ∧
      if skipOK U.y (unrankWots U.y rk) = true then
        RegsPreserved (if w144 = 0#64 then hitClob1 else hitClob2) s t ∧ MemEqOutside (hitMem H F pt) s t ∧
        t.pc = (if w144 = 0#64 then ad NAT_PC_ms_search 69 else ad NAT_PC_ms_search 82) ∧
        t.getMem (BitVec.ofNat 64 (H + 88)) = BitVec.ofNat 64 (hitPair pt x y).1 ∧
        t.getMem (BitVec.ofNat 64 (H + 120)) = BitVec.ofNat 64 (hitPair pt x y).2 ∧
        ub t 144 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧
        t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
        t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧
        (w144 = 3#64 → t.getReg .x18 = ub s 176 ∧ t.getReg .x22 = BitVec.ofNat 64 0x110000) ∧
        WDigs t (unrankWots U.y rk) (htL U.y) ∧
        ∀ z, UB ≤ z → z < UB + 64 → t.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z)
      else if j = 0 then
        RegsPreserved uFailClob s t ∧ MemEqOutside (offR F pt) s t ∧ t.pc = ufP
      else
        RegsPreserved callerClob s t ∧ MemEqOutside (offR F pt) s t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ ub t 120 = BitVec.ofNat 64 (j - 1) := by
  have hB : UB = 0x4900 := rfl
  have hH := hc.hH; have ht := hc.ht
  set g0 := cbGuestInit s
  have hfx0 : UFix U g0 := ⟨fx.hd, fx.tree, fx.z6, fx.z7, fx.cr, fx.m, fx.mt, fx.dp, fx.uops, fx.cb0⟩
  have hg0pc : g0.pc = uwP 0 := by show SG_PC_u_word = uwP 0; decide
  obtain ⟨g1, kg, cg, hkg, _, hcs, hrg, hmg, Hcold⟩ :=
    word_run_cold g0 hg0pc U F pt rk j hU hfx0 hp
      ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h2) h8 hF hF2
      ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h27) hrk
      ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h28)
      ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h29)
      h136 h120 hj
  have hsafe_lt : ∀ n < 0x10000, SafeWord (BitVec.ofNat 64 n) := fun n hn =>
    Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)
  have hsafe_lo : ∀ n < 0x110000, SafeWord (BitVec.ofNat 64 n) := fun n hn =>
    Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)
  by_cases ok : skipOK U.y (unrankWots U.y rk) = true
  · rw [if_pos ok] at Hcold
    obtain ⟨g1_pc, g1_wd, g1_ub⟩ := Hcold
    have kg1 : ∀ z, z < 2 ^ 64 → (z = UB + 128 ∨ z = UB + 136 ∨ z = UB + 144 ∨ z = UB + 176 ∨ z = F + 104 ∨ z = tb + 8 ∨ z = tb + 16) →
        g1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz hdisj => by
      exact hmg _ (by
        simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        rw [bv_ofNat_toNat_of_lt hz]; rcases hp with rfl | rfl <;> omega)
    have hcg1 : HitCtx H F tb EB y x pt w144 g1 := {
      hw144 := (kg1 (UB + 144) (by omega) (by omega)).trans hc.hw144
      w144_ok := hc.w144_ok
      h19 := (hrg .x19 (by decide)).trans ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans hc.h19)
      hH := hc.hH
      ht := hc.ht
      hF104 := (kg1 (F + 104) (by omega) (by omega)).trans hc.hF104
      h25 := by rw [hrg .x25 (by decide), cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)]; exact hc.h25
      hy := hc.hy
      hx := (kg1 (UB + 128) (by omega) (by omega)).trans hc.hx
      h21 := (hrg .x21 (by decide)).trans ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans hc.h21) }
    obtain ⟨g2, kh, ch, hkh, _, hcs2, g2_pc, g2_9, g2_21, g2_23, g2_p2, g2_reg, g2_mem⟩ :=
      hit_run_cold g1 g1_pc H F tb EB y x pt w144 hp
        ((kg1 (UB + 136) (by omega) (by omega)).trans h136)
        ((hrg .x27 (by decide)).trans ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h27))
        ((hrg .x2 (by decide)).trans ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h2)) h8 hF hcg1
    have g2_mem_out : MemEqOutside (hitMem H F pt) s g2 := fun a ha => by
      simp only [hitMem, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [g2_mem a, if_neg, if_neg, if_neg]
      · exact hmg a ha.2.2.2
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have g2_wd : WDigs g2 (unrankWots U.y rk) (htL U.y) := fun i hi => by
      have hL := (numU hU.y.2).2.1
      rw [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
      rw [g2_mem, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)),
        if_neg (ofN_ne (by omega) (by omega) (by omega))]
      simpa only [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm] using g1_wd i hi
    have g2_ub : ∀ z, UB ≤ z → z < UB + 64 → g2.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z z1 z2 => by
      rw [g2_mem, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)),
        if_neg (ofN_ne (by omega) (by omega) (by omega))]
      exact g1_ub z z1 z2
    rcases hc.w144_ok with rfl | rfl
    · rw [if_pos rfl] at g2_pc g2_reg
      obtain ⟨h4, k4, c4, hk4, hc4, st4, h4_pc, h4_gregs, h4_hregs, h4_safe, h4_unsafe⟩ :=
        cb_hit69_exit_bridge hpc fx.uops fx.cb0 (hcs.trans hcs2) g2_pc
      refine ⟨h4, k4, c4, by omega, by omega, st4, ?_⟩
      rw [if_pos ok, if_pos rfl, if_pos rfl]
      refine ⟨fun r hr => ?_, fun a ha => ?_, h4_pc.trans (by decide), ?_, ?_, ?_,
        (h4_gregs .x9 (by decide)).trans g2_9,
        (h4_gregs .x21 (by decide)).trans (g2_21.trans (kg1 (tb + 8) (by omega) (by omega))),
        (h4_gregs .x23 (by decide)).trans (g2_23.trans (kg1 (tb + 16) (by omega) (by omega))),
        fun h => absurd h (by decide), fun i hi => ?_, fun z z1 z2 => ?_⟩
      · cases r <;> first
          | (simp [hitClob1, offClob] at hr; done)
          | rfl
          | exact (h4_gregs _ (by decide)).trans ((g2_reg _ (by decide)).trans ((hrg _ (by decide)).trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide))))
          | exact h4_hregs _ (by decide)
      · by_cases hsf : SafeWord a
        · exact (h4_safe a hsf).trans (g2_mem_out a ha)
        · have hout : a.toNat < 0xfd8208 ∨ 0xfd8320 ≤ a.toNat := by
            simp only [hitMem, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; omega
          exact h4_unsafe a hsf hout
      · rw [h4_safe _ (hsafe_lo _ (by omega)), g2_mem, if_neg (ofN_ne (by omega) (by omega) (by omega)),
          if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [h4_safe _ (hsafe_lo _ (by omega)), g2_mem, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [ub, h4_safe _ (hsafe_lt _ (by omega)), g2_mem, if_pos rfl]
      · have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) := by
          rw [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
          have := (numU hU.y.2).2.1; exact hsafe_lt _ (by omega)
        exact (h4_safe _ hsf).trans (g2_wd i hi)
      · exact (h4_safe _ (hsafe_lt z (by omega))).trans (g2_ub z z1 z2)
    · rw [if_neg (by decide)] at g2_pc g2_reg
      obtain ⟨h4, k4, c4, hk4, hc4, st4, h4_pc, h4_gregs, h4_hregs, h4_safe, h4_unsafe⟩ :=
        cb_hit82_exit_bridge hpc fx.uops fx.cb0 (hcs.trans hcs2) g2_pc
      obtain ⟨g2_18, g2_22⟩ := g2_p2 rfl
      refine ⟨h4, k4, c4, by omega, by omega, st4, ?_⟩
      rw [if_pos ok, if_neg (by decide), if_neg (by decide)]
      refine ⟨fun r hr => ?_, fun a ha => ?_, h4_pc.trans (by decide), ?_, ?_, ?_,
        (h4_gregs .x9 (by decide)).trans g2_9,
        (h4_gregs .x21 (by decide)).trans (g2_21.trans (kg1 (tb + 8) (by omega) (by omega))),
        (h4_gregs .x23 (by decide)).trans (g2_23.trans (kg1 (tb + 16) (by omega) (by omega))),
        fun _ => ⟨(h4_gregs .x18 (by decide)).trans (g2_18.trans (kg1 (UB + 176) (by omega) (by omega))),
          (h4_gregs .x22 (by decide)).trans g2_22⟩, fun i hi => ?_, fun z z1 z2 => ?_⟩
      · cases r <;> first
          | (simp [hitClob2, offClob] at hr; done)
          | rfl
          | exact (h4_gregs _ (by decide)).trans ((g2_reg _ (by decide)).trans ((hrg _ (by decide)).trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide))))
          | exact h4_hregs _ (by decide)
      · by_cases hsf : SafeWord a
        · exact (h4_safe a hsf).trans (g2_mem_out a ha)
        · have hout : a.toNat < 0xfd8208 ∨ 0xfd8320 ≤ a.toNat := by
            simp only [hitMem, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; omega
          exact h4_unsafe a hsf hout
      · rw [h4_safe _ (hsafe_lo _ (by omega)), g2_mem, if_neg (ofN_ne (by omega) (by omega) (by omega)),
          if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [h4_safe _ (hsafe_lo _ (by omega)), g2_mem, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [ub, h4_safe _ (hsafe_lt _ (by omega)), g2_mem, if_pos rfl]
      · have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) := by
          rw [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
          have := (numU hU.y.2).2.1; exact hsafe_lt _ (by omega)
        exact (h4_safe _ hsf).trans (g2_wd i hi)
      · exact (h4_safe _ (hsafe_lt z (by omega))).trans (g2_ub z z1 z2)
  · rw [if_neg ok] at Hcold
    by_cases j0 : j = 0
    · rw [if_pos j0] at Hcold
      obtain ⟨h3, k3, c3, hk3, hc3, st3, h3_pc, h3_gregs, h3_safe, h3_unsafe⟩ :=
        cb_ufp_exit_bridge hpc fx.uops fx.cb0 hcs (Hcold.trans (by decide))
      refine ⟨h3, k3, c3, by omega, by omega, st3, ?_⟩
      rw [if_neg ok, if_pos j0]
      refine ⟨fun r hr => ?_, fun a ha => ?_, h3_pc⟩
      · cases r <;> first
          | (simp [uFailClob] at hr; done)
          | rfl
          | exact (h3_gregs _ (by decide)).trans ((hrg _ (by decide)).trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)))
      · by_cases hsf : SafeWord a
        · exact (h3_safe a hsf).trans (hmg a ha)
        · have hout : a.toNat < 0xfd8208 ∨ 0xfd8320 ≤ a.toNat := by
            simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; omega
          exact h3_unsafe a hsf hout
    · rw [if_neg j0] at Hcold
      obtain ⟨g1_pc, g1_x1, g1_120, g1_136⟩ := Hcold
      obtain ⟨g2, hcs2, g2_pc, g2_oc, g2_reg, g2_mem⟩ :=
        const_run_cold g1 g1_pc U pt hU (by omega)
          ((hrg .x27 (by decide)).trans ((cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)).trans h27))
          (hfx0.frame hU hp hF hF2 hmg) g1_136
      obtain ⟨h4, k4, c4, hk4, hc4, st4, h4_pc, h4_x5, h4_gregs, h4_hregs, h4_safe, h4_unsafe⟩ :=
        cb_const_exit_bridge (Or.inl ⟨hpc, rfl⟩) fx.uops fx.cb0 (hcs.trans hcs2) g2_pc
      have h4_pc' : h4.pc = s.getReg .x1 &&& ~~~1#64 :=
        h4_pc.trans (congrArg (· &&& ~~~1#64) ((g2_reg .x1 (by decide)).trans (g1_x1.trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)))))
      have h4_oc : OC U pt h4 :=
        ⟨h4_x5,
         (h4_gregs .x10 (by decide)).trans g2_oc.a0,
         (h4_gregs .x11 (by decide)).trans g2_oc.a1,
         (h4_gregs .x12 (by decide)).trans g2_oc.a2,
         (h4_gregs .x13 (by decide)).trans g2_oc.a3,
         (h4_gregs .x14 (by decide)).trans g2_oc.a4,
         (h4_gregs .x15 (by decide)).trans g2_oc.a5,
         (h4_gregs .x16 (by decide)).trans g2_oc.a6,
         (h4_gregs .x17 (by decide)).trans g2_oc.a7,
         (h4_gregs .x9 (by decide)).trans g2_oc.s1,
         (h4_gregs .x23 (by decide)).trans g2_oc.s7,
         (h4_hregs .x27 (by decide)).trans h27⟩
      have h4_pres : RegsPreserved callerClob s h4 := fun r hr => by
        cases r <;> first
          | (simp [callerClob] at hr; done)
          | rfl
          | exact ((h4_gregs .x9 (by decide)).trans g2_oc.s1).trans h9.symm
          | exact ((h4_gregs .x23 (by decide)).trans g2_oc.s7).trans h23.symm
          | exact h4_hregs _ (by decide)
          | exact (h4_gregs _ (by decide)).trans ((g2_reg _ (by decide)).trans ((hrg _ (by decide)).trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide))))
      have h4_mem : MemEqOutside (offR F pt) s h4 := fun a ha => by
        by_cases hsf : SafeWord a
        · exact (h4_safe a hsf).trans ((g2_mem a).trans (hmg a ha))
        · have hout : a.toNat < 0xfd8208 ∨ 0xfd8320 ≤ a.toNat := by
            simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; omega
          exact h4_unsafe a hsf hout
      refine ⟨h4, k4, c4, by omega, by omega, st4, ?_⟩
      rw [if_neg ok, if_neg j0]
      exact ⟨h4_pres, h4_mem, h4_pc', h4_oc,
        (h4_safe _ (hsafe_lt _ (by omega))).trans ((g2_mem _).trans g1_120)⟩

/-! ### All together -/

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

/-- The message block after the partner's value is written. -/
theorem msg_input (u : MachineState) (U : Up) (pt : Nat) (v w : Node) (hU : UpOK U) (fx : UFix U u) (hp : pt = UB + 16 ∨ pt = UB + 32)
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

/-- **One offer** in the hybrid VM sign program (`emuSignImage`). -/
theorem oneSpec_SG : OneSpec emuSignImage NAT_PC_u_offer NAT_PC_ms_search ufP := by
  intro s U H F tb EB y x pt e n j w144 v w hpc hU fx oc hp h136 h2 h8 hF hF2 h1 he_eq h21 he8 he1 he2 hw hv h26 hn h120 hj hhc
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hc1 : cW1 = 370000 := rfl
  have hlast : MS_TAB_END ≤ 2 ^ 24 := by decide
  obtain ⟨-, -, -, -, hT0, hT, hlim, hN, -⟩ := numU hy.2
  obtain ⟨u, su, pu, u26, ru, mu⟩ := oA_run s (hpc.trans (by decide)) pt e oc.a6 h21 (by omega) (by omega)
  have mu' : MemEqOutside (offR F pt) s u := fun z hz => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz
    rw [mu, if_neg, if_neg] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
  have ku : ∀ z, z < 2 ^ 64 → z ≠ pt → z ≠ pt + 8 → u.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z h0 h1' h2' => by
    rw [mu, if_neg (ofN_ne h0 (by omega) h2'), if_neg (ofN_ne h0 (by omega) h1')]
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
  have hf : fetch emuSignImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_NAT_u_offer 5 0x00000073#32 rfl u pu, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 u10 u11 u12 le_rfl (by decide) (by decide) (by decide) (by decide)
  refine Amt.hashS su hf ((ru .x5 (by decide)).trans oc.t0) hva hq hbl fun a => ?_
  have hwo := writeHash_getMem_words u a
  rw [u12] at hwo
  have mz : ∀ z, z < 2 ^ 64 → (z < UB + 64 ∨ UB + 96 ≤ z) → (writeHash u a).getMem (BitVec.ofNat 64 z) = u.getMem (BitVec.ofNat 64 z) := fun z h0 h1' => by
    apply writeHash_getMem_ne <;> rw [u12] <;> (try rw [← BitVec.ofNat_add]) <;> exact ofN_ne h0 (by omega) (by omega)
  have mz' : MemEqOutside (offR F pt) u (writeHash u a) := fun z hz => by
    have := mz z.toNat z.isLt (by simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have pz : (writeHash u a).pc = uoP 6 := by rw [writeHash_pc, pu]; decide
  have rz := writeHash_getReg u a
  generalize writeHash u a = z at *
  have rsz : RegsPreserved [.x26, .x28, .x29] s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨d, kd, cd, hkd, hcd, sd, pd, hQ, d30, d28, d29, rd, md⟩ := div_run z pz U.y (UB + 64) _ _ _ ((rz _).trans u12) (by omega) hwo.1 hwo.2.1 hwo.2.2.1
    ((rsz _ (by decide)).trans oc.a3) ((rsz _ (by decide)).trans oc.a4) ((rsz _ (by decide)).trans oc.a5)
  rw [← xWords] at hQ d30 d28 d29
  have rsd : RegsPreserved [.x6, .x7, .x26, .x28, .x29, .x30, .x31] s d := fun r hr => by
    rw [rd.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr, rsz.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr]
  obtain ⟨t, kt, ct, hkt, hct, st, pt', rt, mt⟩ := test_run d pd _ _ _ _ hQ hlim ⟨hT0, hT⟩ hU.cr d30 ((rsd _ (by decide)).trans oc.s1) ((rsd _ (by decide)).trans oc.s7) ((rsd _ (by decide)).trans oc.a7)
  have rst : RegsPreserved [.x6, .x7, .x26, .x28, .x29, .x30, .x31] s t := fun r hr => (rt.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr).trans (rsd r hr)
  have mst : MemEqOutside (offR F pt) s t := fun w' hw' => by rw [mt, md, mz' w' hw', mu' w' hw']
  have t26 : t.getReg .x26 = BitVec.ofNat 64 n := by rw [rt _ (by decide), rd _ (by decide), rz, u26, h26, ofN_dec]
  have kt' : ∀ z', z' < 2 ^ 64 → (z' < UB ∨ UB + 96 ≤ z') → t.getMem (BitVec.ofNat 64 z') = s.getMem (BitVec.ofNat 64 z') := fun z' h0 h1' => by
    rw [mt, md, mz z' h0 (by omega), ku z' h0 (by omega) (by omega)]
  have t120 := (kt' (UB + 120) (by omega) (by omega)).trans h120
  have S := sd.trans st
  rw [decodeU]
  by_cases hit : hWotsX a / N_HTX U.y < K_HIT_144 * htCarryT U.y ∧ hWotsX a / N_HTX U.y % htCarryT U.y = U.cr
  · rw [if_pos hit] at pt'
    have hhct : HitCtx H F tb EB y x pt w144 t := {
      hw144 := (kt' (UB + 144) (by omega) (by omega)).trans hhc.hw144
      w144_ok := hhc.w144_ok
      h19 := (rst .x19 (by decide)).trans hhc.h19
      hH := hhc.hH
      ht := hhc.ht
      hF104 := (kt' (F + 104) (by omega) (by omega)).trans hhc.hF104
      h25 := by rw [rst .x25 (by decide)]; exact hhc.h25
      hy := hhc.hy
      hx := (kt' (UB + 128) (by omega) (by omega)).trans hhc.hx
      h21 := (rst .x21 (by decide)).trans hhc.h21 }
    obtain ⟨x', kx, cx, hkx, hcx, sx, Hx⟩ := word_run t pt' U H F tb EB y x pt (hWotsX a % N_HTX U.y) j w144 hU (fx.frame hU hp hF hF2 mst) hp
      ((rst _ (by decide)).trans h2) h8 hF hF2
      ((rst _ (by decide)).trans oc.s11) (Nat.mod_lt _ hN) (by rw [rt _ (by decide), d28]; apply BitVec.eq_of_toNat_eq; simp) (by rw [rt _ (by decide), d29])
      ((kt' (UB + 136) (by omega) (by omega)).trans h136) t120 hj ((rst _ (by decide)).trans oc.s1) ((rst _ (by decide)).trans oc.s7) hhct
    refine ⟨x', _, _, 48 + cW1, S.trans sx, by omega, by omega, le_rfl, rfl, ?_⟩
    simp only [if_pos hit]
    by_cases ok : skipOK U.y (unrankWots U.y (hWotsX a % N_HTX U.y)) = true
    · rw [if_pos ok] at Hx ⊢
      obtain ⟨rx, mx, hpcx, hH88, hH120, h144x, h9x, h21x, h23x, hp2x, hwdx, hubx⟩ := Hx
      have hH := hhc.hH; have ht := hhc.ht
      have mst_hit : MemEqOutside (hitMem H F pt) s t := fun z' hz' => mst z' (by
        simp only [hitMem, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz'; exact hz'.2.2.2)
      have kx' : ∀ z', pt ≤ z' → z' < pt + 16 → x'.getMem (BitVec.ofNat 64 z') = u.getMem (BitVec.ofNat 64 z') := fun z' z1 z2 => by
        rw [hubx z' (by omega) (by omega), mt, md, mz z' (by omega) (by omega)]
      refine ⟨fun r hr => ?_, fun z' hz' => (mx z' hz').trans (mst_hit z' hz'), hpcx, hH88, hH120, h144x, h9x,
        h21x.trans (kt' (tb + 8) (by omega) (by omega)), h23x.trans (kt' (tb + 16) (by omega) (by omega)),
        fun h3 => let ⟨h18, h22⟩ := hp2x h3; ⟨h18.trans (kt' (UB + 176) (by omega) (by omega)), h22⟩,
        hwdx, (kx' _ (by omega) (by omega)).trans wu.1, (kx' _ (by omega) (by omega)).trans wu.2.1, wu.2.2⟩
      by_cases hw0 : w144 = 0#64
      · rw [if_pos hw0] at rx hr
        exact (rx r hr).trans (rst.mono (c₂ := hitClob1) (by decide) r hr)
      · rw [if_neg hw0] at rx hr
        exact (rx r hr).trans (rst.mono (c₂ := hitClob2) (by decide) r hr)
    · rw [if_neg ok] at Hx ⊢
      by_cases j0 : j = 0
      · rw [if_pos j0] at Hx ⊢
        obtain ⟨rx, mx, hpcx⟩ := Hx
        exact ⟨fun r hr => (rx r hr).trans (rst.mono (c₂ := uFailClob) (by decide) r hr), fun z' hz' => (mx z' hz').trans (mst z' hz'), hpcx⟩
      · rw [if_neg j0] at Hx ⊢
        obtain ⟨rx, mx, hpcx, hocx, h120x⟩ := Hx
        exact ⟨fun r hr => (rx.mono (c₂ := offClob) (by decide) r hr).trans (rst.mono (c₂ := offClob) (by decide) r hr),
          fun z' hz' => (mx z' hz').trans (mst z' hz'), by rw [hpcx, rst _ (by decide), h1], hocx,
          (rx _ (by decide)).trans t26, h120x⟩
  · rw [if_neg hit] at pt'
    have sr := Steps.of_ret codeAt_NAT_u_offer 33 rfl t pt'
    have ro : ∀ r, r ∉ [Reg.x6, .x7, .x26, .x28, .x29, .x30, .x31] → (t.setPC (t.getReg .x1 &&& ~~~1#64)).getReg r = s.getReg r := fun r hr => by rw [MachineState.getReg_setPC, rst r hr]
    refine ⟨_, _, _, 48, S.trans sr, by omega, by omega, by omega, rfl, ?_⟩
    simp only [if_neg hit]
    refine ⟨le_rfl, fun r hr => by rw [MachineState.getReg_setPC]; exact rst.mono (c₂ := offClob) (by decide) r hr,
      fun z' hz' => by rw [MachineState.getMem_setPC]; exact mst z' hz',
      ?_, ?_, by rw [MachineState.getReg_setPC, t26], by unfold ub; rw [MachineState.getMem_setPC]; exact t120⟩
    · change t.getReg .x1 &&& ~~~1#64 = _; rw [rst _ (by decide), h1]
    · exact ⟨(ro _ (by decide)).trans oc.t0, (ro _ (by decide)).trans oc.a0, (ro _ (by decide)).trans oc.a1, (ro _ (by decide)).trans oc.a2, (ro _ (by decide)).trans oc.a3,
        (ro _ (by decide)).trans oc.a4, (ro _ (by decide)).trans oc.a5, (ro _ (by decide)).trans oc.a6, (ro _ (by decide)).trans oc.a7, (ro _ (by decide)).trans oc.s1,
        (ro _ (by decide)).trans oc.s7, (ro _ (by decide)).trans oc.s11⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
