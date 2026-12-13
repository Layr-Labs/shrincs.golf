import ShrincsGolfCandidate.Match.Machine.UOffer
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.WotsDp

/-! # 2,762: one offer (`u_offer`, `u_word`, `u_const`) is proved: `oneSpec_SG` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000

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

open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Scheme

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev uoP (i : Nat) : Word := NAT_PC_u_offer + BitVec.ofNat 64 (4 * i)
abbrev uoC (i n : Nat) : List (BitVec 32) := (CODE_u_offer.drop i).take n
abbrev uwP (i : Nat) : Word := SG_PC_u_word + BitVec.ofNat 64 (4 * i)
abbrev uwC (i n : Nat) : List (BitVec 32) := (CODE_u_word.drop i).take n
/-- `u_fail` on `emuSignImage`. -/
abbrev ufP : Word := NAT_PC_u_stop + BitVec.ofNat 64 (4 * 7)
/-- `u_fail` on `signImage` (cold sentinel -> `NAT_PC_cb_to_ufp` -> `ufP`). -/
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
shrincs_block kA := symRun {} (CODE_u_const.take 12) NAT_PC_rep_nodem 60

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

private theorem av2 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 2 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem safeAv {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) (hs : n < VM_LO ∨ VM_HI ≤ n) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold MEMORY_BYTES; omega) hs

private theorem hu0_shl17 (w : Word) : (UnOp.ld .hu 0).eval w <<< ((17#64 : Word).toNat % 64) = (w <<< 48) >>> 31 := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [show (17#64 : Word).toNat % 64 = 17 from rfl, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := w.isLt; omega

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

/-- Minimal isolated image containing only `CODE_divmod_128_64` at `SG_PC_divmod_128_64` (`idx = 1343`). -/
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
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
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

/-- Cold `divmod_128_64` on `signImage` (`ColdSteps`, zero edits to `Hash.lean`!). -/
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
    S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_dmColdImg s hpc lo hi d hd0 hd63 ha0 ha1 ha2
  exact ⟨t, k, cyc, hk, hc, steps_dmCold_to_cold st, rest⟩

/-! ### Cold `fold_ok` on `signImage` (`SG_PC_fold_ok`, 27 words) -/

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
      if 8 + d = 24 || 8 + d = 26 then true
      else match CODE_fold_ok[8 + d]? with
      | some w => match decodeInstruction w with | some i => foldTailInstrOK (8 + d) i | none => false
      | none => false) = true := by decide

private theorem fold_tail_step_in_range (s m : MachineState) (j : Nat) (hj1 : 8 ≤ j) (hj2 : j < 27) (hjr1 : j ≠ 24) (hjr2 : j ≠ 26)
    (hpc : s.pc = foP j) (i : Instruction) (hok : foldTailInstrOK j i = true)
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
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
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
          rcases hjret with h24 | h26
          · rw [h24, show CODE_fold_ok[24]? = some 0x00008067#32 from rfl] at hcw; exact (Option.some.inj hcw).symm
          · rw [h26, show CODE_fold_ok[26]? = some 0x00008067#32 from rfl] at hcw; exact (Option.some.inj hcw).symm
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
              rw [List.getElem?_append_left (by simp [hlt2]), List.getElem?_replicate, if_pos hlt2]
            rw [h0] at hf2; simp [show decodeInstruction 0#32 = none from by decide] at hf2
          · have hnone : foldColdImg.code[idx2]? = none := by
              rw [List.getElem?_eq_none_iff]; simp only [foldColdImg, List.length_append, List.length_replicate]
              have : CODE_fold_ok.length = 27 := rfl; omega
            rw [hnone] at hf2; cases hf2
      · have hjr1 : j ≠ 24 := fun h => hjret (Or.inl h)
        have hjr2 : j ≠ 26 := fun h => hjret (Or.inr h)
        have hti : foldTailInstrOK j i = true := by
          have h1 := List.all_eq_true.mp fold_tail_instrs_ok (j - 8) (List.mem_range.mpr (by omega))
          rw [show 8 + (j - 8) = j by omega] at h1
          have hif : (decide (j = 24) || decide (j = 26)) = false := by simp [hjr1, hjr2]
          simp only [hif, Bool.false_eq_true, ↓reduceIte, hcw, hdec] at h1; exact h1
        obtain ⟨hmpc, hmx1⟩ := fold_tail_step_in_range s m j hj.1 (by omega) hjr1 hjr2 hpc_eq i hti hs
        exact PSteps.step hfs hs (isNoMem_safe hnm) (hpc_eq ▸ hok.2) (ih hmpc (by rw [hmx1]; exact hret_out))

/-- Cold `fold_ok` on `signImage` (`ColdSteps`, reusing `foldOk_of`!). -/
theorem foldOk_cold (s : MachineState) (l : Nat) (ds : List Nat)
    (hpc : s.pc = SG_PC_fold_ok) (hl : l < 4)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (htL l))
    (hw : WDigs s ds (htL l)) (hds : ∀ i < htL l, ds.getD i 0 < htW l)
    (hret_out : (s.getReg .x1 &&& ~~~1#64).toNat < SG_PC_fold_ok.toNat ∨ SG_PC_fold_ok.toNat + 108 ≤ (s.getReg .x1 &&& ~~~1#64).toNat) :
    ∃ t k, k ≤ 37 ∧ ColdSteps s k k t ∧
      t.getReg .x10 = (if Fold.FoldOK l ds then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hds64 : ∀ i < htL l, ds.getD i 0 < 2 ^ 64 := fun i hi => by
    have h1 := hds i hi; have h2 : htW l < 2 ^ 64 := by interval_cases l <;> decide
    omega
  obtain ⟨t, k, hk, st_all, h10', htpc, hreg, hmem⟩ :=
    foldOk_of codeAt_foldColdImg s l ds hpc hl h10 hw hds64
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
          rw [List.getElem?_append_left (by simp [hlt2]), List.getElem?_replicate, if_pos hlt2]
        rw [h0] at hf'; simp [show decodeInstruction 0#32 = none from by decide] at hf'
      · have hnone : foldColdImg.code[idx2]? = none := by
          rw [List.getElem?_eq_none_iff]; simp only [foldColdImg, List.length_append, List.length_replicate]
          have : CODE_fold_ok.length = 27 := rfl; omega
        rw [hnone] at hf'; cases hf'
  obtain ⟨st_tail_fi, _⟩ := steps_drop_prefix st_hd_fi st_all hk8
  have st_tail_cold := steps_foldTail_to_cold st_tail_fi (by rw [hu_pc]; unfold SG_PC_fold_ok; decide) (by rw [hu_x1]; exact hret_out)
  exact ⟨t, k, hk, (st_hd_cold.trans st_tail_cold).of_eq (by omega) (by omega), h10', htpc, hreg, hmem⟩


/-! ### Cold `unrank_half` and `unrank_wots` on `signImage` (53w + 15w, `k ≤ 9700`) -/

section WotsCold
open ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2769.Machine.WDp

private def cuhI : List (BitVec 32) := CODE_unrank_half.take 1
private def cuhA : List (BitVec 32) := (CODE_unrank_half.drop 1).take 2
private def cuhB : List (BitVec 32) := (CODE_unrank_half.drop 3).take 2
private def cuhC : List (BitVec 32) := (CODE_unrank_half.drop 5).take 3
private def cuhD : List (BitVec 32) := (CODE_unrank_half.drop 8).take 6
shrincs_block cuhIs := symRun {} cuhI 0x1000#64 30
shrincs_block cuhAs := symRun {} cuhA 0x1000#64 30
shrincs_block cuhBs := symRun {} cuhB 0x1000#64 30
shrincs_block cuhCs := symRun {} cuhC 0x1000#64 30
shrincs_block cuhDs := symRun {} cuhD 0x1000#64 30
private theorem cuhIi : allPcIndep cuhI = true := rfl
private theorem cuhAi : allPcIndep cuhA = true := rfl
private theorem cuhBi : allPcIndep cuhB = true := rfl
private theorem cuhCi : allPcIndep cuhC = true := rfl
private theorem cuhDi : allPcIndep cuhD = true := rfl

section
variable (s : MachineState)

theorem cuhI_run (hpc : s.pc = SG_PC_unrank_half) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) ∧ t.getReg .x7 = 8192#64 ∧
    RegsPreserved [.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhIs cuhIi (by have h := CodeAt.sub codeAt_SG_unrank_half 0 1 (by decide); rwa [show SG_PC_unrank_half + BitVec.ofNat 64 (4 * 0) = SG_PC_unrank_half from BitVec.add_zero SG_PC_unrank_half] at h) s hpc
    (by simp [Result.obligsSafe, cuhIs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_eq SG_PC_unrank_half _ _ rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem cuhA_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1)) : ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3) ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x7 ∧ t.getReg .x28 = s.getReg .x11 - s.getReg .x7 ∧
    RegsPreserved [.x11, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhAs cuhAi (CodeAt.sub codeAt_SG_unrank_half 1 2 (by decide)) s hpc (by simp [Result.obligsSafe, cuhAs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_half _ _ _ (by simp [cuhAs.res, E.eval]), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem cuhB_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3)) (hv : safeAccessValid (s.getReg .x11) 8 = true) : ∃ t, ColdSteps s 2 2 t ∧
    t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then SG_PC_unrank_half + BitVec.ofNat 64 (4 * 8) else SG_PC_unrank_half + BitVec.ofNat 64 (4 * 5)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhBs cuhBi (CodeAt.sub codeAt_SG_unrank_half 3 2 (by decide)) s hpc
    (by simpa [Result.obligsSafe, cuhBs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  exact br_pc (x := 4116#64) (y := 4104#64) rfl (by decide) (by decide)

theorem cuhC_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 5)) : ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhCs cuhCi (CodeAt.sub codeAt_SG_unrank_half 5 3 (by decide)) s hpc (by simp [Result.obligsSafe, cuhCs.res, Oblig.allSafe])
  refine ⟨_, h, bv_reloc_off SG_PC_unrank_half _ _ _ (by simp [cuhCs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem cuhD_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 8)) (hv : safeAccessValid (s.getReg .x13) 8 = true) : ∃ t, ColdSteps s 6 6 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) else SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14)) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    RegsPreserved [.x6, .x13, .x14] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then (s.getReg .x28 - s.getReg .x11) >>> 3 else s.getMem a := by
  have h := symRun_cold_reloc cuhDs cuhDi (CodeAt.sub codeAt_SG_unrank_half 8 6 (by decide)) s hpc
    (by simpa [Result.obligsSafe, cuhDs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 4068#64) (y := 4120#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, cuhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rfl
end

/-- The scan for one digit. -/
private theorem scan_run_c {tbl w V k sm : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (hsm : sm ≤ V)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, dc w k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - d)) →
    ∃ t, ColdSteps s (5 * ((find (dc w k sm) fuel d r).1 - d) + 2) (5 * ((find (dc w k sm) fuel d r).1 - d) + 2) t ∧
      t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 8) ∧ t.getReg .x10 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - (find (dc w k sm) fuel d r).1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr64, h10, h11 => by
    have hd := dc_le hr
    have he : 8 ≤ ent tbl k (sm - d) ∧ ent tbl k (sm - d) < 0x100000 ∧ ent tbl k (sm - d) % 8 = 0 := by unfold ent; omega
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := cuhB_run s hpc (by
      rw [h11]; exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)))
    have hmem : s.getMem (s.getReg .x11) = BitVec.ofNat 64 (dc w k sm d) := by
      rw [h11, dc, if_pos hd]; exact hdp k (by omega) (sm - d) (by omega)
    have hlt : dc w k sm d < 2 ^ 64 := by rw [dc, if_pos hd]; exact cnt_lt64 hw (by omega) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    simp only [decide_eq_true_eq] at p1
    rw [find]
    by_cases hlt' : r < dc w k sm d
    · rw [if_pos hlt'] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hlt'] at p1 ⊢
      have hr' := sum_shift hr hlt'
      have hd' := dc_le hr'
      obtain ⟨t2, s2, p2, v10, v11, r2, m2⟩ := cuhC_run t1 p1
      have hf := find_spec (dc w k sm) fuel (d + 1) _ hr'
      obtain ⟨t3, s3, p3, w10, w11, r3, m3⟩ := scan_run_c hw hk hsm hV ht8 htb fuel (d + 1) (r - dc w k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, hmem, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)]
            congr 1; unfold ent; omega)
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11, ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide))

def halfClob : List Reg := [.x5, .x6, .x10, .x11, .x13, .x14, .x28]

/-- The digit loop. -/
private theorem digits_run_c {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) →
    k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
    ∃ t, ColdSteps s (10 * (k + 1) + 5 * sm) (10 * (k + 1) + 5 * sm) t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w (k + 1) sm r).getD i 0) := by
  intro k
  -- one digit
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) →
      k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      let x := digFind w k sm w 0 r
      x.1 ≤ sm ∧ x.2 < cntW w k (sm - x.1) ∧ ∃ t, ColdSteps s (10 + 5 * x.1) (10 + 5 * x.1) t ∧
        t.pc = (if k = 0 then SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14) else SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14 x
    have hxe : x = find (dc w k sm) w 0 r := digFind_eq ..
    have hr' : r < ∑ j ∈ Finset.range w, dc w k sm (0 + j) := by simp only [Nat.zero_add]; exact hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1, s1, p1, a11, a28, r1, m1⟩ := cuhA_run s hpc
    have e1 : s.getReg .x11 - s.getReg .x7 = BitVec.ofNat 64 (ent tbl k sm) := by
      rw [h11, h7, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold ent; omega)
    rw [e1] at a11 a28
    obtain ⟨t2, s2, p2, b10, b11, r2, m2⟩ := scan_run_c hw hk hsm hV ht8 htb w 0 r t1 p1 (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr'
      (hr.trans (cnt_lt64 hw (by omega) _)) ((r1 _ (by decide)).trans h10) a11
    rw [← hxe] at s2 b10 b11
    obtain ⟨t3, s3, p3, c13, c14, r3, m3⟩ := cuhD_run t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact safeAv hp (by omega) (Or.inl (by unfold VM_LO; omega)))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    refine ⟨hx1, f3, t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, (r3 _ (by decide)).trans b10, (r3 _ (by decide)).trans b11,
      c13.trans (ofNat_add p 8), c14, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1]
      congr 1
      rw [r2 .x28 (by decide), a28, b11, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold ent; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold ent; omega
  induction k with
  | zero =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, -, -, c13, -, r1, m1⟩ := key 0 sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w 0 sm w 0 r = x at *
    have hsx : sm = x.1 := by
      simp only [cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, s1.of_eq (by omega) (by omega), p1, c13, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, unrankHalf, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, c10, c11, c13, c14, r1, m1⟩ := key (k + 1) sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w (k + 1) sm w 0 r = x at *
    obtain ⟨u, s2, p2, d13, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega)
      (fun i hi y hy => by
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7) c10 c11 c13 c14
    refine ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, d13.trans (by congr 1; omega), r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [unrankHalf, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl

/-- `unrank_half`: the digits of word number `r` among the `k`-digit words with sum `sm`. -/
theorem unrankHalf_cold {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = SG_PC_unrank_half)
    (hk : 0 < k) (hk' : k ≤ 11) (hsm : sm ≤ V) (hdp : DpInMem s tbl w V) (hr : r < cntW w k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k) :
    ∃ t, ColdSteps s (10 * k + 5 * sm + 2) (10 * k + 5 * sm + 2) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ RegsPreserved (.x7 :: halfClob) s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨t1, s1, p1, a7, r1, m1⟩ := cuhI_run s hpc
  obtain ⟨t2, s2, p2, b13, r2, m2, dg⟩ := digits_run_c hw hV ht8 htb htl k sm r p t1 p1 (by omega) hsm (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr hp hpe a7
    ((r1 _ (by decide)).trans h10) ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13) ((r1 _ (by decide)).trans h14)
  have hret_c : ColdPC (SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14)) := coldRangeBool_spec (pc := SG_PC_unrank_half) (n := CODE_unrank_half.length) (by decide) 14 (by decide)
  have s3 := PSteps.of_ret (P := ColdPC) codeAt_SG_unrank_half 14 rfl t2 p2 (by rw [p2]; exact hret_c)
  have hr := r1.trans r2 (c := .x7 :: halfClob) (by decide) (by decide)
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, MachineState.getReg_setPC.trans b13, fun r h => MachineState.getReg_setPC.trans (hr r h),
    fun a ha => (m2 a ha).trans (m1 a), dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [hr .x1 (by decide)]

private def cuwP : List (BitVec 32) := CODE_unrank_wots.take 6
private def cuwQ : List (BitVec 32) := (CODE_unrank_wots.drop 6).take 12
private def cuwA : List (BitVec 32) := (CODE_unrank_wots.drop 18).take 5
private def cuwB : List (BitVec 32) := (CODE_unrank_wots.drop 23).take 1
private def cuwC : List (BitVec 32) := (CODE_unrank_wots.drop 24).take 1
private def cuwD : List (BitVec 32) := (CODE_unrank_wots.drop 25).take 7
private def cuwF : List (BitVec 32) := (CODE_unrank_wots.drop 32).take 3
private def cuwG : List (BitVec 32) := (CODE_unrank_wots.drop 36).take 5
private def cuwH : List (BitVec 32) := (CODE_unrank_wots.drop 42).take 3
private def cuwR : List (BitVec 32) := (CODE_unrank_wots.drop 46).take 6
shrincs_block cuwPs := symRun {} cuwP 0x1000#64 30
shrincs_block cuwQs := symRun {} cuwQ 0x1000#64 30
shrincs_block cuwAs := symRun {} cuwA 0x1000#64 30
shrincs_block cuwBs := symRun {} cuwB 0x1000#64 30
shrincs_block cuwCs := symRun {} cuwC 0x1000#64 30
shrincs_block cuwDs := symRun {} cuwD 0x1000#64 30
shrincs_block cuwFs := symRun {} cuwF 0x1000#64 30
shrincs_block cuwGs := symRun {} cuwG 0x1000#64 30
shrincs_block cuwHs := symRun {} cuwH 0x1000#64 30
shrincs_block cuwRs := symRun {} cuwR 0x1000#64 30
private theorem cuwPi : allPcIndep cuwP = true := rfl
private theorem cuwQi : allPcIndep cuwQ = true := rfl
private theorem cuwAi : allPcIndep cuwA = true := rfl
private theorem cuwBi : allPcIndep cuwB = true := rfl
private theorem cuwCi : allPcIndep cuwC = true := rfl
private theorem cuwDi : allPcIndep cuwD = true := rfl
private theorem cuwFi : allPcIndep cuwF = true := rfl
private theorem cuwGi : allPcIndep cuwG = true := rfl
private theorem cuwHi : allPcIndep cuwH = true := rfl
private theorem cuwRi : allPcIndep cuwR = true := rfl

private theorem call_run_c {b : Word} {code : List (BitVec 32)} (hc : CodeAt signImage b code) (idx : Nat) {w : BitVec 32} {off : BitVec 21}
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * idx)) (hcold : ColdPC s.pc) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * idx) + signExtend21 off ∧ t.getReg .x1 = b + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := PSteps.of_jal (P := ColdPC) ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) hcold
  refine ⟨_, hs, by rw [← hpc]; rfl, ?_, fun r hr => jal_getReg_ne _ _ _ (fun h => hr (by simp [h])), jal_getMem _ _ _⟩
  rw [jal_getReg_x1, hpc, BitVec.add_assoc, Nat.mul_succ]
  exact congrArg (b + ·) (ofNat_add _ 4)

section
variable (s : MachineState)

theorem cuwP_run (hpc : s.pc = SG_PC_unrank_wots) (hsp : StackMS s 48) : ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ ColdSteps s 6 6 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 6) ∧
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
  have h := symRun_cold_reloc cuwPs cuwPi (by have h := CodeAt.sub codeAt_SG_unrank_wots 0 6 (by decide); rwa [show SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 0) = SG_PC_unrank_wots from BitVec.add_zero SG_PC_unrank_wots] at h) s hpc (by
    simp only [Result.obligsSafe, cuwPs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)))
  have hm : ∀ a, (cuwPs.res.st.toState s (cuwPs.res.pc.eval s + (SG_PC_unrank_wots - 0x1000#64))).getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, cuwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq SG_PC_unrank_wots _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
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

theorem cuwQ_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 6)) {l : Nat} (hl : l < 4) {m : Word} (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmlo : 0xfe0000 ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h10 : s.getReg .x10 = m) : ∃ t, ColdSteps s 12 12 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) ∧
    t.getReg .x8 = BitVec.ofNat 64 (ent (dpA l) 11 0) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (htRight l) ∧ RegsPreserved [.x5, .x6, .x8, .x9, .x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have g1 : s.getMem (m + 96#64) = BitVec.ofNat 64 (dpA l) := hm.get (i := 12) hl (by decide)
  have g2 : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l) := hm.get (i := 3) hl (by decide)
  have g3 : s.getMem (m + 40#64) = BitVec.ofNat 64 (htV l) := hm.get (i := 5) hl (by decide)
  have v : ∀ j, j % 8 = 0 → j < 128 → safeAccessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact safeAccessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega) (Or.inr (by rw [this]; unfold VM_HI; omega))
  have h := symRun_cold_reloc cuwQs cuwQi (CodeAt.sub codeAt_SG_unrank_wots 6 12 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cuwQs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10]
    exact ⟨v 40 (by decide) (by decide), v 24 (by decide) (by decide), v 96 (by decide) (by decide)⟩)
  refine ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwQs.res, E.eval]), ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, cuwQs.res, RegFile.get, E.eval, BinOp.eval, h10, g1, g2, g3] <;> clear h g1 g2 g3 hm <;>
    interval_cases l <;> decide

/-- One comparison of the word number `r` with the block size `x * y`. -/
private theorem cmp_run_c (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : safeAccessValid (s.getReg .x8) 8 = true) (v9 : safeAccessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ ColdSteps s k c t ∧ t.pc = (if r < x * y then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧ t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_cold_reloc cuwAs cuwAi (CodeAt.sub codeAt_SG_unrank_wots 18 5 (by decide)) s hpc
    (by simpa [Result.obligsSafe, cuwAs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))) = true then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4152#64) (y := 4116#64) rfl (by decide) (by decide)
  have g7 : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g28 : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x28 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) := rfl
  have g15 : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s _ := SymState.regsPreserved (st := cuwAs.res.st) rfl s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := cuwAs.res.st) rfl s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have hst : cuwAs.res.steps = 5 ∧ cuwAs.res.cycles = 11 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e28] at g28
  rw [h9] at g15
  rw [h8, h9, e28, h12, ofNat_ult (by omega) (by omega)] at p
  simp only [decide_eq_true_eq] at p
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, h, by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have h' := symRun_cold_reloc cuwBs cuwBi (CodeAt.sub codeAt_SG_unrank_wots 23 1 (by decide)) t p (by simp [Result.obligsSafe, cuwBs.res, Oblig.allSafe])
  have p' : (cuwBs.res.st.toState t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t _ := SymState.regsPreserved (st := cuwBs.res.st) rfl t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have mp' := SymState.memEq_of_nil (st := cuwBs.res.st) rfl t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hst : cuwBs.res.steps = 1 ∧ cuwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize cuwBs.res.st.toState t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_cold_reloc cuwCs cuwCi (CodeAt.sub codeAt_SG_unrank_wots 24 1 (by decide)) u p' (by simp [Result.obligsSafe, cuwCs.res, Oblig.allSafe])
    have p2 : (cuwCs.res.st.toState u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u _ := SymState.regsPreserved (st := cuwCs.res.st) rfl u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have mp2 := SymState.memEq_of_nil (st := cuwCs.res.st) rfl u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hst : cuwCs.res.steps = 1 ∧ cuwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize cuwCs.res.st.toState u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64)) = v at *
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

theorem cuwD_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P) (h28 : s.getReg .x28 = BitVec.ofNat 64 (P / 2 ^ 64)) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwDs cuwDi (CodeAt.sub codeAt_SG_unrank_wots 25 7 (by decide)) s hpc (by simp [Result.obligsSafe, cuwDs.res, Oblig.allSafe])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, cuwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, cuwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7, h12, h28]
    exact hs.2

theorem cuwF_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32)) : ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 35) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwFs cuwFi (CodeAt.sub codeAt_SG_unrank_wots 32 3 (by decide)) s hpc (by simp [Result.obligsSafe, cuwFs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem cuwG_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 36)) : ∃ t, ColdSteps s 5 5 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 41) ∧
    t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwGs cuwGi (CodeAt.sub codeAt_SG_unrank_wots 36 5 (by decide)) s hpc (by simp [Result.obligsSafe, cuwGs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem cuwH_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 42)) : ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 45) ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧ t.getReg .x14 = s.getReg .x18 ∧
    RegsPreserved [.x10, .x11, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwHs cuwHi (CodeAt.sub codeAt_SG_unrank_wots 42 3 (by decide)) s hpc (by simp [Result.obligsSafe, cuwHs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwHs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem cuwR_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 46)) {S : Nat} (hS : S % 8 = 0) (hSlo : 0xfe0000 ≤ S) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_cold_reloc cuwRs cuwRi (CodeAt.sub codeAt_SG_unrank_wots 46 6 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cuwRs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)), by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)), by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)),
      by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)), by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega))⟩)
  have hret_c : ColdPC (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 52)) := coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 52 (by decide)
  have hpc52 : (cuwRs.res.st.toState s (cuwRs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 46) - 0x1000#64))).pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 52) :=
    bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwRs.res, E.eval])
  have h' := PSteps.of_ret (P := ColdPC) codeAt_SG_unrank_wots 52 rfl (cuwRs.res.st.toState s (cuwRs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 46) - 0x1000#64)))
    hpc52 (by rw [hpc52]; exact hret_c)
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end

/-- Ranks of the words whose left half has sum `j`. -/
private def sc_c (w g V j : Nat) : Nat := cntW w 11 j * cntW w g (V - j)

/-- The search for the sum of the left half. -/
private theorem split_run_c {tbl w g V : Nat} (hw : w ≤ 54) (hg : g ≤ 11)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, WDp.sc w g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (ent tbl 11 d) → s.getReg .x9 = BitVec.ofNat 64 (ent tbl g (V - d)) →
    let x := find (WDp.sc w g V) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ ColdSteps s k c t ∧
      t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (ent tbl 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent tbl g (V - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (cntW w g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    have he : ent tbl 11 d + 16 < 0x100000 ∧ ent tbl 11 d % 8 = 0 ∧ ent tbl g (V - d) + 16 < 0x100000 ∧ ent tbl g (V - d) % 8 = 0 ∧ 8 ≤ ent tbl g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run_c s hpc (x := cntW w 11 d) (y := cntW w g (V - d)) hr128
      (cnt_lt64 hw (by omega) _) (cnt_lt64 hw hg _) (by rw [h8]; exact safeAv (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
      (by rw [h9]; exact safeAv (by omega) (by omega) (Or.inl (by unfold VM_LO; omega))) (by rw [h8]; exact hdp 11 (by omega) d (by omega))
      (by rw [h9]; exact hdp g hg (V - d) (by omega)) h11 h12
    change t1.pc = if r < WDp.sc w g V d then _ else _ at p1
    by_cases hlt : r < WDp.sc w g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (WDp.sc w g V) fuel (d + 1) (r - WDp.sc w g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := cuwD_run t1 p1 (P := WDp.sc w g V d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := split_run_c hw hg hV ht8 htb fuel (d + 1) (r - WDp.sc w g V d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩


private def midClob_c : List Reg := callerClob ++ [.x8, .x9, .x18, .x19]

theorem unrankWots_cold (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackMS s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 9700 ∧ cyc ≤ 12350 ∧ ColdSteps s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have F : htW l ≤ 54 ∧ htV l ≤ 441 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := WDp.split_math hl hrk
  have hRlt := WDp.cnt_right_lt hl (htV l - (WotsCode.find (WDp.sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := cuwP_run s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have d0 : DpInMem t0 (dpA l) (htW l) (htV l) := fun k hk x hx => by
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]; exact hdp k hk x hx
  have hmt : MetaAt t0 m l := fun i hi => by
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega)]; exact hm i hi
  obtain ⟨t1, s1, p1, b8, b9, b18, r1, m1⟩ := cuwQ_run t0 p0 hl hmt hm8 (by omega) hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run_c fw fg' (by omega) f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize WotsCode.find (WDp.sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := cuwF_run t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run_c codeAt_SG_unrank_wots 35 (w := 0xb49ff0ef#32) rfl rfl t3 p3 (by rw [p3]; exact coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 35 (by decide))
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_cold t4 (p4.trans (by decide)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (WDp.cnt_lt64 fw (by omega) _))] at i10
  rw [g1, bv_ret_align codeAt_SG_unrank_wots] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := cuwG_run t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run_c codeAt_SG_unrank_wots 41 (w := 0x030000ef#32) rfl rfl t6 p6 (by rw [p6]; exact coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 41 (by decide))
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := unrankHalf_cold (V := htV l) fw (by omega) f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (by decide)) (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by omega) (by omega) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align codeAt_SG_unrank_wots] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, r9, m9⟩ := cuwH_run t8 p8
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run_c codeAt_SG_unrank_wots 45 (w := 0x020000ef#32) rfl rfl t9 p9 (by rw [p9]; exact coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 45 (by decide))
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob_c t2 t8 :=
    (((((r3.trans r4 (c := midClob_c) (by decide) (by decide)).trans r5 (c := midClob_c) (by decide) (by decide)).trans r6 (c := midClob_c) (by decide) (by decide)).trans r7
      (c := midClob_c) (by decide) (by decide)).trans r8 (c := midClob_c) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := unrankHalf_cold (V := htV l) fw (by omega) f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (by decide)) (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact d0 k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
  rw [v1, bv_ret_align codeAt_SG_unrank_wots] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob_c t0 t11 :=
    ((((r1.trans r2 (c := midClob_c) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob_c) (fun _ h => h) (by decide)).trans r10
      (c := midClob_c) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := cuwR_run t11 p11 (S := S) (by omega) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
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
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob_c, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [m12, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega


end WotsCold

/-! ### The offer -/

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
  -- no subtraction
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

/-- The two tests of the quotient `Q`. -/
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


/-! ### The cold word (`u_word` at `SG_PC_u_word` on `signImage`) -/

private theorem ucnt_tail_cold (u : MachineState) (hu : u.pc = uwP 17) (c n : Nat) (hn : n + 1 < 100)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (n + 1)) : ∃ t, ColdSteps u 3 3 t ∧
      t.pc = (if n = 0 then uwP 20 else uwP 14) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x5, .x6] u t ∧ ∀ a, t.getMem a = u.getMem a := by
  refine ⟨_, uw_cold 17 3 wG (by decide) u hu (by simp [Result.obligsSafe, wG.res, Oblig.allSafe]), ?_, ?_, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · simp only [Result.toState_pc, wG.res, E.eval, BinOp.eval, CmpOp.eval, h6, ofN_dec, bne_iff_ne]
    by_cases h0 : n = 0
    · rw [if_pos h0, if_neg (by rw [h0]; exact fun h => h rfl)]; decide
    · rw [if_neg h0, if_pos (ofN_ne (by omega) (by decide) h0)]; decide
  · change u.getReg .x5 + 8#64 = _
    rw [h5]; exact (BitVec.ofNat_add ..).symm
  · change u.getReg .x6 + 18446744073709551615#64 = _
    rw [h6, ofN_dec]

/-- The comparison. -/
private theorem ucnt_cmp_cold (s : MachineState) (hpc : s.pc = uwP 14) (c d w1 : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if d = w1 then uwP 16 else uwP 17) ∧ RegsPreserved [.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e5 : s.getReg .x5 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [h5, ← BitVec.ofNat_add, show 0x1000 + 8 * c + 608 = 0x1260 + 8 * c by omega]
  have hv : safeAccessValid (s.getReg .x5 + 608#64) 8 = true := by
    rw [e5]; exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  refine ⟨_, uw_cold 14 2 wE (by decide) s hpc (by simpa [Result.obligsSafe, wE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wE.res, E.eval, BinOp.eval, CmpOp.eval, e5, h7, hm, bne_iff_ne]
  by_cases h : d = w1
  · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]; decide
  · rw [if_neg h, if_pos (ofN_ne hd hw h)]; decide

private theorem ucnt_inc_cold (s : MachineState) (hpc : s.pc = uwP 16) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = uwP 17 ∧ t.getReg .x28 = s.getReg .x28 + 1#64 ∧
    RegsPreserved [.x28] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uw_cold 16 1 wF (by decide) s hpc (by simp [Result.obligsSafe, wF.res, Oblig.allSafe]), by simp only [Result.toState_pc, wF.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- One round of the count. -/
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

private theorem ucnt_loop_cold (w1 : Nat) (hw : w1 < 2 ^ 64) (v : List Nat) (hv : v.length ≤ 22) (hd : ∀ d ∈ v, d < 2 ^ 64) : ∀ (n c k : Nat) (s : MachineState), c + (n + 1) = v.length → k ≤ c →
    s.pc = uwP 14 → (∀ c < v.length, s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (v.getD c 0)) →
    s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c) → s.getReg .x6 = BitVec.ofNat 64 (n + 1) → s.getReg .x7 = BitVec.ofNat 64 w1 →
    s.getReg .x28 = BitVec.ofNat 64 k →
    ∃ t j, j ≤ 6 * (n + 1) ∧ ColdSteps s j j t ∧ t.pc = uwP 20 ∧ t.getReg .x28 = BitVec.ofNat 64 (k + (v.drop c).count w1) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step_cold s hpc c _ w1 0 k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    refine ⟨t, j, hj, st, p, ?_, r, m⟩
    rw [v28, List.drop_eq_getElem_cons hcl, List.drop_eq_nil_of_le (by omega), ← List.getElem_eq_getD (h := hcl)]
    simp [List.count_cons]
  | succ n ih =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step_cold s hpc c _ w1 (n + 1) k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    obtain ⟨t', j', hj', st', p', w28, r', m'⟩ := ih (c + 1) _ t (by omega) (by split <;> omega) p (fun c h => (m _).trans (hm c h)) v5 v6 ((r _ (by decide)).trans h7) v28
    refine ⟨t', j + j', by omega, st.trans st', p', ?_, r.trans r' (fun _ h => h) (fun _ h => h), fun a => (m' a).trans (m a)⟩
    rw [w28, List.drop_eq_getElem_cons hcl, List.count_cons, ← List.getElem_eq_getD (h := hcl)]
    simp only [beq_iff_eq]; congr 1; omega

/-- What `unrank_wots` does in the sign program (`unrankWots_spec` at `wotsAt_SG`). -/

theorem ubA (k : Nat) : BitVec.ofNat 64 UB + BitVec.ofNat 64 k = BitVec.ofNat 64 (UB + k) := (BitVec.ofNat_add ..).symm

private theorem wA_run_cold (s : MachineState) (hpc : s.pc = uwP 0) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = uwP 1 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (F + 136) then s.getReg .x1 else s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 0 1 wA (by decide) s hpc ?_, by simp only [Result.toState_pc, wA.res, E.eval]; decide, fun r => SymState.regsPreserved (clob := []) rfl s _ r (List.not_mem_nil), fun a => ?_⟩
  · simp only [Result.obligsSafe, wA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h2, e, safeAv (n := F + 136) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), and_true]
  · rw [← e, ← h2]; rfl

private theorem wB_run_cold (s : MachineState) (hpc : s.pc = uwP 1) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_unrank_wots ∧
    t.getReg .x1 = uwP 5 ∧ t.getReg .x10 = ub s 104 ∧ t.getReg .x11 = s.getReg .x28 ∧ t.getReg .x12 = s.getReg .x29 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_cold 1 4 wB (by decide) s hpc ?_, by simp only [Result.toState_pc, wB.res, E.eval], by simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, h27, ubA]
  all_goals simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

private theorem wC_run_cold (s : MachineState) (hpc : s.pc = uwP 5) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmlo : 0xfe0000 ≤ m) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_fold_ok ∧ t.getReg .x1 = uwP 8 ∧ t.getReg .x10 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      RegsPreserved [.x1, .x6, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 5 3 wC (by decide) s hpc ?_, by simp only [Result.toState_pc, wC.res, E.eval] <;> decide, by simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h27, hm', e, safeAv (n := m + 24) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), true_and, and_true]; decide
  · simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval, BinOp.eval, h27, hm', e]

private theorem wD_run_cold (s : MachineState) (hpc : s.pc = uwP 8) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmlo : 0xfe0000 ≤ m) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = uwP 14 ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      t.getReg .x7 = s.getMem (BitVec.ofNat 64 (m + 32)) + 18446744073709551615#64 ∧ t.getReg .x28 = 0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  have e' : BitVec.ofNat 64 m + 32#64 = BitVec.ofNat 64 (m + 32) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 8 6 wD (by decide) s hpc ?_, by simp only [Result.toState_pc, wD.res, E.eval]; decide, rfl, ?_, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wD.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h27, hm', e, e', safeAv (n := m + 24) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), safeAv (n := m + 32) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), true_and, and_true]; decide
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

private theorem wK_run_cold (s : MachineState) (hpc : s.pc = uwP 25) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_u_const ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 136)) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_cold 25 2 wK (by decide) s hpc ?_, by simp only [Result.toState_pc, wK.res, E.eval] <;> decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, wK.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2, e, safeAv (n := F + 136) (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)), and_true]
  · simp only [Result.toState_getReg, wK.res, RegFile.get, E.eval, BinOp.eval, h2, e]

/-- Registers of `u_const`. -/

def ucClob : List Reg := [.x5, .x6, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23]

/-- `u_const`. -/
theorem const_run (s : MachineState) (hpc : s.pc = NAT_PC_rep_nodem) (U : Up) (pt : Nat) (hU : UpOK U) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (fx : UFix U s) (hp : ub s 136 = BitVec.ofNat 64 pt) :
    ∃ t, Steps emuSignImage s 13 13 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ RegsPreserved ucClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := roLo; have hmm := hU.m; have hy := hU.y
  have mv := metaU hy.2 fx.mt
  have a1 : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 U.m := by rw [ubA]; exact fx.m
  have a2 : s.getMem (BitVec.ofNat 64 UB + 136#64) = BitVec.ofNat 64 pt := by rw [ubA]; exact hp
  have a3 : s.getMem (BitVec.ofNat 64 UB + 96#64) = BitVec.ofNat 64 U.cr := by rw [ubA]; exact fx.cr
  have eA : ∀ k, BitVec.ofNat 64 U.m + BitVec.ofNat 64 k = BitVec.ofNat 64 (U.m + k) := fun k => (BitVec.ofNat_add ..).symm
  have b : ∀ k, k % 8 = 0 → k ≤ 120 → accessValid (BitVec.ofNat 64 (U.m + k)) 8 = true := fun k h h' => av (by omega) (by omega)
  have sK := symRun_sound kA (CodeAt.sub codeAt_NAT_rep_nodem 0 12 (by decide)) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, kA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, a1, eA, b 72 (by decide) (by decide), b 80 (by decide) (by decide), b 88 (by decide) (by decide),
      b 64 (by decide) (by decide), b 48 (by decide) (by decide), true_and, and_true]
    decide)
  have pK : (kA.res.toState s).pc = NAT_PC_rep_nodem + BitVec.ofNat 64 (4 * 12) := by simp only [Result.toState_pc, kA.res, E.eval]; decide
  have rK : RegsPreserved ucClob s (kA.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.trans (k₁ := 12) (c₁ := 12) sK (Steps.of_ret codeAt_NAT_rep_nodem 12 rfl _ pK), ?_, ?_, fun r hr => by rw [MachineState.getReg_setPC]; exact rK r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a⟩
  · rw [← rK .x1 (by decide)]; rfl
  · constructor <;> simp only [MachineState.getReg_setPC, Result.toState_getReg, kA.res, RegFile.get, E.eval, BinOp.eval, h27, a1, a2, a3, eA, mv.T, mv.lim, mv.N0, mv.N1, mv.ba, BitVec.add_zero]; rfl


theorem quot24 (x : Nat) (hx : x < 2 ^ 32) : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  have : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 = BitVec.ofNat 64 (x + 1) := by
    unfold rv64_divu
    rw [if_neg (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega : 24 * (x + 1) < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : x + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left (x + 1) (show 0 < 24 by decide)
  rw [this, ofN_dec]

/-- Cold `u_hit` on `signImage` (`≤ 22` guest instructions, stopping at `0x3344` if `w144 = 0` or `0x3350` if `w144 = 3`). -/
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
  -- Part 1: u_hit[0..11) computes x6 = (hitPair pt x y).1, x5 = (hitPair pt x y).2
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
  -- Part 2: u_hit[11..20) stores H+88, H+120, UB+144:=1, loads x9/x21/x23, branches on w144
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
  · -- Phase 1: w144 = 0, branch not taken -> uhP_cold 20 = 0x3344
    have p5 : u5.pc = 0x3e08#64 := by
      simp only [u5, Result.toState_pc, hQc.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5]; decide
    exact ⟨u5, _, _, by omega, by omega, st5, by rw [if_pos rfl]; exact p5, u5_9, u5_21, u5_23,
      fun h => absurd h (by decide), by rw [if_pos rfl]; exact r5, m5⟩
  · -- Phase 2: w144 = 3, branch taken -> uhP_cold 21, run 2 instructions -> uhP_cold 23 = 0x3350
    have p5 : u5.pc = uhP_cold 21 := by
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

/-- Cold `u_word` on `signImage` (`k ≤ 10000` guest instructions, stopping at `SG_PC_u_hit`, `ufP_cold`, or `SG_PC_u_const`). -/
private theorem word_run_cold (s : MachineState) (hpc : s.pc = uwP 0) (U : Up) (F pt rk j : Nat) (hU : UpOK U) (fx : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : 0xfe0000 + 48 ≤ F) (hF2 : F + 144 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32) :
    ∃ t k c, k ≤ 10000 ∧ c ≤ 13000 ∧ ColdSteps s k c t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (offR F pt) s t ∧
      if skipOK U.y (unrankWots U.y rk) = true then t.pc = SG_PC_u_hit ∧ WDigs t (unrankWots U.y rk) (htL U.y) ∧ ∀ y, UB ≤ y → y < UB + 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y)
      else if j = 0 then t.pc = ufP_cold else t.pc = SG_PC_u_const ∧ t.getReg .x1 = s.getReg .x1 ∧ ub t 120 = BitVec.ofNat 64 (j - 1) ∧ ub t 136 = BitVec.ofNat 64 pt := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hn1, hn2, hn3, hn4, -⟩ := numU hy.2
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have em : (BitVec.ofNat 64 U.m).toNat = U.m := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨a, sa, pa, ra, ma⟩ := wA_run_cold s hpc F h2 h8 (by omega) (by omega)
  have ma' : MemEqOutside (offR F pt) s a := fun x hx => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [ma, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  have fa := fx.frame hU hp hF hF2 ma'
  obtain ⟨b, sb, pb, b1, b10, b11, b12, rb, mb⟩ := wB_run_cold a pa ((ra _).trans h27)
  have b2 : b.getReg .x2 = BitVec.ofNat 64 F := ((rb _ (by decide)).trans (ra _)).trans h2
  have mb' : MemEqOutside (offR F pt) s b := fun x hx => (mb x).trans (ma' x hx)
  have fb := fx.frame hU hp hF hF2 mb'
  obtain ⟨c, kc, cc, hkc, hcc, sc, ⟨pc, rc, mc⟩, dc⟩ := unrankWots_cold b pb U.y rk (BitVec.ofNat 64 U.m) hy.2 hrk fb.mt (by omega) (by rw [b2]; omega) (by omega) fb.dp
    (by unfold StackMS; rw [b2]; omega) (b10.trans fa.m) (by rw [b11, ra, h28]) (by rw [b12, ra, h29])
  rw [b1, show uwP 5 &&& ~~~1#64 = uwP 5 by decide] at pc
  have mc' : MemEqOutside (offR F pt) b c := fun x hx => mc x (by
    simp only [offR, stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)
  have msc : MemEqOutside (offR F pt) s c := fun x hx => (mc' x hx).trans (mb' x hx)
  have rsc : RegsPreserved callerClob s c := fun r hr => (rc r hr).trans ((rb.mono (c₂ := callerClob) (by decide) r hr).trans (ra r))
  have keep : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → c.getMem (BitVec.ofNat 64 n) = a.getMem (BitVec.ofNat 64 n) := fun n h0 h1 h2 => (mc _ (by
    rw [bv_ofNat_toNat_of_lt h0]; simp only [stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (mb _)
  have fc := fx.frame hU hp hF hF2 msc
  obtain ⟨hlen, hlt, _⟩ := Bud.unrankWots_ok hy.2 hrk
  obtain ⟨d, sd, pd, d1, d10, rd, md⟩ := wC_run_cold c pc U.m ((rsc _ (by decide)).trans h27) fc.m (by omega) (by omega) (by omega)
  obtain ⟨e, ke, hke, se, e10, pe, re, me⟩ := foldOk_cold d U.y (unrankWots U.y rk) pd hy.2 (by rw [d10, (metaU hy.2 fc.mt).L]) (fun i hi => (md _).trans (dc i hi))
    (fun i hi => by rw [← List.getElem_eq_getD (h := by omega)]; exact hlt _ (List.getElem_mem (l := unrankWots U.y rk) (n := i) (by omega)))
    (by rw [d1]; unfold SG_PC_fold_ok uwP; decide)
  rw [d1, show uwP 8 &&& ~~~1#64 = uwP 8 by decide] at pe
  have rse : RegsPreserved callerClob s e := fun r hr => (re.mono (c₂ := callerClob) (by decide) r hr).trans ((rd.mono (c₂ := callerClob) (by decide) r hr).trans (rsc r hr))
  have mce : ∀ x, e.getMem x = c.getMem x := fun x => (me x).trans (md x)
  have fe := fx.frame hU hp hF hF2 (fun x hx => (mce x).trans (msc x hx))
  obtain ⟨f, sf, pf, f5, f6, f7, f28, rf, mf⟩ := wD_run_cold e pe U.m ((rse _ (by decide)).trans h27) fe.m (by omega) (by omega) (by omega)
  have mv := metaU hy.2 fe.mt
  obtain ⟨L, hL⟩ : ∃ L, htL U.y = L + 1 := ⟨htL U.y - 1, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, htW U.y = W + 1 := ⟨htW U.y - 1, by omega⟩
  obtain ⟨g, kg, hkg, sg, pg, g28, rg, mg⟩ := ucnt_loop_cold W (by omega) (unrankWots U.y rk) (by omega) (fun x hx => by have := hlt x hx; omega) L 0 0 f (by omega) le_rfl pf
    (fun i hi => by
      rw [mf, mce]; have := dc i (by omega)
      rwa [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm] at this)
    f5 (by rw [f6, mv.L, hL]) (by rw [f7, mv.w, hW, ofN_dec]) f28
  rw [List.drop_zero, Nat.zero_add] at g28
  obtain ⟨h, sh, ph, rh, mh⟩ := wH_run_cold g pg _ (lt_of_le_of_lt List.count_le_length (by omega)) (Fold.FoldOK U.y (unrankWots U.y rk)) g28 (by rw [rg _ (by decide), rf _ (by decide), e10])
  have rsh : RegsPreserved callerClob s h := fun r hr => by
    rw [rh.mono (c₂ := callerClob) (by decide) r hr, rg.mono (c₂ := callerClob) (by decide) r hr, rf.mono (c₂ := callerClob) (by decide) r hr, rse r hr]
  have mch : ∀ x, h.getMem x = c.getMem x := fun x => by rw [mh, mg, mf, mce]
  have msh : MemEqOutside (offR F pt) s h := fun x hx => (mch x).trans (msc x hx)
  have S := ((((((sa.trans sb).trans sc).trans sd).trans se).trans sf).trans sg).trans sh
  simp only [skip_eq hW, decide_eq_true_eq]
  by_cases ok : (unrankWots U.y rk).count W < 3 ∧ Fold.FoldOK U.y (unrankWots U.y rk)
  · rw [if_pos ok] at ph
    exact ⟨h, _, _, by omega, by omega, S, rsh, msh, by rw [if_pos ok]; exact ⟨ph, fun i hi => (mch _).trans (dc i hi), fun y y1 y2 => by
      rw [mch, keep y (by omega) (by omega) (by omega), ma, if_neg (ofN_ne (by omega) (by omega) (by omega))]⟩⟩
  rw [if_neg ok] at ph
  simp only [if_neg ok]
  have k1 : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → n ≠ F + 136 → h.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n a1 a2 a3 a4 => by
    rw [mch, keep n a1 a2 a3, ma, if_neg (ofN_ne a1 (by omega) a4)]
  obtain ⟨u, si, pi, i5, ri, mi⟩ := wI_run_cold h ph j (by omega) ((rsh _ (by decide)).trans h27) ((k1 _ (by omega) (by omega) (by omega) (by omega)).trans h120)
  have rsi : RegsPreserved callerClob s u := fun r hr => (ri.mono (c₂ := callerClob) (by decide) r hr).trans (rsh r hr)
  by_cases j0 : j = 0
  · rw [if_pos j0] at pi
    exact ⟨u, _, _, by omega, by omega, S.trans si, rsi, fun x hx => (mi x).trans (msh x hx), by rw [if_pos j0]; exact pi⟩
  rw [if_neg j0] at pi
  obtain ⟨v, sv, pv, rv, mv⟩ := wJ_run_cold u pi (j - 1) ((rsi _ (by decide)).trans h27) (by rw [i5, Nat.sub_add_cancel (by omega)])
  have rsv : RegsPreserved callerClob s v := fun r hr => (rv.mono (c₂ := callerClob) (by decide) r hr).trans (rsi r hr)
  have msv : MemEqOutside (offR F pt) s v := fun x hx => by
    rw [mv, if_neg (fun he => by subst he; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega), mi, msh x hx]
  obtain ⟨w, sw, pw, w1, rw', mw⟩ := wK_run_cold v pv F ((rsv _ (by decide)).trans h2) h8 (by omega) (by omega)
  have w1' : w.getReg .x1 = s.getReg .x1 := by
    rw [w1, mv, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, mch, keep (F + 136) (by omega) (by omega) (by omega), ma, if_pos rfl]
  have rsw : RegsPreserved callerClob s w := fun r hr => (rw'.mono (c₂ := callerClob) (by decide) r hr).trans (rsv r hr)
  refine ⟨w, _, _, by omega, by omega, ((S.trans si).trans sv).trans sw, rsw, fun x hx => (mw x).trans (msv x hx), ?_⟩
  rw [if_neg j0]
  exact ⟨pw, w1', by rw [ub, mw, mv, if_pos rfl],
    by rw [ub, mw, mv, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, k1 (UB + 136) (by omega) (by omega) (by omega) (by omega)]; exact h136⟩

theorem word_run (s : MachineState) (hpc : s.pc = NAT_PC_vm_cb_word)
    (U : Up) (H F tb EB y x pt rk j : Nat) (w144 : Word) (hU : UpOK U) (fx : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : 0xfe0000 + 48 ≤ F) (hF2 : F + 144 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y))
    (hc : HitCtx H F tb EB y x pt w144 s) :
    ∃ t k c, k ≤ 270700 ∧ c ≤ 270700 ∧ Steps emuSignImage s k c t ∧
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
  have hsafe_hi : ∀ n, 0xfe0000 ≤ n → n < 2 ^ 24 → SafeWord (BitVec.ofNat 64 n) := fun n h1 h2 =>
    Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega)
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
    · -- Phase 1 (`w144 = 0`): exit via cb_hit69_exit_bridge
      rw [if_pos rfl] at g2_pc g2_reg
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
    · -- Phase 2 (`w144 = 3`): exit via cb_hit82_exit_bridge
      rw [if_neg (by decide)] at g2_pc g2_reg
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
      refine ⟨fun r hr => ?_, fun a ha => ?_, h3_pc.trans (by decide)⟩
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
      obtain ⟨h4, k4, c4, hk4, hc4, st4, h4_pc, h4_x1, h4_gregs, h4_hregs, h4_safe, h4_unsafe⟩ :=
        cb_const_exit_bridge ⟨hpc, rfl⟩ fx.uops fx.cb0 hcs g1_pc
      have h4_mem : MemEqOutside (offR F pt) s h4 := fun a ha => by
        by_cases hsf : SafeWord a
        · exact (h4_safe a hsf).trans (hmg a ha)
        · have hout : a.toNat < 0xfd8208 ∨ 0xfd8320 ≤ a.toNat := by
            simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; omega
          exact h4_unsafe a hsf hout
      have h4_x27 : h4.getReg .x27 = BitVec.ofNat 64 UB := (h4_hregs .x27 (by decide)).trans h27
      have h4_136 : ub h4 136 = BitVec.ofNat 64 pt := (h4_safe _ (hsafe_lt _ (by omega))).trans g1_136
      obtain ⟨h5, st5, h5_pc, h5_oc, h5_reg, h5_mem⟩ :=
        const_run h4 h4_pc U pt hU h4_x27 (fx.frame hU hp hF hF2 h4_mem) h4_136
      have h5_pc' : h5.pc = s.getReg .x1 &&& ~~~1#64 :=
        h5_pc.trans (congrArg (· &&& ~~~1#64) (h4_x1.trans (g1_x1.trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide)))))
      have h5_pres : RegsPreserved callerClob s h5 := fun r hr => by
        cases r <;> first
          | (simp [callerClob] at hr; done)
          | rfl
          | exact h5_oc.s1.trans h9.symm
          | exact h5_oc.s7.trans h23.symm
          | exact (h5_reg _ (by decide)).trans (h4_hregs _ (by decide))
          | exact (h5_reg _ (by decide)).trans ((h4_gregs _ (by decide)).trans ((hrg _ (by decide)).trans (cbGuestInitAt_getReg_arg s SG_PC_u_word (by decide))))
      have h5_mem_out : MemEqOutside (offR F pt) s h5 := fun a ha => (h5_mem a).trans (h4_mem a ha)
      refine ⟨h5, k4 + 13, c4 + 13, by omega, by omega, st4.trans st5, ?_⟩
      rw [if_neg ok, if_neg j0]
      exact ⟨h5_pres, h5_mem_out, h5_pc', h5_oc,
        (h5_mem _).trans ((h4_safe _ (hsafe_lt _ (by omega))).trans g1_120)⟩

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

/-- **One offer** in the sign program. -/
theorem oneSpec_SG : OneSpec emuSignImage NAT_PC_u_offer NAT_PC_ms_search ufP := by
  intro s U H F tb EB y x pt e n j w144 v w hpc hU fx oc hp h136 h2 h8 hF hF2 h1 he_eq h21 he8 he1 he2 hw hv h26 hn h120 hj hhc
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hc1 : cW1 = 270800 := rfl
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
