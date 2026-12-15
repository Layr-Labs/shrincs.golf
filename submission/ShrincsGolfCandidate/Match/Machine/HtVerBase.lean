-- PiHiker. Incorporates @yukonautominer's 5,301-byte verifier and
-- the 661-byte signer data suffix from Layr-Labs/shrincs.golf #923
-- (df80167fec8f8269b748f4214737ff42aa03bbb7, Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.FtsVerBase
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldSpec

/-! # `ht_verify`: frame, layer registers, small steps (Wave 2 stackless 185w) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000

/-! ### Code (direct indexing into 185-word `CODE_ht_verify`) -/

def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop i).take n
/-- Address of instruction `i`. -/
abbrev pcv (i : Nat) : Word := BitVec.ofNat 64 (VF_PC_ht_verify.toNat + 4 * i)

theorem pcv_eq (i : Nat) : pcv i = VF_PC_ht_verify + BitVec.ofNat 64 (4 * i) := by
  simpa only [pcv, BitVec.ofNat_toNat, BitVec.setWidth_eq] using (bv_ofNat_add VF_PC_ht_verify.toNat (4 * i)).symm

theorem code_sl (i n : Nat) (h : i + n ≤ 172) : CodeAt verifyImage (pcv i) (sl i n) := by
  have hlen : CODE_ht_verify.length = 172 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by omega)
  simpa only [sl, pcv_eq] using h1

set_option maxRecDepth 20000 in
theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage (pcv 24) (CODE_divmod_144_nhtx.take 21) := by
  have h := CodeAt.sub codeAt_VF_ht_verify 24 21 (by decide)
  rw [show VF_PC_ht_verify + BitVec.ofNat 64 (4 * 24) = pcv 24 by decide,
    show (CODE_ht_verify.drop 24).take 21 = CODE_divmod_144_nhtx.take 21 by decide +kernel] at h
  exact h

/-- One straight piece of `ht_verify`. -/
theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 172) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho

/-! ### 21-word `divmod_144_nhtx` (leaves `Q` in `x7`, `rk_lo` in `x30`, `rk_hi` in `x29`) -/

private def dm144PreV : List (BitVec 32) := CODE_divmod_144_nhtx.take 14
private def dm144B1V  : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 14).take 1
private def dm144B2V  : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 15).take 1
private def dm144SubV : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 16).take 5

shrincs_block dm144PreSymV := symRun {} dm144PreV 0x1000#64 20
shrincs_block dm144B1SymV  := symRun {} dm144B1V  0x1000#64 4
shrincs_block dm144B2SymV  := symRun {} dm144B2V  0x1000#64 4
shrincs_block dm144SubSymV := symRun {} dm144SubV 0x1000#64 8

private theorem dm144IndepPreV : allPcIndep dm144PreV = true := rfl
private theorem dm144IndepB1V  : allPcIndep dm144B1V  = true := rfl
private theorem dm144IndepB2V  : allPcIndep dm144B2V  = true := rfl
private theorem dm144IndepSubV : allPcIndep dm144SubV = true := rfl

private theorem dm144PresPreV   : regFilePreserved divmod144Clob dm144PreSymV.res.st.regs = true := rfl
private theorem dm144PresB1AllV : regFilePreserved []            dm144B1SymV.res.st.regs  = true := rfl
private theorem dm144PresB2AllV : regFilePreserved []            dm144B2SymV.res.st.regs  = true := rfl
private theorem dm144PresSubV   : regFilePreserved divmod144Clob dm144SubSymV.res.st.regs = true := rfl
private theorem dm144MemPreV : dm144PreSymV.res.st.mem = [] := rfl
private theorem dm144MemB1V  : dm144B1SymV.res.st.mem  = [] := rfl
private theorem dm144MemB2V  : dm144B2SymV.res.st.mem  = [] := rfl
private theorem dm144MemSubV : dm144SubSymV.res.st.mem = [] := rfl

private theorem mulhu_toNatH (a b : Word) : (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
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

private theorem sub128_eqH {X P R : Nat} (hPR : P + R = X) (hR : R < 2 ^ 128) :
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
    have hsum : X = 2 ^ 64 * (P / 2 ^ 64 + R / 2 ^ 64) + (P % 2 ^ 64 + R % 2 ^ 64) := by rw [← hPR]; linarith
    rw [hsum, Nat.mul_add_div (by positivity : 0 < 2 ^ 64),
      show P / 2 ^ 64 + R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 =
        P / 2 ^ 64 + (R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) by ring,
      Nat.add_mod, Nat.add_mod ((P / 2 ^ 64) % 2 ^ 64)]
    simp [Nat.mod_mod, Nat.add_assoc]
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
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) = R % 2 ^ 64 := by omega
      rw [this, Nat.mod_eq_of_lt hRlt]
  have hb_eq : b.toNat = (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 := by
    simp only [b, BitVec.ult, hw0, hp0, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, decide_eq_false (by omega)]; rfl
    · have hdiv1 : (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 = 1 := by
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 1 * 2 ^ 64 := by omega
        rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1, decide_eq_true (by omega)]; rfl
  refine ⟨hlo, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt hRhi]
  have hw1_eq : w1 = p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b := by
    apply BitVec.eq_of_toNat_eq
    rw [hw1, hXhi, BitVec.toNat_add, BitVec.toNat_add, hp1, bv_ofNat_toNat_of_lt hRhi, hb_eq, Nat.mod_add_mod]
  rw [hw1_eq]
  have hcancel : p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) := by bv_omega
  rw [hcancel, bv_ofNat_toNat_of_lt hRhi]

theorem divmod144_specV {image : Image} {base : Word}
    (hcode : CodeAt image base (CODE_divmod_144_nhtx.take 21)) (s : MachineState) (hpc : s.pc = base)
    (ly : Nat) (w0 w1 w2 : Word)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = w1) (ha2 : s.getReg .x12 = w2)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 22 ∧ cyc ≤ 34 ∧
      Steps image s k cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 21) ∧
      t.getReg .x7 = BitVec.ofNat 64 (X / N) ∧
      t.getReg .x30 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
      t.getReg .x29 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
      RegsPreserved divmod144Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro X N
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
    rw [hmul] at hqhi; dsimp only [R]; omega
  have hR128 : R < 2 ^ 128 := lt_trans hRlt h2N
  have ht0_eq : (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)).toNat = X / 2 ^ 111 := by
    have hpart1 : ((w2 <<< 48) >>> 31).toNat = (w2.toNat % 2 ^ 16) * 2 ^ 17 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← pow_add]
      have h48 : (2 : Nat) ^ 48 = 2 ^ 17 * 2 ^ 31 := by rw [← pow_add]
      rw [h64, Nat.mul_mod_mul_right, h48, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have hpart2 : (w1 >>> 47).toNat = w1.toNat / 2 ^ 47 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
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
    rw [mulhu_toNatH, ht0_eq, bv_ofNat_toNat_of_lt hM_lt, bv_ofNat_toNat_of_lt (by omega : q < 2 ^ 64)]
  have hN_lo : (BitVec.ofNat 64 (N % 2 ^ 64)).toNat = N % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hN_hi : (BitVec.ofNat 64 (N / 2 ^ 64)).toNat = N / 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
  have hP_lo : BitVec.ofNat 64 q * BitVec.ofNat 64 (N % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), hN_lo, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hP_hi : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N % 2 ^ 64)) +
      BitVec.ofNat 64 q * BitVec.ofNat 64 (N / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, mulhu_toNatH, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega),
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
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by simp only [X]; rw [h128]; ring
    rw [hX1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w0.isLt]
  have hXhi : BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64) = w1 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by simp only [X]; rw [h128]; ring
    rw [hX1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w1.isLt]
  have hPR : q * N + R = X := Nat.add_sub_of_le hqlo
  obtain ⟨hR_lo, hR_hi⟩ := sub128_eqH hPR hR128
  rw [hXlo] at hR_lo hR_hi
  rw [hXhi] at hR_hi
  have hsubPre : CodeAt image base dm144PreV := by
    simpa [dm144PreV, List.take_take, List.drop_take] using CodeAt.sub hcode 0 14 (by decide)
  have hstPre := symRun_reloc dm144PreSymV dm144IndepPreV hsubPre s hpc
    (by simp [Result.obligs, dm144PreSymV.res, Oblig.all])
  set u1 := dm144PreSymV.res.st.toState s (dm144PreSymV.res.pc.eval s + (base - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved divmod144Clob s u1 := SymState.regsPreserved dm144PresPreV s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dm144MemPreV s _
  have hu1_t2 : u1.getReg .x7 = BitVec.ofNat 64 q := by
    simp only [hu1, SymState.toState_getReg, dm144PreSymV.res, RegFile.get, E.eval, BinOp.eval,
      ha1, ha2, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl]
    exact hq_bv
  have hP_lo' : BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := hP_lo
  have hP_hi' : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) +
      BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := hP_hi
  have hu1_t5 : u1.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSymV.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo']
    exact hR_lo
  have hu1_t4 : u1.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSymV.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo', hP_hi']
    exact hR_hi
  have hdiv : ∀ (qF RF : Nat), RF < N → qF * N + RF = X → X / N = qF ∧ X % N = RF := by
    intro qF RF hRF hEq
    have h1 : X = N * qF + RF := by linarith
    exact ⟨by rw [h1, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hRF, Nat.add_zero],
           by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hRF]⟩
  have hdoSub : ∀ (u : MachineState), N ≤ R →
      u.pc = base + BitVec.ofNat 64 (4 * 16) →
      u.getReg .x7 = BitVec.ofNat 64 q →
      u.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) →
      u.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) →
      u.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) →
      u.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState,
        Steps image u 5 5 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 21) ∧
        t.getReg .x7 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x30 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
        t.getReg .x29 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u hNR hupc h7 h13 h14 h30 h29 hregU hmemU
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dm144SubV := by
      simpa [dm144SubV, List.take_take, List.drop_take] using CodeAt.sub hcode 16 5 (by decide)
    have hstS := symRun_reloc dm144SubSymV dm144IndepSubV hsubS u hupc
      (by simp [Result.obligs, dm144SubSymV.res, Oblig.all])
    set uS := dm144SubSymV.res.st.toState u _ with huS
    have huSpc : uS.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [huS, SymState.toState_pc, dm144SubSymV.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved divmod144Clob u uS := SymState.regsPreserved dm144PresSubV u _
    have hmemS : ∀ a, uS.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemSubV]; exact hmemU a
    have hRN_lt : R - N < 2 ^ 128 := by omega
    obtain ⟨hsLo, hsHi⟩ := sub128_eqH (X := R) (P := N) (R := R - N) (by omega) hRN_lt
    have hRmod64 : (R / 2 ^ 64) % 2 ^ 64 = R / 2 ^ 64 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    have hNmod64 : (N / 2 ^ 64) % 2 ^ 64 = N / 2 ^ 64 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    rw [hRmod64, hNmod64] at hsHi
    obtain ⟨hqe, hre⟩ := hdiv (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ⟨uS, Steps.of_eq hstS rfl rfl, huSpc, ?_, ?_, ?_, hregU.trans hregS (fun _ h => h) (fun _ h => h), hmemS⟩
    · rw [hqe]; simp only [huS, SymState.toState_getReg, dm144SubSymV.res, RegFile.get, E.eval, BinOp.eval, h7]; exact bv_ofNat_add q 1
    · rw [hre]; simp only [huS, SymState.toState_getReg, dm144SubSymV.res, RegFile.get, E.eval, BinOp.eval, h30, h13]; exact hsLo
    · rw [hre]; simp only [huS, SymState.toState_getReg, dm144SubSymV.res, RegFile.get, E.eval, BinOp.eval, h29, h30, h13, h14]; exact hsHi
  have hRhi_lt : R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hNhi_lt : N / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hRlo_lt : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hNlo_lt : N % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  by_cases hltHi : R / 2 ^ 64 < N / 2 ^ 64
  · have hRN : R < N := by
      have h1 : 2 ^ 64 * (R / 2 ^ 64 + 1) ≤ 2 ^ 64 * (N / 2 ^ 64) := Nat.mul_le_mul_left _ hltHi
      have hdist : 2 ^ 64 * (R / 2 ^ 64 + 1) = 2 ^ 64 * (R / 2 ^ 64) + 2 ^ 64 := by ring
      have h2 := Nat.div_add_mod R (2 ^ 64); have h3 := Nat.div_add_mod N (2 ^ 64)
      linarith [hRlo_lt, hNlo_lt]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 21) := by
      have hcmp : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) = true := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt, decide_eq_true hltHi]
      simp only [hu1, SymState.toState_pc, dm144PreSymV.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_hi, hcmp, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨hqe, hre⟩ := hdiv q R hRN hPR
    exact ⟨u1, dm144PreSymV.res.steps, dm144PreSymV.res.cycles, by decide, by decide, hstPre, hu1pc,
      hqe ▸ hu1_t2, hre ▸ hu1_t5, hre ▸ hu1_t4, hreg1, hmem1⟩
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      have hcmp : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt, decide_eq_false hltHi]
      simp only [hu1, SymState.toState_pc, dm144PreSymV.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_hi, hcmp, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dm144B1V := by
      simpa [dm144B1V, List.take_take, List.drop_take] using CodeAt.sub hcode 14 1 (by decide)
    have hstB1 := symRun_reloc dm144B1SymV dm144IndepB1V hsubB1 u1 hu1pc
      (by simp [Result.obligs, dm144B1SymV.res, Oblig.all])
    set u2 := dm144B1SymV.res.st.toState u1 _ with hu2
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) := by rw [hreg1 .x13 (by decide), ha3]
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) := by rw [hreg1 .x14 (by decide), ha4]
    have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r => SymState.regsPreserved dm144PresB1AllV u1 _ r (by simp)
    have hreg2 : RegsPreserved divmod144Clob s u2 := fun r hr => (hu2_regs r).trans (hreg1 r hr)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemB1V]; exact hmem1 a
    by_cases hneHi : R / 2 ^ 64 ≠ N / 2 ^ 64
    · have hNR : N ≤ R := by
        have hgt : N / 2 ^ 64 + 1 ≤ R / 2 ^ 64 := by omega
        have h1 : 2 ^ 64 * (N / 2 ^ 64 + 1) ≤ 2 ^ 64 * (R / 2 ^ 64) := Nat.mul_le_mul_left _ hgt
        have hdist : 2 ^ 64 * (N / 2 ^ 64 + 1) = 2 ^ 64 * (N / 2 ^ 64) + 2 ^ 64 := by ring
        have h2 := Nat.div_add_mod R (2 ^ 64); have h3 := Nat.div_add_mod N (2 ^ 64)
        omega
      have hneBv : BitVec.ofNat 64 (R / 2 ^ 64) ≠ BitVec.ofNat 64 (N / 2 ^ 64) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt] at this; exact hneHi this
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [hu2, SymState.toState_pc, dm144B1SymV.res, E.eval, CmpOp.eval, hu1_t4, hu1_14,
          bne_iff_ne, if_pos hneBv]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, htSt, htRest⟩ := hdoSub u2 hNR hu2pc (by rw [hu2_regs, hu1_t2])
        (by rw [hu2_regs, hu1_13]) (by rw [hu2_regs, hu1_14]) (by rw [hu2_regs, hu1_t5])
        (by rw [hu2_regs, hu1_t4]) hreg2 hmem2
      exact ⟨t, dm144PreSymV.res.steps + 1 + 5, dm144PreSymV.res.cycles + 1 + 5,
        by decide, by decide,
        Steps.of_eq (hstPre.trans (hstB1.trans htSt)) (by simp [dm144B1SymV.res]) (by simp [dm144B1SymV.res]), htRest⟩
    · have heqHi : R / 2 ^ 64 = N / 2 ^ 64 := by omega
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by
        simp only [hu2, SymState.toState_pc, dm144B1SymV.res, E.eval, CmpOp.eval, hu1_t4, hu1_14,
          heqHi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dm144B2V := by
        simpa [dm144B2V, List.take_take, List.drop_take] using CodeAt.sub hcode 15 1 (by decide)
      have hstB2 := symRun_reloc dm144B2SymV dm144IndepB2V hsubB2 u2 hu2pc
        (by simp [Result.obligs, dm144B2SymV.res, Oblig.all])
      set u3 := dm144B2SymV.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u1.getReg r := fun r =>
        (SymState.regsPreserved dm144PresB2AllV u2 _ r (by simp)).trans (hu2_regs r)
      have hreg3 : RegsPreserved divmod144Clob s u3 := fun r hr => (hu3_regs r).trans (hreg1 r hr)
      have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemB2V]; exact hmem2 a
      by_cases hltLo : R % 2 ^ 64 < N % 2 ^ 64
      · have hRN : R < N := by
          have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64); omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_true hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [hu3, SymState.toState_pc, dm144B2SymV.res, E.eval, CmpOp.eval, hu2_regs,
            hu1_t5, hu1_13, hcmp, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨hqe, hre⟩ := hdiv q R hRN hPR
        exact ⟨u3, dm144PreSymV.res.steps + 2, dm144PreSymV.res.cycles + 2, by decide, by decide,
          Steps.of_eq (hstPre.trans (hstB1.trans hstB2)) (by simp [dm144B1SymV.res, dm144B2SymV.res])
            (by simp [dm144B1SymV.res, dm144B2SymV.res]),
          hu3pc, hqe ▸ (by rw [hu3_regs, hu1_t2]), hre ▸ (by rw [hu3_regs, hu1_t5]), hre ▸ (by rw [hu3_regs, hu1_t4]), hreg3, hmem3⟩
      · have hNR : N ≤ R := by
          have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64); omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_false hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [hu3, SymState.toState_pc, dm144B2SymV.res, E.eval, CmpOp.eval, hu2_regs,
            hu1_t5, hu1_13, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hdoSub u3 hNR hu3pc (by rw [hu3_regs, hu1_t2])
          (by rw [hu3_regs, hu1_13]) (by rw [hu3_regs, hu1_14]) (by rw [hu3_regs, hu1_t5])
          (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSymV.res.steps + 2 + 5, dm144PreSymV.res.cycles + 2 + 5,
          by decide, by decide,
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt)))
            (by simp [dm144B1SymV.res, dm144B2SymV.res])
            (by simp [dm144B1SymV.res, dm144B2SymV.res]), htRest⟩

/-! ### Simulation -/

theorem simPre {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {ideal : OracleComp HashSpec α} {P Q : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) (h : ∀ u a c, P u a c → Q u a ((ExecCost.mk k cyc 0 0).add c)) :
    SimRun image s ideal (k + m) Q :=
  (SimRun.steps_then hs hr).conseq le_rfl (by rintro u a c ⟨c', hp, _, rfl⟩ _; exact h u a c' hp)

theorem simPure {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type} {Q : MachineState → α → ExecCost → Prop} (a : α)
    (hs : Steps image s k cyc t) (h : Q t a ⟨k, cyc, 0, 0⟩) : SimRun image s (pure a) k Q :=
  (SimRun.of_steps_val a hs).conseq le_rfl (by rintro u b c ⟨rfl, rfl, rfl⟩ _; exact h)

theorem costMono {c : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (hK : K ≤ K') (hB : B ≤ B') : Cost c K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩
theorem costAdd {c d : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (h' : Cost d K' B') : Cost (c.add d) (K + K') (B + B') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only [Cost, ExecCost.add, Nat.mul_add]
  omega
theorem costSteps (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

/-! ### Addresses -/

theorem ofNat_valid {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_align8 h8 hhi

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this

/-- A node at a numeric address. -/
def NdA (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem ndA_iff (s : MachineState) (a : Nat) (nd : Node) : NodeAt s (BitVec.ofNat 64 a) nd ↔ NdA s a nd := by
  unfold NodeAt NdA
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_add]

/-! ### What the whole run needs, and the stackless frame -/

structure Env (s0 : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) : Prop where
  enc : Encodable p
  ro : RodataAt s0
  sig : SigInMem s0 p
  dig : DigMem s0 gd
  slots : SlotsInMem s0 gd.pos p
  top : TopSlotV s0 authTop
  topOk : authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  dp : ∀ l < 4, DpInMem s0 (dpA l) (htW l) (htV l)
  z78 : s0.getMem (BitVec.ofNat 64 0x1378) = 0#64

abbrev rng : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0)]
abbrev Fr (s0 s : MachineState) : Prop := MemEqOutside rng s0 s

/-- Addresses that the whole run leaves alone (includes `0..48` for `pkSumIn`, DP tables, slots, rodata). -/
def Saf (n : Nat) : Prop :=
  n < 48 ∨ (0x1060 ≤ n ∧ n < 0x1260) ∨ (0x1310 ≤ n ∧ n < 0x1360) ∨
  (0x1378 ≤ n ∧ n < 0x1600) ∨ (0x1780 ≤ n ∧ n < 0x3600) ∨ (0x38d0 ≤ n ∧ n < 0x1000000)

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

theorem Env.get (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (hn : Saf n) :
    s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := by
  apply h
  intro r hr
  have hlt : n < 2 ^ 64 := by unfold Saf at hn; omega
  rw [bv_ofNat_toNat_of_lt hlt]
  unfold Saf at hn
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

theorem Env.node (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (nd : Node) (hn : NodeAt s0 (BitVec.ofNat 64 n) nd)
    (h0 : Saf n) (h1 : Saf (n + 8)) (h2 : Saf (n + 16)) : NdA s n nd := by
  obtain ⟨a, b, c⟩ := (ndA_iff _ _ _).1 hn
  exact ⟨(E.get h _ h0).trans a, (E.get h _ h1).trans b, (E.get h _ h2).trans c⟩

/-- Field `i` of the metadata row of layer `l`. -/
theorem Env.row (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) {l : Nat} (hl : l < 4) (i : Nat) (hi : i < 16) :
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := by
  rw [E.get h _ (by unfold Saf; omega), ← bv_ofNat_add]
  exact (E.ro.meta hl).get hl hi

/-- Memory changes inside one run. -/
theorem Fr.step {s t : MachineState} {rs : List (Nat × Nat)} (h : Fr s0 s) (hm : MemEqOutside rs s t) (hs : ∀ r ∈ rs, ∃ q ∈ rng, q.1 ≤ r.1 ∧ r.2 ≤ q.2) :
    Fr s0 t := fun a ha => (hm a fun r hr => by
      obtain ⟨q, hq, h1, h2⟩ := hs r hr
      have := ha q hq; omega).trans (h a ha)

/-! ### Registers that a layer keeps (stackless) -/

structure LR (l tree lf : Nat) (t : MachineState) : Prop where
  x3 : t.getReg .x3 = 0x1000#64
  x8 : t.getReg .x8 = BitVec.ofNat 64 l
  x9 : t.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l)
  x18 : t.getReg .x18 = BitVec.ofNat 64 tree
  x19 : t.getReg .x19 = BitVec.ofNat 64 lf

theorem LR.keep {l tree lf : Nat} {s t : MachineState} {c : List Reg} (h : LR l tree lf s) (hr : RegsPreserved c s t)
    (hc : ([.x3, .x8, .x9, .x18, .x19] : List Reg).all (fun r => !c.contains r) = true) : LR l tree lf t := by
  have k : ∀ r ∈ ([.x3, .x8, .x9, .x18, .x19] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by decide)).trans h.x3, (k _ (by decide)).trans h.x8, (k _ (by decide)).trans h.x9,
    (k _ (by decide)).trans h.x18, (k _ (by decide)).trans h.x19⟩

theorem nrKeep {a b d : Reg} {nd : Node} {s t : MachineState} {c : List Reg} (h : NodeRegs s a b d nd) (hr : RegsPreserved c s t)
    (hc : ([a, b, d] : List Reg).all (fun r => !c.contains r) = true) : NodeRegs t a b d nd := by
  have k : ∀ r ∈ ([a, b, d] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by simp)).trans h.1, (k _ (by simp)).trans h.2.1, (k _ (by simp)).trans h.2.2⟩

/-- Address of a field of the metadata row, as the code computes it. -/
theorem row_add (l i : Nat) : BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffa70 + 128 * l + i) := bv_ofNat_add _ _

theorem and_one (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  have h := bv_and_mask_eq (BitVec.ofNat 64 n) 1 (by decide)
  rw [show BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 from rfl] at h
  rw [h, BitVec.toNat_ofNat]
  congr 1
  omega

end ShrincsGolfCandidate.S2769.Machine.HtVer
