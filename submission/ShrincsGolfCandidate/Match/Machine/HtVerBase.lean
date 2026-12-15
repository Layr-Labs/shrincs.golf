import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.FtsVerBase
import ShrincsGolfCandidate.Match.Machine.VfWotsDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.VfHash
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.VfFold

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

theorem code_sl (i n : Nat) (h : i + n ≤ 159) : CodeAt verifyImage (pcv i) (sl i n) := by
  have hlen : CODE_ht_verify.length = 159 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by omega)
  simpa only [sl, pcv_eq] using h1

def CODE_divmod_144_nhtxV : List (BitVec 32) := (CODE_ht_verify.drop 24).take 19

theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage (pcv 24) CODE_divmod_144_nhtxV :=
  code_sl 24 19 (by decide)

/-- One straight piece of `ht_verify`. -/
theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 159) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho

/-! ### 19-word `divmod_144_nhtxV` (leaves `Q` in `x7`, `rk_lo` in `x30`, `rk_hi` in `x29`) -/

private def dm144PreV : List (BitVec 32) := CODE_divmod_144_nhtxV.take 16
private def dm144SubV : List (BitVec 32) := (CODE_divmod_144_nhtxV.drop 16).take 3

shrincs_block dm144PreSymV := symRun {} dm144PreV 0x1000#64 24
shrincs_block dm144SubSymV := symRun {} dm144SubV 0x1000#64 8

private theorem dm144IndepPreV : allPcIndep dm144PreV = true := rfl
private theorem dm144IndepSubV : allPcIndep dm144SubV = true := rfl

private theorem dm144PresPreV : regFilePreserved divmod144Clob dm144PreSymV.res.st.regs = true := rfl
private theorem dm144PresSubV : regFilePreserved divmod144Clob dm144SubSymV.res.st.regs = true := rfl
private theorem dm144MemPreV : dm144PreSymV.res.st.mem = [] := rfl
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
    (hcode : CodeAt image base CODE_divmod_144_nhtxV) (s : MachineState) (hpc : s.pc = base)
    (ly : Nat) (w0 w1 w2 : Word)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = w1) (ha2 : s.getReg .x12 = w2)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 19 ∧ cyc ≤ 31 ∧
      Steps image s k cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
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
    simpa [dm144PreV, List.take_take, List.drop_take] using CodeAt.sub hcode 0 16 (by decide)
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
  have hRhi_lt : R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hNhi_lt63 : N / 2 ^ 64 < 2 ^ 63 := by
    have h128 : (2 : Nat) ^ 128 = 2 * (2 ^ 63 * 2 ^ 64) := by norm_num
    have hN63 : N < 2 ^ 63 * 2 ^ 64 := by linarith [h2N, h128]
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hRlo_lt : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hNlo_lt : N % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  let bNat : Nat := if R % 2 ^ 64 < N % 2 ^ 64 then 1 else 0
  have hb_bv : (if (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true then (1#64 : Word) else 0#64) =
      BitVec.ofNat 64 bNat := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt]
    dsimp only [bNat]
    by_cases h : R % 2 ^ 64 < N % 2 ^ 64
    · rw [decide_eq_true h, if_pos rfl, if_pos h]
    · rw [decide_eq_false h, if_neg (by decide), if_neg h]
  have hu1_31 : u1.getReg .x31 = BitVec.ofNat 64 (N / 2 ^ 64 + bNat) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSymV.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo', hR_lo]
    change BitVec.ofNat 64 (N / 2 ^ 64) +
      (if (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true then 1#64 else 0#64) = _
    rw [hb_bv, bv_ofNat_add]
  have hNb_lt : N / 2 ^ 64 + bNat < 2 ^ 64 := by
    have hb1 : bNat ≤ 1 := by dsimp only [bNat]; split_ifs <;> decide
    have h63 : (2 : Nat) ^ 63 + 1 < 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hNhi_lt63) hb1) h63
  have hcmp_iff : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N / 2 ^ 64 + bNat)) = decide (R < N) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNb_lt]
    refine decide_eq_decide.2 ?_
    have hRdm := Nat.div_add_mod R (2 ^ 64)
    have hNdm := Nat.div_add_mod N (2 ^ 64)
    dsimp only [bNat]
    split_ifs with hlt
    · constructor
      · intro h
        have hle : 2 ^ 64 * (R / 2 ^ 64) ≤ 2 ^ 64 * (N / 2 ^ 64) := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ h)
        linarith only [hRdm, hNdm, hlt, hle]
      · intro h; by_contra hge
        have hle : 2 ^ 64 * (N / 2 ^ 64 + 1) ≤ 2 ^ 64 * (R / 2 ^ 64) := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge)
        rw [Nat.mul_add, Nat.mul_one] at hle
        have h0 : 0 ≤ R % 2 ^ 64 := Nat.zero_le _
        linarith only [hRdm, hNdm, hNlo_lt, h, hle, h0]
    · constructor
      · intro h
        have hle : 2 ^ 64 * (R / 2 ^ 64 + 1) ≤ 2 ^ 64 * (N / 2 ^ 64) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by simpa using h))
        rw [Nat.mul_add, Nat.mul_one] at hle
        have h0 : 0 ≤ N % 2 ^ 64 := Nat.zero_le _
        linarith only [hRdm, hNdm, hRlo_lt, hle, h0]
      · intro h; by_contra hge
        have hle : 2 ^ 64 * (N / 2 ^ 64) ≤ 2 ^ 64 * (R / 2 ^ 64) := Nat.mul_le_mul_left _ (Nat.le_of_not_lt (by simpa using hge))
        have hmod : N % 2 ^ 64 ≤ R % 2 ^ 64 := Nat.le_of_not_lt hlt
        linarith only [hRdm, hNdm, hmod, h, hle]
  have hdiv : ∀ (qF RF : Nat), RF < N → qF * N + RF = X → X / N = qF ∧ X % N = RF := by
    intro qF RF hRF hEq
    have h1 : X = N * qF + RF := by linarith
    exact ⟨by rw [h1, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hRF, Nat.add_zero],
           by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hRF]⟩
  by_cases hRN : R < N
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hu1, SymState.toState_pc, dm144PreSymV.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_lo, hR_hi]
      change (if (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N / 2 ^ 64) +
          (if (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true then 1#64 else 0#64)) = true
        then 4172#64 else 4160#64) + (base - 4096#64) = _
      rw [hb_bv, bv_ofNat_add, hcmp_iff, decide_eq_true hRN, if_pos rfl]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨hqe, hre⟩ := hdiv q R hRN hPR
    exact ⟨u1, dm144PreSymV.res.steps, dm144PreSymV.res.cycles, by decide, by decide, hstPre, hu1pc,
      hqe ▸ hu1_t2, hre ▸ hu1_t5, hre ▸ hu1_t4, hreg1, hmem1⟩
  · have hNR : N ≤ R := by omega
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [hu1, SymState.toState_pc, dm144PreSymV.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_lo, hR_hi]
      change (if (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N / 2 ^ 64) +
          (if (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true then 1#64 else 0#64)) = true
        then 4172#64 else 4160#64) + (base - 4096#64) = _
      rw [hb_bv, bv_ofNat_add, hcmp_iff, decide_eq_false hRN, if_neg (by decide)]
      exact bv_reloc_eq base _ _ rfl
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dm144SubV := by
      simpa [dm144SubV, List.take_take, List.drop_take] using CodeAt.sub hcode 16 3 (by decide)
    have hstS := symRun_reloc dm144SubSymV dm144IndepSubV hsubS u1 hu1pc
      (by simp [Result.obligs, dm144SubSymV.res, Oblig.all])
    set uS := dm144SubSymV.res.st.toState u1 _ with huS
    have huSpc : uS.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [huS, SymState.toState_pc, dm144SubSymV.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved divmod144Clob u1 uS := SymState.regsPreserved dm144PresSubV u1 _
    have hmemS : ∀ a, uS.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemSubV]; exact hmem1 a
    have hRN_lt : R - N < 2 ^ 128 := by omega
    obtain ⟨hsLo, hsHi⟩ := sub128_eqH (X := R) (P := N) (R := R - N) (by omega) hRN_lt
    have hRmod64 : (R / 2 ^ 64) % 2 ^ 64 = R / 2 ^ 64 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    have hNmod64 : (N / 2 ^ 64) % 2 ^ 64 = N / 2 ^ 64 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    rw [hRmod64, hNmod64] at hsHi
    obtain ⟨hqe, hre⟩ := hdiv (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) := (hreg1 .x13 (by decide)).trans ha3
    refine ⟨uS, dm144PreSymV.res.steps + 3, dm144PreSymV.res.cycles + 3, by decide, by decide,
      Steps.of_eq (hstPre.trans hstS) rfl rfl, huSpc, ?_, ?_, ?_,
      hreg1.trans hregS (fun _ h => h) (fun _ h => h), hmemS⟩
    · rw [hqe]; simp only [huS, SymState.toState_getReg, dm144SubSymV.res, RegFile.get, E.eval, BinOp.eval, hu1_t2]; exact bv_ofNat_add q 1
    · rw [hre]; simp only [huS, SymState.toState_getReg, dm144SubSymV.res, RegFile.get, E.eval, BinOp.eval, hu1_t5, hu1_13]; exact hsLo
    · rw [hre]; simp only [huS, SymState.toState_getReg, dm144SubSymV.res, RegFile.get, E.eval, BinOp.eval, hu1_t4, hu1_31]
      rw [← hsHi, ← bv_ofNat_add, ← hb_bv, sub_add_eq_sub_sub]; rfl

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
  ro : VfRodataAt s0
  sig : SigInMemV s0 p
  dig : DigMem s0 gd
  slots : SlotsInMem s0 gd.pos p
  top : TopSlotV s0 authTop
  topOk : authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  dp : ∀ l < 4, DpInMem s0 (dpA l) (htW l) (htV l)

abbrev rng : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0)]
abbrev Fr (s0 s : MachineState) : Prop := MemEqOutside rng s0 s

/-- Addresses that the whole run leaves alone (includes `0..48` for `pkSumIn`, DP tables, slots, rodata). -/
def Saf (n : Nat) : Prop :=
  n < 48 ∨ (0x1060 ≤ n ∧ n < 0x1260) ∨ (0x1310 ≤ n ∧ n < 0x1360) ∨
  (0x1380 ≤ n ∧ n < 0x1600) ∨ (0x1780 ≤ n ∧ n < 0x3600) ∨ (0x38d0 ≤ n ∧ n < 0x1000000)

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
