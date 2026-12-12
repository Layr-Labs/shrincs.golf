import ShrincsGolfCandidate.Match.Machine.HtVerDbl

/-! # `ht_verify`: counter hash, digits and lowest path node of one layer -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b16a := symRun { noAlias := true } (sl 2 10) (pcv 2) 60
shrincs_block b16b := symRun { noAlias := true } (sl 12 10) (pcv 12) 60
shrincs_block bHmm := symRun { noAlias := true } (CODE_hash_merge_m.take 12) VF_PC_hash_merge_m 30
shrincs_block b65 := symRun { noAlias := true } (sl 22 6) (pcv 22) 60
shrincs_block b72 := symRun { noAlias := true } (sl 52 2) (pcv 52) 60
shrincs_block b74 := symRun { noAlias := true } (sl 54 13) (pcv 54) 60
shrincs_block b91 := symRun { noAlias := true } (sl 70 4) (pcv 70) 60

/-! ### Inline 23-word `divmod_144_nhtx` (quotient stays in `t2 = x7`) -/

private def dm144VCode : List (BitVec 32) := CODE_divmod_144_nhtx.take 21 ++ (CODE_divmod_144_nhtx.drop 22).take 2
private def dm144VPre  : List (BitVec 32) := CODE_divmod_144_nhtx.take 14
private def dm144VB1   : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 14).take 1
private def dm144VB2   : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 15).take 1
private def dm144VSub  : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 16).take 5
private def dm144VDone : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 22).take 2
shrincs_block dm144VDoneSym := symRun {} dm144VDone 0x1000#64 6

private theorem codeAt_VF_divmod_144_v2 : CodeAt verifyImage VF_PC_divmod_144_nhtx dm144VCode := by
  have h := CodeAt.sub codeAt_VF_ht_verify 28 23 (by decide)
  rw [show (CODE_ht_verify.drop 28).take 23 = dm144VCode by decide +kernel] at h
  exact h

private theorem dm144V_mulhu (a b : Word) : (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))

private theorem dm144V_sub128 {X P R : Nat} (hPR : P + R = X) (hR : R < 2 ^ 128) :
    let w0 := BitVec.ofNat 64 (X % 2 ^ 64)
    let w1 := BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64)
    let p0 := BitVec.ofNat 64 (P % 2 ^ 64)
    let p1 := BitVec.ofNat 64 ((P / 2 ^ 64) % 2 ^ 64)
    let b  : Word := if w0.ult p0 = true then 1 else 0
    w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) ∧
    w1 - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
  intro w0 w1 p0 p1 b
  have hXlo : X % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 := by rw [← hPR, Nat.add_mod]
  have hXhi : (X / 2 ^ 64) % 2 ^ 64 = ((P / 2 ^ 64) % 2 ^ 64 + R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) % 2 ^ 64 := by
    have hP := (Nat.div_add_mod P (2 ^ 64)).symm; have hR' := (Nat.div_add_mod R (2 ^ 64)).symm
    have hsum : X = 2 ^ 64 * (P / 2 ^ 64 + R / 2 ^ 64) + (P % 2 ^ 64 + R % 2 ^ 64) := by rw [← hPR]; linarith
    rw [hsum, Nat.mul_add_div (by positivity : 0 < 2 ^ 64),
      show P / 2 ^ 64 + R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 = P / 2 ^ 64 + (R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) by ring,
      Nat.add_mod, Nat.add_mod ((P / 2 ^ 64) % 2 ^ 64)]; simp [Nat.mod_mod, Nat.add_assoc]
  have hw0 : w0.toNat = X % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hw1 : w1.toNat = (X / 2 ^ 64) % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hp0 : p0.toNat = P % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hp1 : p1.toNat = (P / 2 ^ 64) % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hRhi : R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hPlt : P % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hRlt : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hlo : w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hw0, hp0, bv_ofNat_toNat_of_lt hRlt, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc, show 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) = R % 2 ^ 64 + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hRlt]
    · have hsub : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        conv_lhs => rw [show P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) = R % 2 ^ 64 by omega, Nat.mod_eq_of_lt hRlt]
  have hb_eq : b.toNat = (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 := by
    simp only [b, BitVec.ult, hw0, hp0, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, decide_eq_false (by omega)]; rfl
    · have hdiv1 : (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 = 1 := by
        rw [show P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 1 * 2 ^ 64 by omega, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        conv_lhs => rw [show P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1, decide_eq_true (by omega)]; rfl
  refine ⟨hlo, ?_⟩
  apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt hRhi]
  have hw1_eq : w1 = p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b := by
    apply BitVec.eq_of_toNat_eq; rw [hw1, hXhi, BitVec.toNat_add, BitVec.toNat_add, hp1, bv_ofNat_toNat_of_lt hRhi, hb_eq, Nat.mod_add_mod]
  rw [hw1_eq, show p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) by bv_omega, bv_ofNat_toNat_of_lt hRhi]

private theorem divmod144_specV (s : MachineState) (hpc : s.pc = VF_PC_divmod_144_nhtx)
    (ly : Nat) (w0 w1 w2 : Word)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = w1) (ha2 : s.getReg .x12 = w2)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 24 ∧ cyc ≤ 36 ∧ Steps verifyImage s k cyc t ∧
      t.pc = pcv 52 ∧
      t.getReg .x7 = BitVec.ofNat 64 (X / N) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
      RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro X N
  have hcode := codeAt_VF_divmod_144_v2
  set base := VF_PC_divmod_144_nhtx
  have hXlt : X < 2 ^ 144 := by
    have h0 := w0.isLt; have h1 := w1.isLt; have h2 : w2.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have h144 : (2 : Nat) ^ 144 = 2 ^ 16 * 2 ^ 128 := by rw [← pow_add]
    have hlo128 : w0.toNat + w1.toNat * 2 ^ 64 < 2 ^ 128 := by have := Nat.mul_le_mul_right (2 ^ 64) h1; linarith [h0, h128]
    have := Nat.mul_le_mul_right (2 ^ 128) h2; dsimp only [X]; linarith [hlo128, h144]
  obtain ⟨hqlo, hqhi, hqlt, h2N⟩ := barrett144_bounds ly X hXlt
  set M := htBarrettM ly; set q := ((X / 2 ^ 111) * M) / 2 ^ 64; set R := X - q * N
  have hNpos : 0 < N := nHtx_pos ly; have hN128 : N < 2 ^ 128 := by omega
  have hRlt : R < 2 * N := by rw [show (q + 2) * N = q * N + 2 * N by ring] at hqhi; dsimp only [R]; omega
  have hR128 : R < 2 ^ 128 := lt_trans hRlt h2N
  have ht0_eq : (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)).toNat = X / 2 ^ 111 := by
    have hpart1 : ((w2 <<< 48) >>> 31).toNat = (w2.toNat % 2 ^ 16) * 2 ^ 17 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 by rw [← pow_add], Nat.mul_mod_mul_right,
        show (2 : Nat) ^ 48 = 2 ^ 17 * 2 ^ 31 by rw [← pow_add], ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have hpart2 : (w1 >>> 47).toNat = w1.toNat / 2 ^ 47 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpart2_lt : w1.toNat / 2 ^ 47 < 2 ^ 17 := Nat.div_lt_of_lt_mul (by have := w1.isLt; omega)
    rw [BitVec.toNat_or, hpart1, hpart2, Nat.or_comm,
      show (w1.toNat / 2 ^ 47) ||| ((w2.toNat % 2 ^ 16) * 2 ^ 17) = w1.toNat / 2 ^ 47 + (w2.toNat % 2 ^ 16) * 2 ^ 17 by
        simpa only [Nat.shiftLeft_eq] using nat_lor_eq_add_of_shift (b := w2.toNat % 2 ^ 16) hpart2_lt]
    have h111 : (2 : Nat) ^ 111 = 2 ^ 64 * 2 ^ 47 := by rw [← pow_add]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 17 * 2 ^ 111 := by rw [← pow_add]
    have hXsplit : X = (w0.toNat + w1.toNat * 2 ^ 64) + (w2.toNat % 2 ^ 16) * 2 ^ 17 * 2 ^ 111 := by simp only [X]; rw [h128]; ring
    rw [hXsplit, Nat.add_mul_div_right _ _ (by positivity), h111, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add]
  have hM_lt : M < 2 ^ 64 := htBarrettM_lt ly
  have hq_bv : rv64_mulhu (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)) (BitVec.ofNat 64 M) = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; rw [dm144V_mulhu, ht0_eq, bv_ofNat_toNat_of_lt hM_lt, bv_ofNat_toNat_of_lt (by omega : q < 2 ^ 64)]
  have hN_lo : (BitVec.ofNat 64 (N % 2 ^ 64)).toNat = N % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hN_hi : (BitVec.ofNat 64 (N / 2 ^ 64)).toNat = N / 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
  have hP_lo : BitVec.ofNat 64 q * BitVec.ofNat 64 (N % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), hN_lo, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hP_hi : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N % 2 ^ 64)) + BitVec.ofNat 64 q * BitVec.ofNat 64 (N / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, dm144V_mulhu, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), hN_lo, hN_hi, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have hqN : q * N = q * (N % 2 ^ 64) + (q * (N / 2 ^ 64)) * 2 ^ 64 := by
      have hNsp : N = N % 2 ^ 64 + (N / 2 ^ 64) * 2 ^ 64 := by linarith [Nat.div_add_mod N (2 ^ 64)]
      conv_lhs => rw [hNsp]
      ring
    rw [hqN, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hXlo : BitVec.ofNat 64 (X % 2 ^ 64) = w0 := by
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by simp only [X]; rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← pow_add]]; ring
    rw [hX1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w0.isLt]
  have hXhi : BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64) = w1 := by
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by simp only [X]; rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← pow_add]]; ring
    rw [hX1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w1.isLt]
  have hPR : q * N + R = X := Nat.add_sub_of_le hqlo
  obtain ⟨hR_lo, hR_hi⟩ := dm144V_sub128 hPR hR128
  rw [hXlo] at hR_lo hR_hi; rw [hXhi] at hR_hi
  have hsubPre : CodeAt verifyImage base dm144VPre := by
    have h := CodeAt.sub hcode 0 14 (by decide); rwa [BitVec.add_zero, show (dm144VCode.drop 0).take 14 = dm144VPre by decide] at h
  have hstPre := symRun_reloc dm144PreSym (by decide) hsubPre s hpc (by simp [Result.obligs, dm144PreSym.res, Oblig.all])
  set u1 := dm144PreSym.res.st.toState s (dm144PreSym.res.pc.eval s + (base - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved divmod144Clob s u1 := SymState.regsPreserved rfl s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_t2 : u1.getReg .x7 = BitVec.ofNat 64 q := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval, ha1, ha2, ha5,
      show (48#64 : Word).toNat % 64 = 48 from rfl, show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl]; exact hq_bv
  have hP_lo' : BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := hP_lo
  have hP_hi' : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) + BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := hP_hi
  have hu1_t5 : u1.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, ha2, ha3, ha5,
      show (48#64 : Word).toNat % 64 = 48 from rfl, show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl, hq_bv, hP_lo']; exact hR_lo
  have hu1_t4 : u1.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, ha2, ha3, ha4, ha5,
      show (48#64 : Word).toNat % 64 = 48 from rfl, show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl, hq_bv, hP_lo', hP_hi']; exact hR_hi
  have hfin : ∀ (u : MachineState) (qF RF : Nat), RF < N → qF * N + RF = X → u.pc = base + BitVec.ofNat 64 (4 * 21) →
      u.getReg .x7 = BitVec.ofNat 64 qF → u.getReg .x30 = BitVec.ofNat 64 (RF % 2 ^ 64) → u.getReg .x29 = BitVec.ofNat 64 (RF / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps verifyImage u 2 2 t ∧ t.pc = pcv 52 ∧
        t.getReg .x7 = BitVec.ofNat 64 (X / N) ∧ t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u qF RF hRF hEq hupc h7 h30 h29 hregU hmemU
    have hdivmod : X / N = qF ∧ X % N = RF := by
      have h1 : X = N * qF + RF := by linarith
      exact ⟨by rw [h1, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hRF, Nat.add_zero], by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hRF]⟩
    have hsubD : CodeAt verifyImage (base + BitVec.ofNat 64 (4 * 21)) dm144VDone := by
      have h := CodeAt.sub hcode 21 2 (by decide); rwa [show (dm144VCode.drop 21).take 2 = dm144VDone by decide] at h
    have hstD := symRun_reloc dm144VDoneSym (by decide) hsubD u hupc (by simp [Result.obligs, dm144VDoneSym.res, Oblig.all])
    set uD := dm144VDoneSym.res.st.toState u _ with huD
    have huDpc : uD.pc = pcv 52 := by simp only [huD, SymState.toState_pc, dm144VDoneSym.res, E.eval]; decide
    have hregD : RegsPreserved divmod144Clob u uD := SymState.regsPreserved rfl u _
    refine ⟨uD, Steps.of_eq hstD rfl rfl, huDpc, ?_, ?_, ?_, hregU.trans hregD (fun _ h => h) (fun _ h => h), fun a => by rw [SymState.memEq_of_nil rfl]; exact hmemU a⟩
    · rw [hdivmod.1]; simp [huD, dm144VDoneSym.res, RegFile.get, E.eval, h7]
    · rw [hdivmod.2]; simp [huD, dm144VDoneSym.res, RegFile.get, E.eval, h30]
    · rw [hdivmod.2]; simp [huD, dm144VDoneSym.res, RegFile.get, E.eval, h29]
  have hdoSub : ∀ (u : MachineState), N ≤ R → u.pc = base + BitVec.ofNat 64 (4 * 16) →
      u.getReg .x7 = BitVec.ofNat 64 q → u.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) → u.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) →
      u.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) → u.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps verifyImage u 7 7 t ∧ t.pc = pcv 52 ∧
        t.getReg .x7 = BitVec.ofNat 64 (X / N) ∧ t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u hNR hupc h7 h13 h14 h30 h29 hregU hmemU
    have hsubS : CodeAt verifyImage (base + BitVec.ofNat 64 (4 * 16)) dm144VSub := by
      have h := CodeAt.sub hcode 16 5 (by decide); rwa [show (dm144VCode.drop 16).take 5 = dm144VSub by decide] at h
    have hstS := symRun_reloc dm144SubSym (by decide) hsubS u hupc (by simp [Result.obligs, dm144SubSym.res, Oblig.all])
    set uS := dm144SubSym.res.st.toState u _ with huS
    have huSpc : uS.pc = base + BitVec.ofNat 64 (4 * 21) := by simp only [huS, SymState.toState_pc, dm144SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved divmod144Clob u uS := SymState.regsPreserved rfl u _
    have hmemS : ∀ a, uS.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl]; exact hmemU a
    obtain ⟨hsLo, hsHi⟩ := dm144V_sub128 (X := R) (P := N) (R := R - N) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add])), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))] at hsHi
    obtain ⟨t, htSt, htRest⟩ := hfin uS (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega) huSpc
      (by simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h7]; exact bv_ofNat_add q 1)
      (by simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h30, h13]; exact hsLo)
      (by simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h29, h30, h13, h14]; exact hsHi)
      (hregU.trans hregS (fun _ h => h) (fun _ h => h)) hmemS
    exact ⟨t, Steps.of_eq (hstS.trans htSt) rfl rfl, htRest⟩
  have hRhi_lt : R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hNhi_lt : N / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hRlo_lt : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hNlo_lt : N % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  by_cases hltHi : R / 2 ^ 64 < N / 2 ^ 64
  · have hRN : R < N := by have := Nat.mul_le_mul_left (2 ^ 64) hltHi; have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64); linarith [hRlo_lt, hNlo_lt]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 21) := by
      have hcmp : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) = true := by rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt, decide_eq_true hltHi]
      simp only [hu1, SymState.toState_pc, dm144PreSym.res, E.eval, BinOp.eval, CmpOp.eval, ha0, ha1, ha2, ha3, ha4, ha5,
        show (48#64 : Word).toNat % 64 = 48 from rfl, show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl, hq_bv, hP_lo', hP_hi', hR_hi, hcmp, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, htSt, htRest⟩ := hfin u1 q R hRN hPR hu1pc hu1_t2 hu1_t5 hu1_t4 hreg1 hmem1
    exact ⟨t, dm144PreSym.res.steps + 2, dm144PreSym.res.cycles + 2, by simp [dm144PreSym.res], by simp [dm144PreSym.res], hstPre.trans htSt, htRest⟩
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      have hcmp : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) = false := by rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt, decide_eq_false hltHi]
      simp only [hu1, SymState.toState_pc, dm144PreSym.res, E.eval, BinOp.eval, CmpOp.eval, ha0, ha1, ha2, ha3, ha4, ha5,
        show (48#64 : Word).toNat % 64 = 48 from rfl, show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl, hq_bv, hP_lo', hP_hi', hR_hi, hcmp, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubB1 : CodeAt verifyImage (base + BitVec.ofNat 64 (4 * 14)) dm144VB1 := by
      have h := CodeAt.sub hcode 14 1 (by decide); rwa [show (dm144VCode.drop 14).take 1 = dm144VB1 by decide] at h
    have hstB1 := symRun_reloc dm144B1Sym (by decide) hsubB1 u1 hu1pc (by simp [Result.obligs, dm144B1Sym.res, Oblig.all])
    set u2 := dm144B1Sym.res.st.toState u1 _ with hu2
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) := by rw [hreg1 .x13 (by decide), ha3]
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) := by rw [hreg1 .x14 (by decide), ha4]
    have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u1 _ r (by simp)
    have hreg2 : RegsPreserved divmod144Clob s u2 := fun r hr => (hu2_regs r).trans (hreg1 r hr)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl]; exact hmem1 a
    by_cases hneHi : R / 2 ^ 64 ≠ N / 2 ^ 64
    · have hNR : N ≤ R := by have := Nat.mul_le_mul_left (2 ^ 64) (show N / 2 ^ 64 + 1 ≤ R / 2 ^ 64 by omega); have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64); omega
      have hneBv : BitVec.ofNat 64 (R / 2 ^ 64) ≠ BitVec.ofNat 64 (N / 2 ^ 64) := fun h => hneHi (by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt] at this)
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 16) := by simp only [hu2, SymState.toState_pc, dm144B1Sym.res, E.eval, CmpOp.eval, hu1_t4, hu1_14, bne_iff_ne, if_pos hneBv]; exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, htSt, htRest⟩ := hdoSub u2 hNR hu2pc (by rw [hu2_regs, hu1_t2]) (by rw [hu2_regs, hu1_13]) (by rw [hu2_regs, hu1_14]) (by rw [hu2_regs, hu1_t5]) (by rw [hu2_regs, hu1_t4]) hreg2 hmem2
      exact ⟨t, dm144PreSym.res.steps + 1 + 7, dm144PreSym.res.cycles + 1 + 7, by simp [dm144PreSym.res], by simp [dm144PreSym.res],
        Steps.of_eq (hstPre.trans (hstB1.trans htSt)) (by simp [dm144B1Sym.res]) (by simp [dm144B1Sym.res]), htRest⟩
    · have heqHi : R / 2 ^ 64 = N / 2 ^ 64 := by omega
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by simp only [hu2, SymState.toState_pc, dm144B1Sym.res, E.eval, CmpOp.eval, hu1_t4, hu1_14, heqHi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      have hsubB2 : CodeAt verifyImage (base + BitVec.ofNat 64 (4 * 15)) dm144VB2 := by
        have h := CodeAt.sub hcode 15 1 (by decide); rwa [show (dm144VCode.drop 15).take 1 = dm144VB2 by decide] at h
      have hstB2 := symRun_reloc dm144B2Sym (by decide) hsubB2 u2 hu2pc (by simp [Result.obligs, dm144B2Sym.res, Oblig.all])
      set u3 := dm144B2Sym.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u1.getReg r := fun r => (SymState.regsPreserved (clob := []) rfl u2 _ r (by simp)).trans (hu2_regs r)
      have hreg3 : RegsPreserved divmod144Clob s u3 := fun r hr => (hu3_regs r).trans (hreg1 r hr)
      have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl]; exact hmem2 a
      by_cases hltLo : R % 2 ^ 64 < N % 2 ^ 64
      · have hRN : R < N := by have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64); omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true := by rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_true hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 21) := by simp only [hu3, SymState.toState_pc, dm144B2Sym.res, E.eval, CmpOp.eval, hu2_regs, hu1_t5, hu1_13, hcmp, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hfin u3 q R hRN hPR hu3pc (by rw [hu3_regs, hu1_t2]) (by rw [hu3_regs, hu1_t5]) (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSym.res.steps + 2 + 2, dm144PreSym.res.cycles + 2 + 2, by simp [dm144PreSym.res], by simp [dm144PreSym.res],
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt))) (by simp [dm144B1Sym.res, dm144B2Sym.res]) (by simp [dm144B1Sym.res, dm144B2Sym.res]), htRest⟩
      · have hNR : N ≤ R := by have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64); omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = false := by rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_false hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 16) := by simp only [hu3, SymState.toState_pc, dm144B2Sym.res, E.eval, CmpOp.eval, hu2_regs, hu1_t5, hu1_13, hcmp, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hdoSub u3 hNR hu3pc (by rw [hu3_regs, hu1_t2]) (by rw [hu3_regs, hu1_13]) (by rw [hu3_regs, hu1_14]) (by rw [hu3_regs, hu1_t5]) (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSym.res.steps + 2 + 7, dm144PreSym.res.cycles + 2 + 7, by simp [dm144PreSym.res], by simp [dm144PreSym.res],
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt))) (by simp [dm144B1Sym.res, dm144B2Sym.res]) (by simp [dm144B1Sym.res, dm144B2Sym.res]), htRest⟩

/-! ### Numbers -/

theorem hdr_wots (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24) :
    ((((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit a) <<< 48)) |||
        (BitVec.ofNat 64 (nodeHiBit b) <<< 49)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) 4#64]
  have h1 := nodeHiBit_lt2 a
  have h2 := nodeHiBit_lt2 b
  rw [bv_or_shift_eq_add (a := 4) (by decide) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

theorem tree_shr (q : HTPos) (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 q.nat >>> ((BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64) = BitVec.ofNat 64 (htTree l q.nat) := by
  have h := posNat_lt q
  rw [show (BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64 = htBitOffset l + htHeight l by interval_cases l <;> decide,
    bv_shr_ofNat_eq _ _ (by omega)]
  rfl

theorem hWotsX_words (a : BitVec 256) : hWotsX a = (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 64).toNat * 2 ^ 64 + (a.extractLsb' 128 64).toNat % 2 ^ 16 * 2 ^ 128 := by
  simp only [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem small_consts : ∀ l < 4, K_HIT_144 * htCarryT l < 2 ^ 64 ∧ htCarryT l < 2 ^ 64 ∧ 0 < htCarryT l ∧ htMaxCtr l ≤ 2 ^ 24 ∧
    htAuth0HiRadix l * 2 ^ 104 * htCarryT l ≤ 2 ^ 128 ∧ 2 ^ 80 ≤ N_HTX l := by decide +kernel

theorem carried_fit {l rem c : Nat} (hl : l < 4) (hr : rem < htAuth0HiRadix l * 2 ^ 104) (hc : c < htCarryT l) : rem * htCarryT l + c < 2 ^ 128 := by
  obtain ⟨_, _, _, _, h, _⟩ := small_consts l hl
  have h1 : (rem + 1) * htCarryT l ≤ htAuth0HiRadix l * 2 ^ 104 * htCarryT l := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul] at h1
  omega

/-! ### The counter hash -/

abbrev headClob : List Reg := callerClob ++ [.x9, .x18, .x19]

/-- Counter of layer `l`, as in `verifyLayerM`. -/
def ctrAt (sg : ParsedSig) (l : Nat) : Nat := if h : l < 4 then sg.ctr ⟨l, h⟩ else 0

theorem sp_word (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

theorem hdr_wots0_hi (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24)
    (ha : nodeHiBit a = 0) (hb : nodeHiBit b = 0) :
    ((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have h := hdr_wots l lf ctr a b hl hlf hc
  rw [ha, hb] at h ⊢
  simpa using h

private theorem head_hmm (u : MachineState) (hpc : u.pc = VF_PC_hash_merge_m) (h3 : u.getReg .x3 = 0x1000#64)
    (w0v w1v w2v w3v w4v w5v : Word) (h10 : u.getReg .x10 = w0v) (h11 : u.getReg .x11 = w1v) (h12 : u.getReg .x12 = w2v)
    (h13 : u.getReg .x13 = w3v) (h14 : u.getReg .x14 = 0#64) (h15 : u.getReg .x15 = w4v) (h16 : u.getReg .x16 = w5v) (h17 : u.getReg .x17 = 0#64) :
    ∃ v, Steps verifyImage u 12 12 v ∧ v.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧
      RegsPreserved [.x7] u v ∧ MemEqOutside [(0x1000, 0x1060)] u v ∧
      (∀ j < 8, v.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
        (fun j => match j with
          | 0 => w0v | 1 => w1v | 2 => w2v | 3 => w3v | 4 => w4v | 5 => w5v | _ => 0#64) j) := by
  have sHmm := symRun_sound bHmm (by have h := CodeAt.sub codeAt_VF_hash_merge_m 0 12 (by decide); rwa [show VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 0) = VF_PC_hash_merge_m from BitVec.add_zero _] at h) u hpc (by
    simp only [Result.obligs, bHmm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3]; decide)
  have rHmm : RegsPreserved [.x7] u (bHmm.res.toState u) := SymState.regsPreserved rfl u _
  have mHmm : MemEqOutside [(0x1000, 0x1060)] u (bHmm.res.toState u) := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    apply memEval_eq_of_ne
    simp only [bHmm.res, List.forall_mem_cons, Addr.eval, E.eval, h3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have pHmm : (bHmm.res.toState u).pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := rfl
  have w0 : (bHmm.res.toState u).getMem 4096#64 = w0v := by
    simp only [Result.toState, SymState.toState_getMem, bHmm.res, memEval, Addr.eval, E.eval, BinOp.eval, h3, h10, h14, h17]
    simp
  have wm : (bHmm.res.toState u).getMem 4104#64 = w1v ∧ (bHmm.res.toState u).getMem 4112#64 = w2v ∧
      (bHmm.res.toState u).getMem 4120#64 = w3v ∧ (bHmm.res.toState u).getMem 4128#64 = w4v ∧ (bHmm.res.toState u).getMem 4136#64 = w5v ∧
      (bHmm.res.toState u).getMem 4144#64 = 0#64 ∧ (bHmm.res.toState u).getMem 4152#64 = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Result.toState, SymState.toState_getMem, bHmm.res, memEval, Addr.eval, E.eval, h3, h11, h12, h13, h15, h16]
  refine ⟨bHmm.res.toState u, sHmm, pHmm, rHmm, mHmm, fun j hj => ?_⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wm
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [w0, w1, w2, w3, w4, w5, w6, w7]

theorem head_hash (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 2)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l)
    (h1 : NodeRegs s .x12 .x13 .x14 msg.1) (h2 : NodeRegs s .x15 .x16 .x17 msg.2) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 38 (fun t a c =>
      t.pc = pcv 22 ∧ HoutAt t a ∧ LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 37 1) := by
  have hsp := V.spn_spec
  have hctr : ctrAt p l < 2 ^ 24 := by
    unfold ctrAt; rw [dif_pos hl]; exact lt_of_lt_of_le (V.enc.1 ⟨l, hl⟩) (small_consts l hl).2.2.2.1
  obtain ⟨_, _, _, _, _, hN, _⟩ := htL_le l hl
  have hlf : gd.pos.leafAt l < 1024 := by
    have : gd.pos.leafAt l < htN l := by
      interval_cases l
      exacts [gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt]
    omega
  have k7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have k8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have k12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have k24 : (24#64 : Word).toNat % 64 = 24 := rfl
  have a0 : 16775792#64 + BitVec.ofNat 64 l <<< 7 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by interval_cases l <;> rfl
  have a2 : BitVec.ofNat 64 (0xfffa70 + 128 * l) + 16#64 = BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * 2) := by interval_cases l <;> rfl
  have aL : 0x1000#64 + BitVec.ofNat 64 l <<< 3 + 232#64 = BitVec.ofNat 64 (0x10e8 + 8 * l) := by interval_cases l <;> rfl
  have aC : 0x1000#64 + BitVec.ofNat 64 l <<< 3 + 112#64 = BitVec.ofNat 64 (0x1070 + 8 * l) := by interval_cases l <;> rfl
  have a4 : (0x1000000#64 : Word) + 18446744073709550192#64 = 16775792#64 := rfl
  have aP : (0x1000#64 : Word) + 224#64 = 4320#64 := rfl
  have g0 := V.row hF hl 0 (by decide)
  have g2 := V.row hF hl 2 (by decide)
  have gP : s.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := (V.get hF 0x10e0 (by unfold Saf; omega)).trans V.dig.pos
  have gL : s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.dig.leaf l hl]
    exact congrArg _ (by interval_cases l <;> rfl)
  have gC : s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (ctrAt p l) := by
    rw [V.get hF _ (by unfold Saf; omega)]
    unfold ctrAt; rw [dif_pos hl, ← V.sig.ctr ⟨l, hl⟩]
    exact congrArg _ (bv_ofNat_add 0x1070 (8 * l)).symm
  have vv : ∀ n, n % 8 = 0 → n + 8 ≤ 0x1000000 → accessValid (BitVec.ofNat 64 n) 8 = true := fun n => ofNat_valid
  have n1 : s.getReg .x12 = nodeLo0 msg.1 := h1.1
  have n2 : s.getReg .x13 = nodeLo1 msg.1 := h1.2.1
  have n3 : s.getReg .x14 = 0#64 := by rw [h1.2.2, hhi1]
  have n4 : s.getReg .x15 = nodeLo0 msg.2 := h2.1
  have n5 : s.getReg .x16 = nodeLo1 msg.2 := h2.2.1
  have n6 : s.getReg .x17 = 0#64 := by rw [h2.2.2, hhi2]
  have s1a := stp b16a (by decide) s hpc (by
    simp only [Result.obligs, b16a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, hx4, hx8, k7, k3, a4, aP, a0, a2, BitVec.add_zero]
    exact ⟨vv _ (by omega) (by omega), vv _ (by omega) (by omega), by decide⟩)
  have r1a : RegsPreserved headClob s (b16a.res.toState s) := SymState.regsPreserved rfl s _
  have m1a : ∀ a, (b16a.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have t9 : (b16a.res.toState s).getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx4, hx8, k7, a4, a0]
  have t18 : (b16a.res.toState s).getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    rw [← tree_shr gd.pos l hl]
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, hx8, k7, a4, aP, a0, a2, gP, g2]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l)) = BitVec.ofNat 64 (htHeight l) from g0]
    rfl
  have t5 : (b16a.res.toState s).getReg .x5 = 0x1000#64 + BitVec.ofNat 64 l <<< 3 := by
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx3, hx8, k3]
  have t2 : (b16a.res.toState s).getReg .x2 = BitVec.ofNat 64 (spn s0) := (r1a .x2 (by decide)).trans hx2
  have t3 : (b16a.res.toState s).getReg .x3 = 0x1000#64 := (r1a .x3 (by decide)).trans hx3
  have t8 : (b16a.res.toState s).getReg .x8 = BitVec.ofNat 64 l := (r1a .x8 (by decide)).trans hx8
  have t12 : (b16a.res.toState s).getReg .x12 = nodeLo0 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n1)
  have t13 : (b16a.res.toState s).getReg .x13 = nodeLo1 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n2)
  have t14 : (b16a.res.toState s).getReg .x14 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n3)
  have t15 : (b16a.res.toState s).getReg .x15 = nodeLo0 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n4)
  have t16 : (b16a.res.toState s).getReg .x16 = nodeLo1 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n5)
  have t17 : (b16a.res.toState s).getReg .x17 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n6)
  have tp : (b16a.res.toState s).pc = pcv 12 := rfl
  generalize b16a.res.toState s = s' at *
  have s1b := stp b16b (by decide) s' tp (by
    simp only [Result.obligs, b16b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t5, aL, aC]
    exact ⟨vv _ (by omega) (by omega), vv _ (by omega) (by omega)⟩)
  have r1b : RegsPreserved headClob s' (b16b.res.toState s') := SymState.regsPreserved rfl s' _
  have m1b : ∀ a, (b16b.res.toState s').getMem a = s'.getMem a := SymState.memEq_of_nil rfl s' _
  have s1 := s1a.trans s1b
  have r1 : RegsPreserved headClob s (b16b.res.toState s') := r1a.trans r1b (fun _ h => h) (fun _ h => h)
  have m1 : ∀ a, (b16b.res.toState s').getMem a = s.getMem a := fun a => (m1b a).trans (m1a a)
  have u9 : (b16b.res.toState s').getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t9
  have u18 : (b16b.res.toState s').getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t18
  have u19 : (b16b.res.toState s').getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, BinOp.eval, t5, aL, m1a, gL]
  have u10a : (b16b.res.toState s').getReg .x10 = ((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 (gd.pos.leafAt l) <<< 12)) ||| (BitVec.ofNat 64 (ctrAt p l) <<< 24)) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, BinOp.eval, t8, t5, aL, aC, m1a, gL, gC, k8, k12, k24]
  have u10 : (b16b.res.toState s').getReg .x10 = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (gd.pos.leafAt l % 4096) * 2 ^ 12 + (ctrAt p l % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49) :=
    u10a.trans (hdr_wots0_hi l (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2 (by omega) (by omega) hctr hhi1 hhi2)
  have u11 : (b16b.res.toState s').getReg .x11 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, t18]
  have u12 : (b16b.res.toState s').getReg .x12 = nodeLo0 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t12)
  have u13 : (b16b.res.toState s').getReg .x13 = nodeLo1 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t13)
  have u14 : (b16b.res.toState s').getReg .x14 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t14)
  have u15 : (b16b.res.toState s').getReg .x15 = nodeLo0 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t15)
  have u16 : (b16b.res.toState s').getReg .x16 = nodeLo1 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t16)
  have u17 : (b16b.res.toState s').getReg .x17 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t17)
  have u2 : (b16b.res.toState s').getReg .x2 = BitVec.ofNat 64 (spn s0) := (r1b .x2 (by decide)).trans t2
  have u3 : (b16b.res.toState s').getReg .x3 = 0x1000#64 := (r1b .x3 (by decide)).trans t3
  have u8 : (b16b.res.toState s').getReg .x8 = BitVec.ofNat 64 l := (r1b .x8 (by decide)).trans t8
  have p1 : (b16b.res.toState s').pc = VF_PC_hash_merge_m := by simp only [Result.toState_pc, b16b.res, E.eval]
  have ura : (b16b.res.toState s').getReg .x1 = pcv 22 := by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; rfl
  generalize b16b.res.toState s' = u at *
  obtain ⟨v, sHmm, pHmm, rHmm, mHmm, hw⟩ := head_hmm u p1 u3 _ _ _ _ _ _ u10 u11 u12 u13 u14 u15 u16 u17
  have v1 : v.getReg .x1 = pcv 22 := (rHmm .x1 (by decide)).trans ura
  have v2 : v.getReg .x2 = BitVec.ofNat 64 (spn s0) := (rHmm .x2 (by decide)).trans u2
  have v3 : v.getReg .x3 = 0x1000#64 := (rHmm .x3 (by decide)).trans u3
  have v8 : v.getReg .x8 = BitVec.ofNat 64 l := (rHmm .x8 (by decide)).trans u8
  have v9 : v.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := (rHmm .x9 (by decide)).trans u9
  have v18 : v.getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := (rHmm .x18 (by decide)).trans u18
  have v19 : v.getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := (rHmm .x19 (by decide)).trans u19
  have hh := hash64Go_spec codeAt_VF_hash_merge_m v pHmm v3 _ hw
  refine (simPre (s1.trans sHmm) hh (Q := _) ?_).conseq (by simp only [b16a.res, b16b.res]; decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, -, -, -, h12, ha0, ha1, ha2, ha3, h3, h4, rfl⟩
  refine ⟨by rw [h1, v1]; decide, fun j hj => ?_,
    ⟨(h3 .x2 (by decide)).trans v2, (h3 .x3 (by decide)).trans v3, (h3 .x8 (by decide)).trans v8, (h3 .x9 (by decide)).trans v9, (h3 .x18 (by decide)).trans v18, (h3 .x19 (by decide)).trans v19⟩,
    h12, (r1.trans rHmm (fun _ h => h) (by decide)).trans h3 (fun _ h => h) (by decide),
    fun a ha => (h4 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; have := ha (0x1000, 0x1060) (by simp); simp only at this ⊢; omega)).trans ((mHmm a ha).trans (m1 a)),
    costMono (costAdd (costSteps _ _) (show Cost ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 5 1 by simp [Cost]; omega)) (by simp only [b16a.res, b16b.res]; decide) (by decide)⟩
  interval_cases j
  · simpa using ha0
  · exact ha1
  · exact ha2
  · exact ha3

/-! ### The answer -/

/-- Sibling leaf in memory, with no bits to copy. -/
def A0 (t : MachineState) (nd : Node) : Prop := t.getMem (BitVec.ofNat 64 0x1360) = nodeLo0 nd ∧ t.getMem (BitVec.ofNat 64 0x1368) = nodeLo1 nd ∧
  t.getMem (BitVec.ofNat 64 0x1378) = 0#64 ∧ nodeHiBit nd = 0

theorem node_words {V : Nat} (h : V < 2 ^ 128) : nodeLo0 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V % 2 ^ 64) ∧ nodeLo1 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 V) = 0 := by
  have hn : (BitVec.ofNat 129 V).toNat = V := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [nodeLo0, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]
  · rw [nodeLo1, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

/-- The range check of the sibling leaf. -/
theorem hi_lt {V : Nat} (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> 56).ult 135#64 = decide (V < MERKLE_RADIX) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (135#64 : Word).toNat = 135 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
  refine decide_eq_decide.2 ?_
  omega

/-- Digits and sibling leaf. -/
def headO (sg : ParsedSig) (l : Nat) (a : BitVec 256) : Option (List Nat × Node) :=
  match decodeHWots l a with
  | none => none
  | some (ds, c) => match auth0Join l (sg.carried l) c with
    | none => none
    | some nd => some (ds, nd)

abbrev hdRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (spn s0 - 48, spn s0)]

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 22) (hA : HoutAt s a)
    (hR : LR s0 l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 11566 ∧ cyc ≤ 90 + WDp.unrankCycles l ∧ Steps verifyImage s n cyc t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hdRng s0) s t ∧
      match headO p l a with
      | none => t.pc = 0xffc#64
      | some (ds, nd) => t.pc = pcv 75 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd := by
  have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
  have hsp := V.spn_spec
  obtain ⟨c1, c2, c3, _, _, c6⟩ := small_consts l hl
  have hNp := nHtx_pos l
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  -- division
  have s1 := stp b65 (by decide) s hpc (by
    simp only [Result.obligs, b65.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, hx12, and_true]
    exact ⟨hval 11 (by decide), hval 10 (by decide), hval 9 (by decide), by decide, by decide, by decide⟩)
  have r1 : RegsPreserved callerClob s (b65.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b65.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : (b65.res.toState s).getReg .x10 = a.extractLsb' 0 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, hx12]; simpa using hA 0 (by decide)
  have u11 : (b65.res.toState s).getReg .x11 = a.extractLsb' 64 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 1 (by decide)
  have u12 : (b65.res.toState s).getReg .x12 = a.extractLsb' 128 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 2 (by decide)
  have u13 : (b65.res.toState s).getReg .x13 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 9 (by decide)
  have u14 : (b65.res.toState s).getReg .x14 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 10 (by decide)
  have u15 : (b65.res.toState s).getReg .x15 = BitVec.ofNat 64 (htBarrettM l) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 11 (by decide)
  have p1 : (b65.res.toState s).pc = VF_PC_divmod_144_nhtx := rfl
  generalize b65.res.toState s = u at *
  obtain ⟨v, k2, y2, hk2, hy2, s2, p2, v7, v11, v12, r2, m2⟩ := divmod144_specV u p1 l _ _ _ u10 u11 u12 u13 u14 u15
  rw [← hWotsX_words] at v7 v11 v12
  have hX : hWotsX a < 2 ^ 144 := (a.extractLsb' 0 144).isLt
  have hQ : hWotsX a / N_HTX l < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have := Nat.mul_le_mul_right (2 ^ 64) c6
    omega)
  have hdec : hWotsX a < K_HIT_144 * htCarryT l * N_HTX l ↔ hWotsX a / N_HTX l < K_HIT_144 * htCarryT l := (Nat.div_lt_iff_lt_mul hNp).symm
  have hrk : hWotsX a % N_HTX l < N_HTX l := Nat.mod_lt _ hNp
  unfold headO decodeHWots
  simp only [hdec]
  generalize hWotsX a / N_HTX l = Q at *
  generalize hWotsX a % N_HTX l = rk at *
  have rv : RegsPreserved callerClob s v := r1.trans r2 hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  -- range check
  have s3 := stp b72 (by decide) v p2 (by
    simp only [Result.obligs, b72.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]; exact hval 8 (by decide))
  have p3 : (b72.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 54 else 0xffc#64 := by
    simp only [Result.toState, SymState.toState_pc, b72.res, E.eval, BinOp.eval, CmpOp.eval, v9, v7, mv]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) from hrow 8 (by decide), bv_uge_eq,
      bv_ofNat_toNat_of_lt c1, bv_ofNat_toNat_of_lt hQ]
    simp only [decide_eq_true_eq]
    by_cases h : Q < K_HIT_144 * htCarryT l
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg h, if_pos (by omega)]
  have r3 : RegsPreserved callerClob s (b72.res.toState v) := rv.trans (SymState.regsPreserved (clob := callerClob) rfl v _) hid hid
  have m3 : ∀ a, (b72.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have w7 : (b72.res.toState v).getReg .x7 = BitVec.ofNat 64 Q := v7
  have w11 : (b72.res.toState v).getReg .x11 = BitVec.ofNat 64 rk := by
    refine (show _ = v.getReg .x11 from rfl).trans (v11.trans ?_)
    apply BitVec.eq_of_toNat_eq; simp
  have w12 : (b72.res.toState v).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := v12
  have s123 := (s1.trans s2).trans s3
  generalize b72.res.toState v = w at *
  by_cases h1 : Q < K_HIT_144 * htCarryT l
  swap
  · rw [if_neg h1] at p3
    simp only [if_neg h1]
    exact ⟨w, _, _, by change 6 + k2 + 2 ≤ _; omega, by change 6 + y2 + 2 ≤ _; omega, s123, r3, fun a _ => m3 a, p3⟩
  rw [if_pos h1] at p3
  simp only [if_pos h1]
  -- lowest path node
  have hcl : Q % htCarryT l < htCarryT l := Nat.mod_lt _ c3
  have hrem : p.carried l < htAuth0HiRadix l * 2 ^ 104 := by
    rw [ParsedSig.carried, dif_pos hl]
    exact V.enc.2.2.2.1 ⟨l, hl⟩
  have hfit := carried_fit hl hrem hcl
  obtain ⟨f1, f2, -, -⟩ := u128_mul_add_merkle c2 (hcl.trans c2) hfit
  have hcar := V.sig.carried l hl
  have k4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have aR : 0x1000#64 + BitVec.ofNat 64 l <<< 4 + 160#64 = BitVec.ofNat 64 (0x10a0 + 16 * l) := by interval_cases l <;> rfl
  have aR8 : 0x1000#64 + BitVec.ofNat 64 l <<< 4 + 168#64 = BitVec.ofNat 64 (0x10a8 + 16 * l) := by interval_cases l <;> rfl
  have md : ∀ x, BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  have gR : w.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = BitVec.ofNat 64 (p.carried l % 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), md, ← hcar.1]; exact congrArg _ (by interval_cases l <;> rfl)
  have gR8 : w.getMem (BitVec.ofNat 64 (0x10a8 + 16 * l)) = BitVec.ofNat 64 (p.carried l / 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), ← hcar.2]; exact congrArg _ (by interval_cases l <;> rfl)
  have w3 := (r3 .x3 (by decide)).trans hR.x3
  have w9 := (r3 .x9 (by decide)).trans hR.x9
  have w8 := (r3 .x8 (by decide)).trans hR.x8
  have gT : w.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 48#64) = BitVec.ofNat 64 (htCarryT l) := (m3 _).trans (hrow 6 (by decide))
  have s4 := stp b74 (by decide) w p3 (by
    simp only [Result.obligs, b74.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w3, w9, w8, k4, aR, aR8, and_true]
    exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega), hval 6 (by decide)⟩)
  have y30 : (b74.res.toState w).getReg .x30 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) % 2 ^ 64) := by
    rw [← f1]
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w3, w9, w8, w7, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y31 : (b74.res.toState w).getReg .x31 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) := by
    rw [← f2]
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w3, w9, w8, w7, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y3 : (b74.res.toState w).getReg .x3 = BitVec.ofNat 64 0x1000 := w3
  have p4 : (b74.res.toState w).pc = pcv 67 := rfl
  have r4 : RegsPreserved callerClob s (b74.res.toState w) := r3.trans (SymState.regsPreserved (clob := callerClob) rfl w _) hid hid
  have m4 : ∀ a, (b74.res.toState w).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl w _ a).trans (m3 a)
  have c74s : b74.res.steps = 13 := rfl
  have c74c : b74.res.cycles ≤ 30 := by decide
  -- the radix of the sibling leaf, through the tail stub
  obtain ⟨z, s5r, p5r, r5r, m5r⟩ := rad_stub hl hfit p4 ((r4 .x9 (by decide)).trans hR.x9) ((m4 _).trans ((V.row hF hl 15 (by decide)).trans rfl)) y31
  have r4' : RegsPreserved callerClob s z := r4.trans r5r hid (by decide)
  have m4' : ∀ a, z.getMem a = s.getMem a := fun a => (m5r a).trans (m4 a)
  have x11 : z.getReg .x11 = BitVec.ofNat 64 rk := (r5r .x11 (by decide)).trans w11
  have x12 : z.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := (r5r .x12 (by decide)).trans w12
  have z3 : z.getReg .x3 = 0x1000#64 := (r5r .x3 (by decide)).trans y3
  have z30 : z.getReg .x30 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) % 2 ^ 64) := (r5r .x30 (by decide)).trans y30
  have z31 : z.getReg .x31 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) := (r5r .x31 (by decide)).trans y31
  have s1234 := (s123.trans s4).trans s5r
  unfold auth0Join
  by_cases h2 : p.carried l * htCarryT l + Q % htCarryT l < LEAF_RADIX l
  swap
  · rw [if_neg h2] at p5r ⊢
    exact ⟨z, _, _, by simp only [b65.res, b72.res, b74.res]; omega, by simp only [b65.res, b72.res, b74.res]; omega, s1234, r4', fun a _ => m4' a, p5r⟩
  rw [if_pos h2] at p5r ⊢
  obtain ⟨d0, d1, d2⟩ := node_words hfit
  -- digits
  have e1 : BitVec.ofNat 64 0x1000 + 864#64 = BitVec.ofNat 64 0x1360 := rfl
  have e2 : BitVec.ofNat 64 0x1000 + 872#64 = BitVec.ofNat 64 0x1368 := rfl
  have e3 : BitVec.ofNat 64 0x1000 + 888#64 = BitVec.ofNat 64 0x1378 := rfl
  have s5 := stp b91 (by decide) z p5r (by
    simp only [Result.obligs, b91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z3, e1, e2, e3, and_true]
    exact ⟨by decide, by decide, by decide⟩)
  have r5 : RegsPreserved callerClob s (b91.res.toState z) := r4'.trans (SymState.regsPreserved (clob := callerClob) rfl z _) hid hid
  have m5 : MemEqOutside [(0x1360, 0x1380)] s (b91.res.toState z) := fun a ha => by
    have h := ha (0x1360, 0x1380) (by simp)
    rw [← m4']
    apply memEval_eq_of_ne
    simp only [b91.res, List.forall_mem_cons, Addr.eval, E.eval, z3, e1, e2, e3]
    refine ⟨?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have n5 : A0 (b91.res.toState z) (BitVec.ofNat 129 (p.carried l * htCarryT l + Q % htCarryT l)) := by
    unfold A0
    rw [d0, d1, ← z30, ← z31]
    refine ⟨?_, ?_, ?_, d2⟩ <;> simp [Result.toState, SymState.toState_getMem, b91.res, memEval, Addr.eval, E.eval, z3]
  have p5 : (b91.res.toState z).pc = VF_PC_unrank_wots := rfl
  have x10 : (b91.res.toState z).getReg .x10 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := (r4' .x9 (by decide)).trans hR.x9
  have x11' : (b91.res.toState z).getReg .x11 = BitVec.ofNat 64 rk := x11
  have x12' : (b91.res.toState z).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := x12
  have x2 := (r5 .x2 (by decide)).trans hR.x2
  have s15 := s1234.trans s5
  generalize b91.res.toState z = y at *
  have hFy : Fr s0 y := hF.step m5 (by simp)
  have x2n : (y.getReg .x2).toNat = spn s0 := by rw [x2, bv_ofNat_toNat_of_lt (by omega)]
  have mn : (BitVec.ofNat 64 (0xfffa70 + 128 * l)).toNat = 0xfffa70 + 128 * l := bv_ofNat_toNat_of_lt (by omega)
  have hV := (htL_le l hl).2.2.2.2.2.2
  have hL := (htL_le l hl).1
  obtain ⟨t, k6, y6, hk6, hy6, s6, p6, r6, m6, D⟩ := unrankWots_spec_inl y p5 l rk (BitVec.ofNat 64 (0xfffa70 + 128 * l)) hl hrk
    (fun i hi => by
      rw [bv_ofNat_add, V.get hFy _ (by unfold Saf; omega), ← bv_ofNat_add]; exact V.ro.meta hl i hi)
    (by rw [mn]; omega) (by rw [mn, x2n]; omega) (by rw [mn]; unfold MEMORY_BYTES; omega)
    (fun k hk x hx => by
      have hdA : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split_ifs <;> simp
      rw [V.get hFy _ (by unfold Saf; omega)]; exact V.dp l hl k hk x hx)
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; unfold MEMORY_BYTES; omega⟩ ((r5 .x3 (by decide)).trans hR.x3) x10 x11' x12'
  have hst : stk y 48 = (spn s0 - 48, spn s0) := by unfold stk; rw [x2n]
  rw [hst] at m6
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by decide), Bud.unrankWots_ok hl hrk, D, ?_⟩
  · simp only [b65.res, b72.res, b74.res, b91.res]; omega
  · simp only [b65.res, b72.res, b74.res, b91.res]; omega
  · have q1 := ha (0x1260, 0x1310) (by simp)
    have q2 := ha (spn s0 - 48, spn s0) (by simp)
    rw [m6 a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                 · simp only at q1 ⊢; omega
                 · exact q2), m5 a fun r hr => ha r (by simp at hr; simp [hr])]
  · have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → t.getMem (BitVec.ofNat 64 n) = y.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      m6 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
    exact ⟨(mq _ (by omega) (by omega)).trans n5.1, (mq _ (by omega) (by omega)).trans n5.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.1, n5.2.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
