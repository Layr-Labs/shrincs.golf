import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

/-! # `divmod_144_nhtx` with the new divisors. From `LeafMathSpecs.lean` of 2,790 -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Exact Barrett 144/113-bit Division (`divmod_144_nhtx`, 25 insns) -/

/-- Reciprocal used by `divmod_144_nhtx` (word 11 of a metadata row). -/
def htBarrettM (l : Nat) : Nat := 2 ^ 175 / N_HTX l

theorem htBarrettM_lt (l : Nat) : htBarrettM l < 2 ^ 64 := by
  rcases l with _ | _ | _ | _ | k <;> (simp only [htBarrettM, N_HTX]; decide)

theorem nHtx_pos (l : Nat) : 0 < N_HTX l := by
  rcases l with _ | _ | _ | _ | k <;> simp [N_HTX]

/-- Mathematical Barrett soundness for `N = N_HTX l` and any `X < 2^144`:
    `q_est = ((X / 2^111) * (2^175 / N)) / 2^64` satisfies `q_est * N ≤ X < (q_est + 2) * N`. -/
theorem barrett144_bounds (ly X : Nat) (hX : X < 2 ^ 144) :
    let N := N_HTX ly
    let M := htBarrettM ly
    let q := ((X / 2 ^ 111) * M) / 2 ^ 64
    q * N ≤ X ∧ X < (q + 2) * N ∧ q < 2 ^ 33 ∧ 2 * N < 2 ^ 128 := by
  intro N M q
  have hM : M = 2 ^ 175 / N := rfl
  have hNpos : 0 < N := nHtx_pos ly
  have hpow175 : (2 : Nat) ^ 175 = 2 ^ 111 * 2 ^ 64 := by rw [← pow_add]
  have h2N : 2 * N < 2 ^ 128 := by
    rcases ly with _ | _ | _ | _ | k <;> (simp only [N, N_HTX]; decide)
  have hErr : 2 ^ 111 + 2 ^ 33 * (N / 2 ^ 64 + 1) < N := by
    rcases ly with _ | _ | _ | _ | k <;> (simp only [N, N_HTX]; decide)
  have hM_lt : M < 2 ^ 64 := by
    exact htBarrettM_lt ly
  have ht0_lt : X / 2 ^ 111 < 2 ^ 33 := by
    have h144 : (2 : Nat) ^ 144 = 2 ^ 33 * 2 ^ 111 := by rw [← pow_add]
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hq_lt : q < 2 ^ 33 := by
    apply Nat.div_lt_of_lt_mul
    have h1 : (X / 2 ^ 111) * M < 2 ^ 33 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ht0_lt hM_lt
    linarith
  have hMN_le : M * N ≤ 2 ^ 175 := by rw [hM]; exact Nat.div_mul_le_self _ _
  have hlo : q * N ≤ X := by
    have h1 : q * 2 ^ 64 ≤ (X / 2 ^ 111) * M := Nat.div_mul_le_self _ _
    have h2 : q * 2 ^ 64 * N ≤ (X / 2 ^ 111) * M * N := Nat.mul_le_mul_right N h1
    have h3 : (X / 2 ^ 111) * (M * N) ≤ (X / 2 ^ 111) * 2 ^ 175 := Nat.mul_le_mul_left _ hMN_le
    have h4 : (X / 2 ^ 111) * 2 ^ 111 ≤ X := Nat.div_mul_le_self _ _
    have h5 : (X / 2 ^ 111) * 2 ^ 175 = ((X / 2 ^ 111) * 2 ^ 111) * 2 ^ 64 := by rw [hpow175]; ring
    have h6 : q * N * 2 ^ 64 ≤ X * 2 ^ 64 := by
      have : q * N * 2 ^ 64 = q * 2 ^ 64 * N := by ring
      have : (X / 2 ^ 111) * M * N = (X / 2 ^ 111) * (M * N) := by ring
      have h7 : ((X / 2 ^ 111) * 2 ^ 111) * 2 ^ 64 ≤ X * 2 ^ 64 := Nat.mul_le_mul_right _ h4
      linarith
    exact Nat.le_of_mul_le_mul_right h6 (by positivity : 0 < 2 ^ 64)
  have hhi : X < (q + 2) * N := by
    have hMN_gt : 2 ^ 175 < (M + 1) * N := by
      rw [hM, Nat.add_mul, Nat.one_mul]
      have := Nat.div_add_mod (2 ^ 175) N
      have hmod := Nat.mod_lt (2 ^ 175) hNpos
      linarith [show N * (2 ^ 175 / N) = (2 ^ 175 / N) * N by ring]
    have hq_gt : (X / 2 ^ 111) * M < (q + 1) * 2 ^ 64 := by
      have hdm := Nat.div_add_mod ((X / 2 ^ 111) * M) (2 ^ 64)
      have hmod := Nat.mod_lt ((X / 2 ^ 111) * M) (by positivity : 0 < 2 ^ 64)
      have hqdef : (X / 2 ^ 111) * M / 2 ^ 64 = q := rfl
      rw [hqdef] at hdm
      have hmul : (q + 1) * 2 ^ 64 = 2 ^ 64 * q + 2 ^ 64 := by ring
      linarith
    have hX_lt : X < (X / 2 ^ 111) * 2 ^ 111 + 2 ^ 111 := by
      have := Nat.div_add_mod X (2 ^ 111)
      have hmod := Nat.mod_lt X (by positivity : 0 < 2 ^ 111)
      linarith [show 2 ^ 111 * (X / 2 ^ 111) = (X / 2 ^ 111) * 2 ^ 111 by ring]
    have hstep1 : (X / 2 ^ 111) * 2 ^ 175 ≤ (X / 2 ^ 111) * ((M + 1) * N) :=
      Nat.mul_le_mul_left _ (le_of_lt hMN_gt)
    have hstep2 : (X / 2 ^ 111) * M * N ≤ (q + 1) * 2 ^ 64 * N :=
      Nat.mul_le_mul_right N (le_of_lt hq_gt)
    have hN_div : N ≤ (N / 2 ^ 64 + 1) * 2 ^ 64 := by
      have := Nat.div_add_mod N (2 ^ 64)
      have hmod := Nat.mod_lt N (by positivity : 0 < 2 ^ 64)
      have : (N / 2 ^ 64 + 1) * 2 ^ 64 = 2 ^ 64 * (N / 2 ^ 64) + 2 ^ 64 := by ring
      linarith
    have hstep3 : (X / 2 ^ 111) * N ≤ 2 ^ 33 * ((N / 2 ^ 64 + 1) * 2 ^ 64) :=
      Nat.mul_le_mul (le_of_lt ht0_lt) hN_div
    have hstep4 : X * 2 ^ 64 < (q + 2) * N * 2 ^ 64 := by
      have hA : (X / 2 ^ 111) * ((M + 1) * N) = (X / 2 ^ 111) * M * N + (X / 2 ^ 111) * N := by ring
      have hB : (X / 2 ^ 111) * 2 ^ 175 = (X / 2 ^ 111) * 2 ^ 111 * 2 ^ 64 := by rw [hpow175]; ring
      have hC : X * 2 ^ 64 < (X / 2 ^ 111) * 2 ^ 111 * 2 ^ 64 + 2 ^ 111 * 2 ^ 64 := by
        have := Nat.mul_lt_mul_of_pos_right hX_lt (by positivity : 0 < 2 ^ 64)
        linarith
      have hD : (2 ^ 111 + 2 ^ 33 * (N / 2 ^ 64 + 1)) * 2 ^ 64 < N * 2 ^ 64 :=
        Nat.mul_lt_mul_of_pos_right hErr (by positivity : 0 < 2 ^ 64)
      have hE : (q + 2) * N * 2 ^ 64 = (q + 1) * 2 ^ 64 * N + N * 2 ^ 64 := by ring
      have hF : (2 ^ 111 + 2 ^ 33 * (N / 2 ^ 64 + 1)) * 2 ^ 64 =
          2 ^ 111 * 2 ^ 64 + 2 ^ 33 * ((N / 2 ^ 64 + 1) * 2 ^ 64) := by ring
      linarith
    exact Nat.lt_of_mul_lt_mul_right hstep4
  exact ⟨hlo, hhi, hq_lt, h2N⟩

private def dm144Pre  : List (BitVec 32) := CODE_divmod_144_nhtx.take 14
private def dm144B1   : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 14).take 1
private def dm144B2   : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 15).take 1
private def dm144Sub  : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 16).take 5
private def dm144Done : List (BitVec 32) := (CODE_divmod_144_nhtx.drop 21).take 3

shrincs_block dm144PreSym  := symRun {} dm144Pre  0x1000#64 20
shrincs_block dm144B1Sym   := symRun {} dm144B1   0x1000#64 4
shrincs_block dm144B2Sym   := symRun {} dm144B2   0x1000#64 4
shrincs_block dm144SubSym  := symRun {} dm144Sub  0x1000#64 8
shrincs_block dm144DoneSym := symRun {} dm144Done 0x1000#64 6

private theorem dm144IndepPre  : allPcIndep dm144Pre  = true := rfl
private theorem dm144IndepB1   : allPcIndep dm144B1   = true := rfl
private theorem dm144IndepB2   : allPcIndep dm144B2   = true := rfl
private theorem dm144IndepSub  : allPcIndep dm144Sub  = true := rfl
private theorem dm144IndepDone : allPcIndep dm144Done = true := rfl

def divmod144Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31]
private theorem dm144PresPre   : regFilePreserved divmod144Clob dm144PreSym.res.st.regs  = true := rfl
private theorem dm144PresB1    : regFilePreserved divmod144Clob dm144B1Sym.res.st.regs   = true := rfl
private theorem dm144PresB1All : regFilePreserved []            dm144B1Sym.res.st.regs   = true := rfl
private theorem dm144PresB2    : regFilePreserved divmod144Clob dm144B2Sym.res.st.regs   = true := rfl
private theorem dm144PresB2All : regFilePreserved []            dm144B2Sym.res.st.regs   = true := rfl
private theorem dm144PresSub  : regFilePreserved divmod144Clob dm144SubSym.res.st.regs  = true := rfl
private theorem dm144PresDone : regFilePreserved divmod144Clob dm144DoneSym.res.st.regs = true := rfl
private theorem dm144MemPre   : dm144PreSym.res.st.mem  = [] := rfl
private theorem dm144MemB1    : dm144B1Sym.res.st.mem   = [] := rfl
private theorem dm144MemB2    : dm144B2Sym.res.st.mem   = [] := rfl
private theorem dm144MemSub   : dm144SubSym.res.st.mem  = [] := rfl
private theorem dm144MemDone  : dm144DoneSym.res.st.mem = [] := rfl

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

theorem divmod144_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_divmod_144_nhtx) (s : MachineState) (hpc : s.pc = base)
    (ly : Nat) (w0 w1 w2 : Word)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = w1) (ha2 : s.getReg .x12 = w2)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 25 ∧ cyc ≤ 37 ∧
      Steps image s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (X / N) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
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
  -- Step Pre (0..13)
  have hsubPre : CodeAt image base dm144Pre := by
    simpa [dm144Pre] using CodeAt.sub hcode 0 14 (by decide)
  have hstPre := symRun_reloc dm144PreSym dm144IndepPre hsubPre s hpc
    (by simp [Result.obligs, dm144PreSym.res, Oblig.all])
  set u1 := dm144PreSym.res.st.toState s (dm144PreSym.res.pc.eval s + (base - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved divmod144Clob s u1 := SymState.regsPreserved dm144PresPre s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dm144MemPre s _
  have hu1_t2 : u1.getReg .x7 = BitVec.ofNat 64 q := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval,
      ha1, ha2, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl]
    exact hq_bv
  have hP_lo' : BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := hP_lo
  have hP_hi' : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) +
      BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := hP_hi
  have hu1_t5 : u1.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo']
    exact hR_lo
  have hu1_t4 : u1.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo', hP_hi']
    exact hR_hi
  -- Helper to finish from pc = base + 4*21 (dm144_done)
  have hfin : ∀ (u : MachineState) (qF RF : Nat),
      RF < N → qF * N + RF = X →
      u.pc = base + BitVec.ofNat 64 (4 * 21) →
      u.getReg .x7 = BitVec.ofNat 64 qF →
      u.getReg .x30 = BitVec.ofNat 64 (RF % 2 ^ 64) →
      u.getReg .x29 = BitVec.ofNat 64 (RF / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState,
        Steps image u 4 4 t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u qF RF hRF hEq hupc h7 h30 h29 hregU hmemU
    have hdivmod : X / N = qF ∧ X % N = RF := by
      have h1 : X = N * qF + RF := by linarith
      refine ⟨?_, ?_⟩
      · rw [h1, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hRF, Nat.add_zero]
      · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hRF]
    have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dm144Done := by
      simpa [dm144Done] using CodeAt.sub hcode 21 3 (by decide)
    have hstD := symRun_reloc dm144DoneSym dm144IndepDone hsubD u hupc
      (by simp [Result.obligs, dm144DoneSym.res, Oblig.all])
    set uD := dm144DoneSym.res.st.toState u _ with huD
    have huDpc : uD.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [huD, SymState.toState_pc, dm144DoneSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hret := Steps.of_ret hcode 24 rfl uD huDpc
    have hregD : RegsPreserved divmod144Clob u uD := SymState.regsPreserved dm144PresDone u _
    have hregAll := hregU.trans hregD (fun _ h => h) (fun _ h => h)
    refine ⟨_, Steps.of_eq (hstD.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change uD.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
    · rw [MachineState.getReg_setPC, hdivmod.1]; simp [huD, dm144DoneSym.res, RegFile.get, E.eval, h7]
    · rw [MachineState.getReg_setPC, hdivmod.2]; simp [huD, dm144DoneSym.res, RegFile.get, E.eval, h30]
    · rw [MachineState.getReg_setPC, hdivmod.2]; simp [huD, dm144DoneSym.res, RegFile.get, E.eval, h29]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
    · intro a; rw [MachineState.getMem_setPC, SymState.memEq_of_nil dm144MemDone]; exact hmemU a
  -- Helper for conditional subtraction from pc = base + 4*16 (dm144_sub) when N ≤ R
  have hdoSub : ∀ (u : MachineState), N ≤ R →
      u.pc = base + BitVec.ofNat 64 (4 * 16) →
      u.getReg .x7 = BitVec.ofNat 64 q →
      u.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) →
      u.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) →
      u.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) →
      u.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState,
        Steps image u 9 9 t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u hNR hupc h7 h13 h14 h30 h29 hregU hmemU
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dm144Sub := by
      simpa [dm144Sub] using CodeAt.sub hcode 16 5 (by decide)
    have hstS := symRun_reloc dm144SubSym dm144IndepSub hsubS u hupc
      (by simp [Result.obligs, dm144SubSym.res, Oblig.all])
    set uS := dm144SubSym.res.st.toState u _ with huS
    have huSpc : uS.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [huS, SymState.toState_pc, dm144SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved divmod144Clob u uS := SymState.regsPreserved dm144PresSub u _
    have hmemS : ∀ a, uS.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil dm144MemSub]; exact hmemU a
    have hRN_lt : R - N < 2 ^ 128 := by omega
    obtain ⟨hsLo, hsHi⟩ := sub128_eq (X := R) (P := N) (R := R - N) (by omega) hRN_lt
    have hRmod64 : (R / 2 ^ 64) % 2 ^ 64 = R / 2 ^ 64 :=
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    have hNmod64 : (N / 2 ^ 64) % 2 ^ 64 = N / 2 ^ 64 :=
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    rw [hRmod64, hNmod64] at hsHi
    have huS7 : uS.getReg .x7 = BitVec.ofNat 64 (q + 1) := by
      simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h7]
      exact bv_ofNat_add q 1
    have huS30 : uS.getReg .x30 = BitVec.ofNat 64 ((R - N) % 2 ^ 64) := by
      simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h30, h13]
      exact hsLo
    have huS29 : uS.getReg .x29 = BitVec.ofNat 64 ((R - N) / 2 ^ 64) := by
      simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h29, h30, h13, h14]
      exact hsHi
    obtain ⟨t, htSt, htRest⟩ := hfin uS (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      huSpc huS7 huS30 huS29 (hregU.trans hregS (fun _ h => h) (fun _ h => h)) hmemS
    exact ⟨t, Steps.of_eq (hstS.trans htSt) rfl rfl, htRest⟩
  -- Split on R / 2^64 vs N / 2^64 (branch at index 13)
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
      simp only [hu1, SymState.toState_pc, dm144PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_hi, hcmp, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, htSt, htRest⟩ := hfin u1 q R hRN hPR hu1pc hu1_t2 hu1_t5 hu1_t4 hreg1 hmem1
    exact ⟨t, dm144PreSym.res.steps + 4, dm144PreSym.res.cycles + 4,
      by simp [dm144PreSym.res], by simp [dm144PreSym.res], hstPre.trans htSt, htRest⟩
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      have hcmp : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt, decide_eq_false hltHi]
      simp only [hu1, SymState.toState_pc, dm144PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_hi, hcmp, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dm144B1 := by
      simpa [dm144B1] using CodeAt.sub hcode 14 1 (by decide)
    have hstB1 := symRun_reloc dm144B1Sym dm144IndepB1 hsubB1 u1 hu1pc
      (by simp [Result.obligs, dm144B1Sym.res, Oblig.all])
    set u2 := dm144B1Sym.res.st.toState u1 _ with hu2
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) := by rw [hreg1 .x13 (by decide), ha3]
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) := by rw [hreg1 .x14 (by decide), ha4]
    have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
      SymState.regsPreserved dm144PresB1All u1 _ r (by simp)
    have hreg2 : RegsPreserved divmod144Clob s u2 := fun r hr => (hu2_regs r).trans (hreg1 r hr)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemB1]; exact hmem1 a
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
        simp only [hu2, SymState.toState_pc, dm144B1Sym.res, E.eval, CmpOp.eval, hu1_t4, hu1_14,
          bne_iff_ne, if_pos hneBv]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, htSt, htRest⟩ := hdoSub u2 hNR hu2pc (by rw [hu2_regs, hu1_t2])
        (by rw [hu2_regs, hu1_13]) (by rw [hu2_regs, hu1_14]) (by rw [hu2_regs, hu1_t5])
        (by rw [hu2_regs, hu1_t4]) hreg2 hmem2
      exact ⟨t, dm144PreSym.res.steps + 1 + 9, dm144PreSym.res.cycles + 1 + 9,
        by simp [dm144PreSym.res], by simp [dm144PreSym.res],
        Steps.of_eq (hstPre.trans (hstB1.trans htSt)) (by simp [dm144B1Sym.res])
          (by simp [dm144B1Sym.res]), htRest⟩
    · have heqHi : R / 2 ^ 64 = N / 2 ^ 64 := by omega
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by
        simp only [hu2, SymState.toState_pc, dm144B1Sym.res, E.eval, CmpOp.eval, hu1_t4, hu1_14,
          heqHi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dm144B2 := by
        simpa [dm144B2] using CodeAt.sub hcode 15 1 (by decide)
      have hstB2 := symRun_reloc dm144B2Sym dm144IndepB2 hsubB2 u2 hu2pc
        (by simp [Result.obligs, dm144B2Sym.res, Oblig.all])
      set u3 := dm144B2Sym.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u1.getReg r := fun r =>
        (SymState.regsPreserved dm144PresB2All u2 _ r (by simp)).trans (hu2_regs r)
      have hreg3 : RegsPreserved divmod144Clob s u3 := fun r hr => (hu3_regs r).trans (hreg1 r hr)
      have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemB2]; exact hmem2 a
      by_cases hltLo : R % 2 ^ 64 < N % 2 ^ 64
      · have hRN : R < N := by
          have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64)
          omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_true hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [hu3, SymState.toState_pc, dm144B2Sym.res, E.eval, CmpOp.eval, hu2_regs,
            hu1_t5, hu1_13, hcmp, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hfin u3 q R hRN hPR hu3pc (by rw [hu3_regs, hu1_t2])
          (by rw [hu3_regs, hu1_t5]) (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSym.res.steps + 2 + 4, dm144PreSym.res.cycles + 2 + 4,
          by simp [dm144PreSym.res], by simp [dm144PreSym.res],
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt)))
            (by simp [dm144B1Sym.res, dm144B2Sym.res])
            (by simp [dm144B1Sym.res, dm144B2Sym.res]), htRest⟩
      · have hNR : N ≤ R := by
          have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64)
          omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_false hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [hu3, SymState.toState_pc, dm144B2Sym.res, E.eval, CmpOp.eval, hu2_regs,
            hu1_t5, hu1_13, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hdoSub u3 hNR hu3pc (by rw [hu3_regs, hu1_t2])
          (by rw [hu3_regs, hu1_13]) (by rw [hu3_regs, hu1_14]) (by rw [hu3_regs, hu1_t5])
          (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSym.res.steps + 2 + 9, dm144PreSym.res.cycles + 2 + 9,
          by simp [dm144PreSym.res], by simp [dm144PreSym.res],
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt)))
            (by simp [dm144B1Sym.res, dm144B2Sym.res])
            (by simp [dm144B1Sym.res, dm144B2Sym.res]), htRest⟩



/-- `divmod_144_nhtx` inline (verify's `ht_verify`): no `ret`, it falls through to its word 24. -/
theorem divmod144_specI {image : Image} {base : Word}
    (hcode : CodeAt image base (CODE_divmod_144_nhtx.take 24)) (s : MachineState) (hpc : s.pc = base)
    (ly : Nat) (w0 w1 w2 : Word)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = w1) (ha2 : s.getReg .x12 = w2)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 25 ∧ cyc ≤ 37 ∧
      Steps image s k cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
      t.getReg .x10 = BitVec.ofNat 64 (X / N) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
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
  -- Step Pre (0..13)
  have hsubPre : CodeAt image base dm144Pre := by
    simpa [dm144Pre, List.take_take, List.drop_take] using CodeAt.sub hcode 0 14 (by decide)
  have hstPre := symRun_reloc dm144PreSym dm144IndepPre hsubPre s hpc
    (by simp [Result.obligs, dm144PreSym.res, Oblig.all])
  set u1 := dm144PreSym.res.st.toState s (dm144PreSym.res.pc.eval s + (base - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved divmod144Clob s u1 := SymState.regsPreserved dm144PresPre s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dm144MemPre s _
  have hu1_t2 : u1.getReg .x7 = BitVec.ofNat 64 q := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval,
      ha1, ha2, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl]
    exact hq_bv
  have hP_lo' : BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := hP_lo
  have hP_hi' : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) +
      BitVec.ofNat 64 q * BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := hP_hi
  have hu1_t5 : u1.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo']
    exact hR_lo
  have hu1_t4 : u1.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, dm144PreSym.res, RegFile.get, E.eval, BinOp.eval,
      ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
      show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
      hq_bv, hP_lo', hP_hi']
    exact hR_hi
  -- Helper to finish from pc = base + 4*21 (dm144_done)
  have hfin : ∀ (u : MachineState) (qF RF : Nat),
      RF < N → qF * N + RF = X →
      u.pc = base + BitVec.ofNat 64 (4 * 21) →
      u.getReg .x7 = BitVec.ofNat 64 qF →
      u.getReg .x30 = BitVec.ofNat 64 (RF % 2 ^ 64) →
      u.getReg .x29 = BitVec.ofNat 64 (RF / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState,
        Steps image u 3 3 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x10 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u qF RF hRF hEq hupc h7 h30 h29 hregU hmemU
    have hdivmod : X / N = qF ∧ X % N = RF := by
      have h1 : X = N * qF + RF := by linarith
      refine ⟨?_, ?_⟩
      · rw [h1, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hRF, Nat.add_zero]
      · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hRF]
    have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dm144Done := by
      simpa [dm144Done, List.take_take, List.drop_take] using CodeAt.sub hcode 21 3 (by decide)
    have hstD := symRun_reloc dm144DoneSym dm144IndepDone hsubD u hupc
      (by simp [Result.obligs, dm144DoneSym.res, Oblig.all])
    set uD := dm144DoneSym.res.st.toState u _ with huD
    have huDpc : uD.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [huD, SymState.toState_pc, dm144DoneSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregD : RegsPreserved divmod144Clob u uD := SymState.regsPreserved dm144PresDone u _
    have hregAll := hregU.trans hregD (fun _ h => h) (fun _ h => h)
    refine ⟨_, Steps.of_eq hstD rfl rfl, huDpc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdivmod.1]; simp [huD, dm144DoneSym.res, RegFile.get, E.eval, h7]
    · rw [hdivmod.2]; simp [huD, dm144DoneSym.res, RegFile.get, E.eval, h30]
    · rw [hdivmod.2]; simp [huD, dm144DoneSym.res, RegFile.get, E.eval, h29]
    · intro r hr; exact hregAll r hr
    · intro a; rw [SymState.memEq_of_nil dm144MemDone]; exact hmemU a
  -- Helper for conditional subtraction from pc = base + 4*16 (dm144_sub) when N ≤ R
  have hdoSub : ∀ (u : MachineState), N ≤ R →
      u.pc = base + BitVec.ofNat 64 (4 * 16) →
      u.getReg .x7 = BitVec.ofNat 64 q →
      u.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) →
      u.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) →
      u.getReg .x30 = BitVec.ofNat 64 (R % 2 ^ 64) →
      u.getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) →
      RegsPreserved divmod144Clob s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState,
        Steps image u 8 8 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x10 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((X % N) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((X % N) / 2 ^ 64) ∧
        RegsPreserved divmod144Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u hNR hupc h7 h13 h14 h30 h29 hregU hmemU
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dm144Sub := by
      simpa [dm144Sub, List.take_take, List.drop_take] using CodeAt.sub hcode 16 5 (by decide)
    have hstS := symRun_reloc dm144SubSym dm144IndepSub hsubS u hupc
      (by simp [Result.obligs, dm144SubSym.res, Oblig.all])
    set uS := dm144SubSym.res.st.toState u _ with huS
    have huSpc : uS.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [huS, SymState.toState_pc, dm144SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved divmod144Clob u uS := SymState.regsPreserved dm144PresSub u _
    have hmemS : ∀ a, uS.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil dm144MemSub]; exact hmemU a
    have hRN_lt : R - N < 2 ^ 128 := by omega
    obtain ⟨hsLo, hsHi⟩ := sub128_eq (X := R) (P := N) (R := R - N) (by omega) hRN_lt
    have hRmod64 : (R / 2 ^ 64) % 2 ^ 64 = R / 2 ^ 64 :=
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    have hNmod64 : (N / 2 ^ 64) % 2 ^ 64 = N / 2 ^ 64 :=
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    rw [hRmod64, hNmod64] at hsHi
    have huS7 : uS.getReg .x7 = BitVec.ofNat 64 (q + 1) := by
      simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h7]
      exact bv_ofNat_add q 1
    have huS30 : uS.getReg .x30 = BitVec.ofNat 64 ((R - N) % 2 ^ 64) := by
      simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h30, h13]
      exact hsLo
    have huS29 : uS.getReg .x29 = BitVec.ofNat 64 ((R - N) / 2 ^ 64) := by
      simp only [huS, SymState.toState_getReg, dm144SubSym.res, RegFile.get, E.eval, BinOp.eval, h29, h30, h13, h14]
      exact hsHi
    obtain ⟨t, htSt, htRest⟩ := hfin uS (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      huSpc huS7 huS30 huS29 (hregU.trans hregS (fun _ h => h) (fun _ h => h)) hmemS
    exact ⟨t, Steps.of_eq (hstS.trans htSt) rfl rfl, htRest⟩
  -- Split on R / 2^64 vs N / 2^64 (branch at index 13)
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
      simp only [hu1, SymState.toState_pc, dm144PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_hi, hcmp, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, htSt, htRest⟩ := hfin u1 q R hRN hPR hu1pc hu1_t2 hu1_t5 hu1_t4 hreg1 hmem1
    exact ⟨t, dm144PreSym.res.steps + 3, dm144PreSym.res.cycles + 3,
      by simp [dm144PreSym.res], by simp [dm144PreSym.res], hstPre.trans htSt, htRest⟩
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      have hcmp : (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt hRhi_lt, bv_ofNat_toNat_of_lt hNhi_lt, decide_eq_false hltHi]
      simp only [hu1, SymState.toState_pc, dm144PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
        ha0, ha1, ha2, ha3, ha4, ha5, show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (31#64 : Word).toNat % 64 = 31 from rfl, show (47#64 : Word).toNat % 64 = 47 from rfl,
        hq_bv, hP_lo', hP_hi', hR_hi, hcmp, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dm144B1 := by
      simpa [dm144B1, List.take_take, List.drop_take] using CodeAt.sub hcode 14 1 (by decide)
    have hstB1 := symRun_reloc dm144B1Sym dm144IndepB1 hsubB1 u1 hu1pc
      (by simp [Result.obligs, dm144B1Sym.res, Oblig.all])
    set u2 := dm144B1Sym.res.st.toState u1 _ with hu2
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (N % 2 ^ 64) := by rw [hreg1 .x13 (by decide), ha3]
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (N / 2 ^ 64) := by rw [hreg1 .x14 (by decide), ha4]
    have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
      SymState.regsPreserved dm144PresB1All u1 _ r (by simp)
    have hreg2 : RegsPreserved divmod144Clob s u2 := fun r hr => (hu2_regs r).trans (hreg1 r hr)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemB1]; exact hmem1 a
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
        simp only [hu2, SymState.toState_pc, dm144B1Sym.res, E.eval, CmpOp.eval, hu1_t4, hu1_14,
          bne_iff_ne, if_pos hneBv]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, htSt, htRest⟩ := hdoSub u2 hNR hu2pc (by rw [hu2_regs, hu1_t2])
        (by rw [hu2_regs, hu1_13]) (by rw [hu2_regs, hu1_14]) (by rw [hu2_regs, hu1_t5])
        (by rw [hu2_regs, hu1_t4]) hreg2 hmem2
      exact ⟨t, dm144PreSym.res.steps + 1 + 8, dm144PreSym.res.cycles + 1 + 8,
        by simp [dm144PreSym.res], by simp [dm144PreSym.res],
        Steps.of_eq (hstPre.trans (hstB1.trans htSt)) (by simp [dm144B1Sym.res])
          (by simp [dm144B1Sym.res]), htRest⟩
    · have heqHi : R / 2 ^ 64 = N / 2 ^ 64 := by omega
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by
        simp only [hu2, SymState.toState_pc, dm144B1Sym.res, E.eval, CmpOp.eval, hu1_t4, hu1_14,
          heqHi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dm144B2 := by
        simpa [dm144B2, List.take_take, List.drop_take] using CodeAt.sub hcode 15 1 (by decide)
      have hstB2 := symRun_reloc dm144B2Sym dm144IndepB2 hsubB2 u2 hu2pc
        (by simp [Result.obligs, dm144B2Sym.res, Oblig.all])
      set u3 := dm144B2Sym.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u1.getReg r := fun r =>
        (SymState.regsPreserved dm144PresB2All u2 _ r (by simp)).trans (hu2_regs r)
      have hreg3 : RegsPreserved divmod144Clob s u3 := fun r hr => (hu3_regs r).trans (hreg1 r hr)
      have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dm144MemB2]; exact hmem2 a
      by_cases hltLo : R % 2 ^ 64 < N % 2 ^ 64
      · have hRN : R < N := by
          have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64)
          omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = true := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_true hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [hu3, SymState.toState_pc, dm144B2Sym.res, E.eval, CmpOp.eval, hu2_regs,
            hu1_t5, hu1_13, hcmp, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hfin u3 q R hRN hPR hu3pc (by rw [hu3_regs, hu1_t2])
          (by rw [hu3_regs, hu1_t5]) (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSym.res.steps + 2 + 3, dm144PreSym.res.cycles + 2 + 3,
          by simp [dm144PreSym.res], by simp [dm144PreSym.res],
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt)))
            (by simp [dm144B1Sym.res, dm144B2Sym.res])
            (by simp [dm144B1Sym.res, dm144B2Sym.res]), htRest⟩
      · have hNR : N ≤ R := by
          have := Nat.div_add_mod R (2 ^ 64); have := Nat.div_add_mod N (2 ^ 64)
          omega
        have hcmp : (BitVec.ofNat 64 (R % 2 ^ 64)).ult (BitVec.ofNat 64 (N % 2 ^ 64)) = false := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hRlo_lt, bv_ofNat_toNat_of_lt hNlo_lt, decide_eq_false hltLo]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [hu3, SymState.toState_pc, dm144B2Sym.res, E.eval, CmpOp.eval, hu2_regs,
            hu1_t5, hu1_13, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, htSt, htRest⟩ := hdoSub u3 hNR hu3pc (by rw [hu3_regs, hu1_t2])
          (by rw [hu3_regs, hu1_13]) (by rw [hu3_regs, hu1_14]) (by rw [hu3_regs, hu1_t5])
          (by rw [hu3_regs, hu1_t4]) hreg3 hmem3
        exact ⟨t, dm144PreSym.res.steps + 2 + 8, dm144PreSym.res.cycles + 2 + 8,
          by simp [dm144PreSym.res], by simp [dm144PreSym.res],
          Steps.of_eq (hstPre.trans (hstB1.trans (hstB2.trans htSt)))
            (by simp [dm144B1Sym.res, dm144B2Sym.res])
            (by simp [dm144B1Sym.res, dm144B2Sym.res]), htRest⟩


end ShrincsGolfCandidate.S2769.Machine
