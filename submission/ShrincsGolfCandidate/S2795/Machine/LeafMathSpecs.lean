import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.Base

/-!
# 2,790 Core Leaf Math & Byte-I/O Subroutine Specifications (`LeafMathSpecs.lean`)

Proved once via `CodeAt` and reused across `verifyImage` and `signImage`:
1. `divmod144_spec` — `divmod_144_nhtx` (25 insns, ≤ 37 cyc): exact Barrett 144/113-bit division.
2. `divmod128_64_spec` — `divmod_128_64` (18 insns, ≤ 654 cyc): exact 128/64-bit division (`0 < d < 2^63`).
3. `loadLeBytes_spec` — `load_le_bytes` (11 insns): unaligned 1..8 B little-endian load.
4. `loadLe15_spec` — `load_le_15` (43 insns): straight-line unaligned 15 B little-endian load.
5. `storeLeBytes_spec` — `store_le_bytes` (6 insns): unaligned 1..8 B little-endian store.
-/

namespace ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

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

/-! ### 2. Exact 128/64-bit Division (`divmod_128_64`, 18 insns, `0 < d < 2^63`) -/

private def dm128Init : List (BitVec 32) := CODE_divmod_128_64.take 4
private def dm128Pre  : List (BitVec 32) := (CODE_divmod_128_64.drop 4).take 6
private def dm128Sub  : List (BitVec 32) := (CODE_divmod_128_64.drop 10).take 2
private def dm128Tail : List (BitVec 32) := (CODE_divmod_128_64.drop 12).take 2
private def dm128Fin  : List (BitVec 32) := (CODE_divmod_128_64.drop 14).take 3

shrincs_block dm128InitSym := symRun {} dm128Init 0x1000#64 8
shrincs_block dm128PreSym  := symRun {} dm128Pre  0x1000#64 10
shrincs_block dm128SubSym  := symRun {} dm128Sub  0x1000#64 6
shrincs_block dm128TailSym := symRun {} dm128Tail 0x1000#64 6
shrincs_block dm128FinSym  := symRun {} dm128Fin  0x1000#64 6

private theorem dm128IndepInit : allPcIndep dm128Init = true := rfl
private theorem dm128IndepPre  : allPcIndep dm128Pre  = true := rfl
private theorem dm128IndepSub  : allPcIndep dm128Sub  = true := rfl
private theorem dm128IndepTail : allPcIndep dm128Tail = true := rfl
private theorem dm128IndepFin  : allPcIndep dm128Fin  = true := rfl

def divmod128Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28]
def divmod128LoopClob : List Reg := [.x5, .x6, .x7, .x10, .x28]
private theorem dm128PresInit : regFilePreserved divmod128Clob     dm128InitSym.res.st.regs = true := rfl
private theorem dm128PresPre  : regFilePreserved divmod128LoopClob dm128PreSym.res.st.regs  = true := rfl
private theorem dm128PresSub  : regFilePreserved divmod128LoopClob dm128SubSym.res.st.regs  = true := rfl
private theorem dm128PresTail : regFilePreserved divmod128LoopClob dm128TailSym.res.st.regs = true := rfl
private theorem dm128PresFin  : regFilePreserved divmod128Clob     dm128FinSym.res.st.regs  = true := rfl
private theorem dm128MemInit  : dm128InitSym.res.st.mem = [] := rfl
private theorem dm128MemPre   : dm128PreSym.res.st.mem  = [] := rfl
private theorem dm128MemSub   : dm128SubSym.res.st.mem  = [] := rfl
private theorem dm128MemTail  : dm128TailSym.res.st.mem = [] := rfl
private theorem dm128MemFin   : dm128FinSym.res.st.mem  = [] := rfl

private theorem dm128_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_divmod_128_64) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63) :
    ∀ (rem : Nat) (_hrem63 : rem ≤ 63) (r q : Nat) (a0 : Word) (s : MachineState),
      r < d → q < 2 ^ (64 - rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x6 = BitVec.ofNat 64 q →
      s.getReg .x7 = BitVec.ofNat 64 (rem + 1) →
      s.getReg .x10 = a0 →
      s.getReg .x12 = BitVec.ofNat 64 d →
      let val := r * 2 ^ (rem + 1) + a0.toNat / 2 ^ (63 - rem)
      let qFin := q * 2 ^ (rem + 1) + val / d
      let rFin := val % d
      ∃ t : MachineState, ∃ k cyc : Nat,
        k ≤ 10 * (rem + 1) ∧ cyc ≤ 10 * (rem + 1) ∧
        Steps image s k cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 14) ∧
        t.getReg .x5 = BitVec.ofNat 64 rFin ∧
        t.getReg .x6 = BitVec.ofNat 64 qFin ∧
        RegsPreserved divmod128LoopClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro _ r q a0 s hrd hqlt hpc hx5 hx6 hx7 hx10 hx12
    have hd64 : d < 2 ^ 64 := by omega
    have hbit_lt : (a0 >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by simpa using a0.isLt)
    have hr1_lt : 2 * r + a0.toNat / 2 ^ 63 < 2 ^ 64 := by omega
    have hbit_eq : (a0 >>> 63).toNat = a0.toNat / 2 ^ 63 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| (a0 >>> 63) = BitVec.ofNat 64 (2 * r + a0.toNat / 2 ^ 63) := by
      rw [BitVec.or_comm]
      have h1 : a0 >>> 63 = BitVec.ofNat 64 (a0.toNat / 2 ^ 63) := by
        apply BitVec.eq_of_toNat_eq; rw [hbit_eq, bv_ofNat_toNat_of_lt (by omega)]
      rw [h1, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      congr 1; ring
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) dm128Pre := by
      simpa [dm128Pre] using CodeAt.sub hcode 4 6 (by decide)
    have hstPre := symRun_reloc dm128PreSym dm128IndepPre hsubPre s hpc
      (by simp [Result.obligs, dm128PreSym.res, Oblig.all])
    set u1 := dm128PreSym.res.st.toState s _ with hu1
    have hreg1 : RegsPreserved divmod128LoopClob s u1 := SymState.regsPreserved dm128PresPre s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dm128MemPre s _
    set v := 2 * r + a0.toNat / 2 ^ 63
    have hv_eq : r * 2 ^ (0 + 1) + a0.toNat / 2 ^ (63 - 0) = v := by simp [v]; ring
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl]
      exact hr1_bv
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (2 * q) := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx6,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]
      rw [show (2 * q) = q * 2 ^ 1 by ring, BitVec.toNat_ofNat]
    have hu1_7 : u1.getReg .x7 = 1#64 := by
      simp [hu1, dm128PreSym.res, RegFile.get, E.eval, hx7]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := by rw [hreg1 .x12 (by decide), hx12]
    have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dm128Tail := by
      simpa [dm128Tail] using CodeAt.sub hcode 12 2 (by decide)
    by_cases hvd : v < d
    · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (63#64 : Word).toNat % 64 = 63 from rfl, hr1_bv, hcmp, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstT := symRun_reloc dm128TailSym dm128IndepTail hsubTail u1 hu1pc
        (by simp [Result.obligs, dm128TailSym.res, Oblig.all])
      set u2 := dm128TailSym.res.st.toState u1 _ with hu2
      have hreg2 : RegsPreserved divmod128LoopClob u1 u2 := SymState.regsPreserved dm128PresTail u1 _
      refine ⟨u2, 8, 8, by omega, by omega,
        Steps.of_eq (hstPre.trans hstT) (by simp [dm128PreSym.res, dm128TailSym.res])
          (by simp [dm128PreSym.res, dm128TailSym.res]), ?_, ?_, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil dm128MemTail, hmem1]⟩
      · simp only [hu2, SymState.toState_pc, dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval, hu1_7]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1_5, hv_eq]
        rw [Nat.mod_eq_of_lt hvd]
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1_6, hv_eq]
        rw [Nat.div_eq_of_lt hvd, Nat.add_zero]; congr 1; ring
    · have hdv : d ≤ v := by omega
      have hv2d : v < 2 * d := by omega
      have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (63#64 : Word).toNat % 64 = 63 from rfl, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dm128Sub := by
        simpa [dm128Sub] using CodeAt.sub hcode 10 2 (by decide)
      have hstS := symRun_reloc dm128SubSym dm128IndepSub hsubS u1 hu1pc
        (by simp [Result.obligs, dm128SubSym.res, Oblig.all])
      set u1s := dm128SubSym.res.st.toState u1 _ with hu1s
      have hu1spc : u1s.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu1s, SymState.toState_pc, dm128SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hstT := symRun_reloc dm128TailSym dm128IndepTail hsubTail u1s hu1spc
        (by simp [Result.obligs, dm128TailSym.res, Oblig.all])
      set u2 := dm128TailSym.res.st.toState u1s _ with hu2
      have hregS : RegsPreserved divmod128LoopClob u1 u1s := SymState.regsPreserved dm128PresSub u1 _
      have hregT : RegsPreserved divmod128LoopClob u1s u2 := SymState.regsPreserved dm128PresTail u1s _
      have hdiv1 : v / d = 1 := by
        have h1 : v = (v - d) + 1 * d := by omega
        rw [h1, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]
      have hmod1 : v % d = v - d := by
        have h1 : v = (v - d) + d := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hu1s_7 : u1s.getReg .x7 = 1#64 := by simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_7]
      have hu1s_5 : u1s.getReg .x5 = BitVec.ofNat 64 (v - d) := by
        simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval, hu1_5, hu1_12]
        exact bv_ofNat_sub hdv hr1_lt
      have hu1s_6 : u1s.getReg .x6 = BitVec.ofNat 64 (2 * q + 1) := by
        simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval, hu1_6]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
        have h2q : (2 * q) % 2 ^ 64 = 2 * (q % 2 ^ 63) := by
          have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [show (64 : Nat) = 1 + 63 by rfl, pow_add]; simp
          rw [h64, Nat.mul_mod_mul_left]
        have h2q1 : (2 * q + 1) % 2 ^ 64 = 2 * (q % 2 ^ 63) + 1 := by
          have : q % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
          have h1' : 2 * q + 1 = (2 * (q % 2 ^ 63) + 1) + (q / 2 ^ 63) * 2 ^ 64 := by
            have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [show (64 : Nat) = 1 + 63 by rfl, pow_add]; simp
            have := Nat.div_add_mod q (2 ^ 63)
            linarith
          rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
          have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [show (64 : Nat) = 1 + 63 by rfl, pow_add]; simp
          linarith
        rw [h2q, h2q1, Nat.or_comm]
        have hor := nat_lor_eq_add_of_shift (a := 1) (b := q % 2 ^ 63) (k := 1) (by decide)
        simp only [Nat.shiftLeft_eq, pow_one] at hor
        rw [Nat.mul_comm 2 _, hor, Nat.add_comm]
      refine ⟨u2, 10, 10, le_rfl, le_rfl,
        Steps.of_eq (hstPre.trans (hstS.trans hstT))
          (by simp [dm128PreSym.res, dm128SubSym.res, dm128TailSym.res])
          (by simp [dm128PreSym.res, dm128SubSym.res, dm128TailSym.res]), ?_, ?_, ?_,
        hreg1.trans (hregS.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil dm128MemTail, SymState.memEq_of_nil dm128MemSub, hmem1]⟩
      · simp only [hu2, SymState.toState_pc, dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval, hu1s_7]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1s_5, hv_eq, hmod1]
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1s_6, hv_eq, hdiv1]
        congr 1; ring
  | succ rem ih =>
    intro hrem64 r q a0 s hrd hqlt hpc hx5 hx6 hx7 hx10 hx12
    have hd64 : d < 2 ^ 64 := by omega
    have hbit_lt : (a0 >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by simpa using a0.isLt)
    have hr1_lt : 2 * r + a0.toNat / 2 ^ 63 < 2 ^ 64 := by omega
    have hbit_eq : (a0 >>> 63).toNat = a0.toNat / 2 ^ 63 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| (a0 >>> 63) = BitVec.ofNat 64 (2 * r + a0.toNat / 2 ^ 63) := by
      rw [BitVec.or_comm]
      have h1 : a0 >>> 63 = BitVec.ofNat 64 (a0.toNat / 2 ^ 63) := by
        apply BitVec.eq_of_toNat_eq; rw [hbit_eq, bv_ofNat_toNat_of_lt (by omega)]
      rw [h1, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
      congr 1; ring
    have hq_lt64 : q < 2 ^ 64 := lt_of_lt_of_le hqlt (Nat.pow_le_pow_right (by decide) (by omega))
    have h2q_lt : 2 * q + 1 < 2 ^ (64 - rem) := by
      have hpow : 2 ^ (64 - rem) = 2 * 2 ^ (64 - (rem + 1)) := by
        rw [show 64 - rem = 1 + (64 - (rem + 1)) by omega, pow_add]; simp
      omega
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) dm128Pre := by
      simpa [dm128Pre] using CodeAt.sub hcode 4 6 (by decide)
    have hstPre := symRun_reloc dm128PreSym dm128IndepPre hsubPre s hpc
      (by simp [Result.obligs, dm128PreSym.res, Oblig.all])
    set u1 := dm128PreSym.res.st.toState s _ with hu1
    have hreg1 : RegsPreserved divmod128LoopClob s u1 := SymState.regsPreserved dm128PresPre s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dm128MemPre s _
    set v := 2 * r + a0.toNat / 2 ^ 63
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl]
      exact hr1_bv
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (2 * q) := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx6,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hq_lt64, Nat.shiftLeft_eq]
      rw [show 2 * q = q * 2 ^ 1 by ring, BitVec.toNat_ofNat]
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (rem + 2) := by
      simp [hu1, dm128PreSym.res, RegFile.get, E.eval, hx7]
    have hu1_10 : u1.getReg .x10 = a0 <<< 1 := by
      simp [hu1, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx10]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := by rw [hreg1 .x12 (by decide), hx12]
    -- One-bit step relation linking (r, q, a0) to (v % d, 2*q + v / d, a0 <<< 1)
    have hstep_math :
        let r' := v % d
        let q' := 2 * q + v / d
        let val' := r' * 2 ^ (rem + 1) + (a0 <<< 1).toNat / 2 ^ (63 - rem)
        let val  := r * 2 ^ (rem + 2) + a0.toNat / 2 ^ (63 - (rem + 1))
        val' % d = val % d ∧ q' * 2 ^ (rem + 1) + val' / d = q * 2 ^ (rem + 2) + val / d := by
      intro r' q' val' val
      have hsh1 : (a0 <<< 1).toNat = (a0.toNat % 2 ^ 63) * 2 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := by rw [show (64 : Nat) = 63 + 1 by rfl, pow_add]; simp
        rw [h64, Nat.mul_mod_mul_right]
      have hdiv_sh : (a0 <<< 1).toNat / 2 ^ (63 - rem) = (a0.toNat % 2 ^ 63) / 2 ^ (62 - rem) := by
        rw [hsh1]
        have hpow : (2 : Nat) ^ (63 - rem) = 2 ^ (62 - rem) * 2 := by
          rw [show 63 - rem = (62 - rem) + 1 by omega, pow_add]; simp
        rw [hpow, Nat.mul_div_mul_right _ _ (by decide)]
      have ha0_split : a0.toNat / 2 ^ (62 - rem) =
          (a0.toNat / 2 ^ 63) * 2 ^ (rem + 1) + (a0.toNat % 2 ^ 63) / 2 ^ (62 - rem) := by
        have h63 : (2 : Nat) ^ 63 = 2 ^ (rem + 1) * 2 ^ (62 - rem) := by
          rw [← pow_add]; congr 1; omega
        have hsp : a0.toNat = 2 ^ (62 - rem) * (a0.toNat / 2 ^ 63 * 2 ^ (rem + 1)) + a0.toNat % 2 ^ 63 := by
          have := (Nat.div_add_mod a0.toNat (2 ^ 63)).symm
          calc a0.toNat = 2 ^ 63 * (a0.toNat / 2 ^ 63) + a0.toNat % 2 ^ 63 := this
            _ = (2 ^ (rem + 1) * 2 ^ (62 - rem)) * (a0.toNat / 2 ^ 63) + a0.toNat % 2 ^ 63 := by rw [h63]
            _ = 2 ^ (62 - rem) * (a0.toNat / 2 ^ 63 * 2 ^ (rem + 1)) + a0.toNat % 2 ^ 63 := by ring
        conv_lhs => rw [hsp]
        rw [Nat.mul_add_div (by positivity : 0 < 2 ^ (62 - rem))]
      have hval_eq : val = (v / d) * 2 ^ (rem + 1) * d + val' := by
        simp only [val, val', r', show 63 - (rem + 1) = 62 - rem by omega, hdiv_sh]
        rw [ha0_split]
        have hvd := (Nat.div_add_mod v d).symm
        have hpow2 : (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by rw [pow_succ]; ring
        rw [hpow2]
        have hvdef : 2 * r + a0.toNat / 2 ^ 63 = v := rfl
        have hlin : r * (2 * 2 ^ (rem + 1)) + (a0.toNat / 2 ^ 63) * 2 ^ (rem + 1) = v * 2 ^ (rem + 1) := by
          rw [← hvdef]; ring
        calc
          r * (2 * 2 ^ (rem + 1)) + ((a0.toNat / 2 ^ 63) * 2 ^ (rem + 1) + a0.toNat % 2 ^ 63 / 2 ^ (62 - rem))
            = v * 2 ^ (rem + 1) + a0.toNat % 2 ^ 63 / 2 ^ (62 - rem) := by linarith
          _ = (d * (v / d) + v % d) * 2 ^ (rem + 1) + a0.toNat % 2 ^ 63 / 2 ^ (62 - rem) := by rw [← hvd]
          _ = (v / d) * 2 ^ (rem + 1) * d + (v % d * 2 ^ (rem + 1) + a0.toNat % 2 ^ 63 / 2 ^ (62 - rem)) := by ring
      refine ⟨?_, ?_⟩
      · rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_mod_self_right]
      · rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_div_right _ _ hd0]
        simp only [q']
        rw [show (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) by rw [pow_succ]; ring]; ring
    -- Reach dm128_skip (idx 12) with (x5 = v % d, x6 = 2*q + v/d)
    have hreach12 : ∃ u1s : MachineState, ∃ k12 : Nat, k12 ≤ 2 ∧
        Steps image u1 k12 k12 u1s ∧
        u1s.pc = base + BitVec.ofNat 64 (4 * 12) ∧
        u1s.getReg .x5 = BitVec.ofNat 64 (v % d) ∧
        u1s.getReg .x6 = BitVec.ofNat 64 (2 * q + v / d) ∧
        u1s.getReg .x7 = BitVec.ofNat 64 (rem + 2) ∧
        u1s.getReg .x10 = a0 <<< 1 ∧
        u1s.getReg .x12 = BitVec.ofNat 64 d ∧
        RegsPreserved divmod128LoopClob u1 u1s ∧ (∀ a, u1s.getMem a = u1.getMem a) := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
            hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, by omega, Steps.refl u1, hu1pc, ?_, ?_, hu1_7, hu1_10, hu1_12,
          RegsPreserved.refl _ _, fun _ => rfl⟩
        · rw [hu1_5, Nat.mod_eq_of_lt hvd]
        · rw [hu1_6, Nat.div_eq_of_lt hvd, Nat.add_zero]
      · have hdv : d ≤ v := by omega
        have hv2d : v < 2 * d := by omega
        have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
            hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dm128Sub := by
          simpa [dm128Sub] using CodeAt.sub hcode 10 2 (by decide)
        have hstS := symRun_reloc dm128SubSym dm128IndepSub hsubS u1 hu1pc
          (by simp [Result.obligs, dm128SubSym.res, Oblig.all])
        set u1s := dm128SubSym.res.st.toState u1 _ with hu1s
        have hdiv1 : v / d = 1 := by
          have h1 : v = (v - d) + 1 * d := by omega
          rw [h1, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]
        have hmod1 : v % d = v - d := by
          have h1 : v = (v - d) + d := by omega
          conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨u1s, 2, le_rfl, Steps.of_eq hstS rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
          SymState.regsPreserved dm128PresSub u1 _, SymState.memEq_of_nil dm128MemSub u1 _⟩
        · simp only [hu1s, SymState.toState_pc, dm128SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        · simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval,
            hu1_5, hu1_12, hmod1]
          exact bv_ofNat_sub hdv hr1_lt
        · simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval,
            hu1_6, hdiv1]
          have h2q64 : 2 * q + 1 < 2 ^ 64 := lt_of_lt_of_le h2q_lt (Nat.pow_le_pow_right (by decide) (by omega))
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt h2q64]
          have h1 : (1#64 : Word).toNat = 1 := rfl
          rw [h1, Nat.or_comm]
          have hor := nat_lor_eq_add_of_shift (a := 1) (b := q) (k := 1) (by decide)
          simp only [Nat.shiftLeft_eq, pow_one] at hor
          rw [Nat.mul_comm 2 _, hor, Nat.add_comm]
        · simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_7]
        · simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_10]
        · simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_12]
    obtain ⟨u1s, k12, hk12, hst12, hu1spc, hu1s5, hu1s6, hu1s7, hu1s10, hu1s12, hreg12, hmem12⟩ := hreach12
    have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dm128Tail := by
      simpa [dm128Tail] using CodeAt.sub hcode 12 2 (by decide)
    have hstT := symRun_reloc dm128TailSym dm128IndepTail hsubTail u1s hu1spc
      (by simp [Result.obligs, dm128TailSym.res, Oblig.all])
    set u2 := dm128TailSym.res.st.toState u1s _ with hu2
    have hdec : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem + 1) :=
      bv_add_neg_one (by omega)
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu2, SymState.toState_pc, dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1s7, hdec, bne_iff_ne, if_pos hne0]
      exact bv_reloc_off base _ _ _ rfl
    have hq'_lt : 2 * q + v / d < 2 ^ (64 - rem) := by
      have hv2d : v < 2 * d := by omega
      have hdiv_le : v / d ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      omega
    obtain ⟨t, kT, cycT, hkT, hcycT, hstRest, htpc, ht5, ht6, hregT, hmemT⟩ :=
      ih (by omega) (v % d) (2 * q + v / d) (a0 <<< 1) u2 (Nat.mod_lt _ hd0) hq'_lt hu2pc
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s5])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s6])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, BinOp.eval, hu1s7, hdec])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s10])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s12])
    have hregTail : RegsPreserved divmod128LoopClob u1s u2 := SymState.regsPreserved dm128PresTail u1s _
    refine ⟨t, 6 + k12 + 2 + kT, 6 + k12 + 2 + cycT, by omega, by omega,
      Steps.of_eq (hstPre.trans (hst12.trans (hstT.trans hstRest)))
        (by simp [dm128PreSym.res, dm128TailSym.res]; omega)
        (by simp [dm128PreSym.res, dm128TailSym.res]; omega),
      htpc, by rw [ht5, hstep_math.1], by rw [ht6, hstep_math.2],
      hreg1.trans (hreg12.trans (hregTail.trans hregT (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, SymState.memEq_of_nil dm128MemTail, hmem12, hmem1]⟩

theorem divmod128_64_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_divmod_128_64) (s : MachineState) (hpc : s.pc = base)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (ha0 : s.getReg .x10 = lo) (ha1 : s.getReg .x11 = hi) (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    let V : Nat := lo.toNat + hi.toNat * 2 ^ 64
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 648 ∧ cyc ≤ 654 ∧
      Steps image s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 ((V / d) % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((V / d) / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro V
  have hd64 : d < 2 ^ 64 := by omega
  have hdne : BitVec.ofNat 64 d ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hd64] at this; simp at this; omega
  have hsubI : CodeAt image base dm128Init := by
    simpa [dm128Init] using CodeAt.sub hcode 0 4 (by decide)
  have hstI := symRun_reloc dm128InitSym dm128IndepInit hsubI s hpc
    (by simp [Result.obligs, dm128InitSym.res, Oblig.all])
  set u1 := dm128InitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu1, SymState.toState_pc, dm128InitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg1 : RegsPreserved divmod128Clob s u1 := SymState.regsPreserved dm128PresInit s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dm128MemInit s _
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (hi.toNat % d) := by
    simp only [hu1, SymState.toState_getReg, dm128InitSym.res, RegFile.get, E.eval, BinOp.eval, ha1, ha2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hdne, bv_ofNat_toNat_of_lt hd64, bv_ofNat_toNat_of_lt (by have := Nat.mod_lt hi.toNat hd0; omega)]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (hi.toNat / d) := by
    simp only [hu1, SymState.toState_getReg, dm128InitSym.res, RegFile.get, E.eval, BinOp.eval, ha1, ha2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hdne, bv_ofNat_toNat_of_lt hd64, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt)]
  obtain ⟨u2, kL, cycL, hkL, hcycL, hstL, hu2pc, hu2_5, hu2_6, hregL, hmemL⟩ :=
    dm128_loop hcode d hd0 hd63 63 (by decide) (hi.toNat % d) 0 lo u1
      (Nat.mod_lt _ hd0) (by decide) hu1pc hu1_5
      (by simp [hu1, dm128InitSym.res, RegFile.get, E.eval])
      (by simp [hu1, dm128InitSym.res, RegFile.get, E.eval])
      (by simp [hu1, dm128InitSym.res, RegFile.get, E.eval, ha0])
      (by simp [hu1, dm128InitSym.res, RegFile.get, E.eval, ha2])
  -- Connect loop result on `val = (hi % d) * 2^64 + lo` to `V = hi * 2^64 + lo`
  have hval_eq : (hi.toNat % d) * 2 ^ 64 + lo.toNat / 2 ^ 0 = (hi.toNat % d) * 2 ^ 64 + lo.toNat := by
    simp
  have hVsplit : V = (hi.toNat / d) * 2 ^ 64 * d + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by
    have hhi := (Nat.div_add_mod hi.toNat d).symm
    simp only [V]
    calc
      lo.toNat + hi.toNat * 2 ^ 64 = lo.toNat + (d * (hi.toNat / d) + hi.toNat % d) * 2 ^ 64 := by rw [← hhi]
      _ = (hi.toNat / d) * 2 ^ 64 * d + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by ring
  have hval_lt : ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have hmod : hi.toNat % d + 1 ≤ d := Nat.mod_lt _ hd0
    have hmul : (hi.toNat % d + 1) * 2 ^ 64 ≤ d * 2 ^ 64 := Nat.mul_le_mul_right _ hmod
    linarith [lo.isLt]
  have hVmod : V % d = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d := by
    rw [hVsplit, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hVdiv : V / d = (hi.toNat / d) * 2 ^ 64 + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hVsplit, Nat.add_comm, Nat.add_mul_div_right _ _ hd0, Nat.add_comm]
  have hVdiv_mod : (V / d) % 2 ^ 64 = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hVdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hval_lt]
  have hVdiv_hi : (V / d) / 2 ^ 64 = hi.toNat / d := by
    rw [hVdiv, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hval_lt, Nat.zero_add]
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dm128Fin := by
    simpa [dm128Fin] using CodeAt.sub hcode 14 3 (by decide)
  have hstF := symRun_reloc dm128FinSym dm128IndepFin hsubF u2 hu2pc
    (by simp [Result.obligs, dm128FinSym.res, Oblig.all])
  set u3 := dm128FinSym.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu3, SymState.toState_pc, dm128FinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 17 rfl u3 hu3pc
  have hregF : RegsPreserved divmod128Clob u2 u3 := SymState.regsPreserved dm128PresFin u2 _
  have hregL' : RegsPreserved divmod128Clob u1 u2 := fun r hr =>
    hregL r (by intro h; apply hr; simp only [divmod128LoopClob, divmod128Clob, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hregAll := hreg1.trans (hregL'.trans hregF (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 (hi.toNat / d) := by
    rw [hregL .x13 (by decide), hu1_13]
  refine ⟨_, 4 + kL + 4, 10 + cycL + 4, by omega, by omega,
    Steps.of_eq (hstI.trans (hstL.trans (hstF.trans hret)))
      (by simp [dm128InitSym.res, dm128FinSym.res]; omega)
      (by simp [dm128InitSym.res, dm128FinSym.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hVdiv_mod]
    simp only [hu3, SymState.toState_getReg, dm128FinSym.res, RegFile.get, E.eval, hu2_6]
    simp [hval_eq]
  · rw [MachineState.getReg_setPC, hVdiv_hi]
    simp [hu3, dm128FinSym.res, RegFile.get, E.eval, hu2_13]
  · rw [MachineState.getReg_setPC, hVmod]
    simp only [hu3, SymState.toState_getReg, dm128FinSym.res, RegFile.get, E.eval, hu2_5]
    simp [hval_eq]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, SymState.memEq_of_nil dm128MemFin, hmemL, hmem1]

end ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
