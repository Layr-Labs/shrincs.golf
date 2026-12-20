-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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

private theorem dm144PresB1All : regFilePreserved []            dm144B1Sym.res.st.regs   = true := rfl
private theorem dm144PresB2All : regFilePreserved []            dm144B2Sym.res.st.regs   = true := rfl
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
