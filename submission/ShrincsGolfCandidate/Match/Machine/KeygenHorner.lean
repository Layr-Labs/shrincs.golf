import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.S2795.Machine.Field

/-! # Keygen Horner evaluation modulo `S2769.P_F = 135 * 2 ^ 121 - (2 ^ 21 - 1)`

Replaces `Ntt.code` (246w), `resetCode` (2w), `driver` (25w), and `NttBoot.driver` (136w)
in keygen with a 131-word Horner evaluator at `0x1164..0x1370`.
Since `131` is odd, `D = 273 - 131 = 142` is even and `S = 4 * D = 568 = 0x238` is a
multiple of 8, preserving `(0x1604 - S) % 8 = 4` for `FoldKg6.leafCode6`. -/

namespace ShrincsGolfCandidate.S2769.Machine.KeygenHorner

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769 (P_F htRoot htCoefs coefsOf polyAt)
open ShrincsGolfCandidate.S2769.Machine.FieldRun (ret_align)
open ShrincsGolfCandidate.S2769.Machine.TreeField
  (prfCode prfHeader prfCalls prfCost prf_run conversionCode PrfAnswers conversionSteps conversionCycles
   CoefficientsAt CoefficientAt coefBase)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
abbrev PF : Nat := ShrincsGolfCandidate.S2769.P_F
abbrev M21 : Nat := 2 ^ 21 - 1 -- 0x1fffff
abbrev RT3 : Nat := 76816234983112706371170729221570324650
abbrev RT3_LO : Nat := RT3 % 2 ^ 64
abbrev RT3_HI : Nat := RT3 / 2 ^ 64

theorem pf_eq : PF = 135 * 2 ^ 121 - M21 := by
  unfold PF ShrincsGolfCandidate.S2769.P_F M21; omega

theorem rt3_eq : htRoot 3 = RT3 := rfl

theorem rt3_lt : RT3 < PF := by decide

theorem m21_eq : W M21 = 0x1fffff#64 := rfl

/-! ### Code (131 words, placed at `0x1164..0x1370`) -/

def hornerCode : List (BitVec 32) := [
  0x00200db7#32, 0xfffd8d93#32, 0xffe98a37#32, 0xac1a0a13#32, 0x00ca1a13#32, 0xf8fa0a13#32, 0x011a1a13#32, 0xa67a0a13#32,
  0x00ca1a13#32, 0x8aaa0a13#32, 0x000e7ab7#32, 0x291a8a93#32, 0x00da9a93#32, 0x655a8a93#32, 0x00ea9a93#32, 0x329a8a93#32,
  0x00fa9a93#32, 0xb60a8a93#32, 0x00050b37#32, 0x00100b93#32, 0x000b8413#32, 0x00000493#32, 0x00000913#32, 0x20000c13#32,
  0x000469b7#32, 0xec098993#32, 0x0009b503#32, 0x0089b583#32, 0x0109b603#32, 0xfe898993#32, 0x064001ef#32, 0x0009b703#32,
  0x0089b783#32, 0x0109b803#32, 0x00100693#32, 0x0c0000ef#32, 0x000442b7#32, 0xfe5990e3#32, 0x00ab3023#32, 0x00bb3423#32,
  0x00cb3823#32, 0x018b0b13#32, 0x000a0513#32, 0x000a8593#32, 0x00000613#32, 0x028001ef#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0xfffc0c13#32, 0xf80c1ce3#32, 0x001b9b93#32, 0x000402b7#32, 0xf65b9ee3#32, 0x1340006f#32, 0x00050c93#32,
  0x00058d13#32, 0x40c002b3#32, 0x00547533#32, 0x0054f5b3#32, 0x00597633#32, 0x00400213#32, 0x00100693#32, 0x02069693#32,
  0x00000713#32, 0x00000793#32, 0x00000813#32, 0x040000ef#32, 0x020d5693#32, 0x020d1d13#32, 0x020cd293#32, 0x005d6d33#32,
  0x020c9c93#32, 0x00050713#32, 0x00058793#32, 0x00060813#32, 0x00040513#32, 0x00048593#32, 0x00090613#32, 0x010000ef#32,
  0xfff20213#32, 0xfa021ae3#32, 0x00018067#32, 0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60eb3#32,
  0x00e282b3#32, 0x00e2bf33#32, 0x01e30333#32, 0x00730333#32, 0x00733f33#32, 0x00f30333#32, 0x00f33fb3#32, 0x01de0e33#32,
  0x01ee0e33#32, 0x01fe0e33#32, 0x010e0e33#32, 0x007e1e13#32, 0x03935e93#32, 0x01de6e33#32, 0x08700f13#32, 0x03ee58b3#32,
  0x03ee7e33#32, 0x00188893#32, 0x03b88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x00735313#32, 0x01f30333#32,
  0x03935f93#32, 0x01fe0e33#32, 0x00731313#32, 0x00735313#32, 0x01ee3fb3#32, 0xffff8e93#32, 0x01eefeb3#32, 0x41de0e33#32,
  0x41f00fb3#32, 0x01bfffb3#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32, 0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32,
  0x41e305b3#32, 0x41f60633#32, 0x00008067#32]

theorem hornerCode_length : hornerCode.length = 131 := rfl

def muladdCode : List (BitVec 32) := hornerCode.drop 83
def mul129Code : List (BitVec 32) := (hornerCode.drop 55).take 28

theorem muladdCode_length : muladdCode.length = 48 := rfl
theorem mul129Code_length : mul129Code.length = 28 := rfl

/-! ### Arithmetic for `muladd32` modulo `P_F = 135 * 2^121 - (2^21 - 1)` -/

theorem mm_math (V : Nat) (hV : V < PF * 2 ^ 32) :
    let H := V / 2 ^ 121
    let S := H % 135 * 2 ^ 121 + V % 2 ^ 121 + M21 * (H / 135 + 1)
    H < 2 ^ 40 ∧ S / 2 ^ 121 ≤ 135 ∧
    (S / 2 ^ 121 < 135 → V / PF = H / 135 ∧ V % PF = S - M21) ∧
    (¬ S / 2 ^ 121 < 135 → V / PF = H / 135 + 1 ∧ V % PF = S - 135 * 2 ^ 121) := by
  intro H S
  have key : ∀ q r, r < PF → V = PF * q + r → V / PF = q ∧ V % PF = r := fun q r hr h =>
    (Nat.div_mod_unique (by norm_num [PF, ShrincsGolfCandidate.S2769.P_F])).mpr ⟨by rw [h]; ring, hr⟩
  have hH : H < 2 ^ 40 := by simp only [H]; simp only [PF, ShrincsGolfCandidate.S2769.P_F] at hV; omega
  refine ⟨hH, by simp only [S, H, M21] at *; omega, fun h => key _ _ ?_ ?_, fun h => key _ _ ?_ ?_⟩ <;>
    clear key <;> simp only [S, H, PF, ShrincsGolfCandidate.S2769.P_F, M21] at * <;> omega

/-! ### `muladd32` (48 instructions, 72 cycles) -/

private def maA : List (BitVec 32) := muladdCode.take 16
private def maB : List (BitVec 32) := (muladdCode.drop 16).take 7
private def maC : List (BitVec 32) := (muladdCode.drop 23).take 10
private def maD : List (BitVec 32) := (muladdCode.drop 33).take 14
shrincs_block maSymA := symRun {} maA 0x1000#64 30
shrincs_block maSymB := symRun {} maB 0x1000#64 30
shrincs_block maSymC := symRun {} maC 0x1000#64 30
shrincs_block maSymD := symRun {} maD 0x1000#64 30

private theorem maIndA : allPcIndep maA = true := rfl
private theorem maIndB : allPcIndep maB = true := rfl
private theorem maIndC : allPcIndep maC = true := rfl
private theorem maIndD : allPcIndep maD = true := rfl

theorem maA_val (a b c x d e f : Word) (hc : c.toNat ≤ 1) (hf : f.toNat ≤ 1) (hx : x.toNat ≤ 2 ^ 32)
    (s : MachineState) (h10 : s.getReg .x10 = a) (h11 : s.getReg .x11 = b) (h12 : s.getReg .x12 = c)
    (h13 : s.getReg .x13 = x) (h14 : s.getReg .x14 = d) (h15 : s.getReg .x15 = e) (h16 : s.getReg .x16 = f)
    (pc : Word) :
    let V := (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat) * x.toNat +
      (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat)
    let t := maSymA.res.st.toState s pc
    (t.getReg .x5).toNat = V % 2 ^ 64 ∧ (t.getReg .x6).toNat = V / 2 ^ 64 % 2 ^ 64 ∧
      (t.getReg .x28).toNat = V / 2 ^ 128 := by
  intro V t
  simp only [t, SymState.toState_getReg, maSymA.res, RegFile.get, E.eval, BinOp.eval,
    h10, h11, h12, h13, h14, h15, h16]
  have hV : V = a.toNat * x.toNat + 2 ^ 64 * (b.toNat * x.toNat) + 2 ^ 128 * (c.toNat * x.toNat) +
      (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat) := by simp only [V]; ring
  have hp0 : a.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := a.isLt; omega) hx
  have hp1 : b.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := b.isLt; omega) hx
  have hp2 : c.toNat * x.toNat ≤ 1 * 2 ^ 32 := Nat.mul_le_mul hc hx
  have e1 : (a * x).toNat = a.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul a x
  have e2 : (b * x).toNat = b.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul b x
  have e3 : (c * x).toNat = c.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul c x
  have e4 := rv64_mulhu_toNat a x
  have e5 := rv64_mulhu_toNat b x
  clear_value V
  generalize a.toNat * x.toNat = p0 at *
  generalize b.toNat * x.toNat = p1 at *
  generalize c.toNat * x.toNat = p2 at *
  generalize a * x = A at *
  generalize b * x = B at *
  generalize c * x = C at *
  generalize rv64_mulhu a x = Ah at *
  generalize rv64_mulhu b x = Bh at *
  have g1 := BitVec.toNat_add A d
  generalize A + d = u1 at *
  have g2 := sltu_toNat u1 d
  generalize (if u1.ult d = true then (1 : Word) else 0) = k1 at *
  have g3 := BitVec.toNat_add Ah k1
  generalize Ah + k1 = u2 at *
  have g4 := BitVec.toNat_add u2 B
  generalize u2 + B = u3 at *
  have g5 := sltu_toNat u3 B
  generalize (if u3.ult B = true then (1 : Word) else 0) = k2 at *
  have g6 := BitVec.toNat_add u3 e
  generalize u3 + e = u4 at *
  have g7 := sltu_toNat u4 e
  generalize (if u4.ult e = true then (1 : Word) else 0) = k3 at *
  simp only [BitVec.toNat_add]
  have := d.isLt; have := e.isLt
  clear h10 h11 h12 h13 h14 h15 h16
  split_ifs at g2 g5 g7 <;> omega

theorem maB_val (u h : Word) (hu : u.toNat < 2 ^ 33) (s : MachineState)
    (h6 : s.getReg .x6 = h) (h28 : s.getReg .x28 = u) (pc : Word) :
    let H := u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57
    let t := maSymB.res.st.toState s pc
    (t.getReg .x28).toNat = H % 135 ∧ (t.getReg .x17).toNat = H / 135 + 1 ∧ t.getReg .x30 = 135#64 := by
  intro H t
  simp only [t, SymState.toState_getReg, maSymB.res, RegFile.get, E.eval, BinOp.eval, h6, h28]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hO : (u <<< 7 ||| h >>> 57).toNat = H := or57 u h hu
  have hH : H < 2 ^ 40 := by simp only [H]; omega
  rw [BitVec.toNat_add, rv64_remu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide), hO]
  refine ⟨rfl, ?_, trivial⟩
  change (H / 135 + 1) % 2 ^ 64 = _
  omega

theorem maC_val (u h w q : Word) (hu : u.toNat < 135) (hq : q.toNat ≤ 2 ^ 40) (s : MachineState)
    (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h) (h28 : s.getReg .x28 = u)
    (h17 : s.getReg .x17 = q) (h27 : s.getReg .x27 = W M21) (pc : Word) :
    let S := u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + M21 * q.toNat
    let t := maSymC.res.st.toState s pc
    (t.getReg .x5).toNat = S % 2 ^ 64 ∧ (t.getReg .x6).toNat = S / 2 ^ 64 % 2 ^ 57 ∧
      (t.getReg .x28).toNat = S / 2 ^ 121 := by
  intro S t
  simp only [t, SymState.toState_getReg, maSymC.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17, h27]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hm : (q * W M21).toNat = M21 * q.toNat := by
    rw [BitVec.toNat_mul, show (W M21).toNat = M21 from rfl,
      Nat.mod_eq_of_lt (by unfold M21; omega), Nat.mul_comm]
  generalize q * W M21 = Q at *
  have g1 := BitVec.toNat_add w Q
  generalize w + Q = w1 at *
  have g2 := sltu_toNat w1 Q
  generalize (if w1.ult Q = true then (1 : Word) else 0) = k at *
  have g3 : (h <<< 7 >>> 7).toNat = h.toNat % 2 ^ 57 := bv_shl_shr_toNat h 7 (by decide)
  generalize h <<< 7 >>> 7 = h1 at *
  have g4 := BitVec.toNat_add h1 k
  generalize h1 + k = h2 at *
  have g5 : (h2 <<< 7 >>> 7).toNat = h2.toNat % 2 ^ 57 := bv_shl_shr_toNat h2 7 (by decide)
  rw [g5, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hSv : S = u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + M21 * q.toNat := rfl
  clear_value S
  have := w.isLt
  clear h5 h6 h28 h17 h27 g5 hs
  have hw1 := w1.isLt
  have k1 : h2.toNat ≤ 2 ^ 57 := by split_ifs at g2 <;> omega
  have k2 : S = u.toNat * 2 ^ 121 + h2.toNat * 2 ^ 64 + w1.toNat := by split_ifs at g2 <;> omega
  have k3 : S / 2 ^ 64 = u.toNat * 2 ^ 57 + h2.toNat := by omega
  have k4 : S / 2 ^ 121 = S / 2 ^ 64 / 2 ^ 57 := by clear * -; omega
  clear g1 g2 g3 g4 hSv
  rw [k4, k3]
  refine ⟨by omega, by omega, by omega⟩

theorem maD_val (S : Nat) (u h w : Word) (hS : S / 2 ^ 121 ≤ 135) (hS2 : M21 ≤ S)
    (hu : u.toNat = S / 2 ^ 121) (hh : h.toNat = S / 2 ^ 64 % 2 ^ 57) (hw : w.toNat = S % 2 ^ 64)
    (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h) (h28 : s.getReg .x28 = u)
    (h27 : s.getReg .x27 = W M21) (h30 : s.getReg .x30 = 135#64) (pc : Word) :
    let T := if S / 2 ^ 121 < 135 then S - M21 else S - 135 * 2 ^ 121
    let t := maSymD.res.st.toState s pc
    NatRegs t .x10 .x11 .x12 T := by
  intro T t
  simp only [NatRegs, t, SymState.toState_getReg, maSymD.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h27, h30]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hlt : u.ult 135#64 = decide (S / 2 ^ 121 < 135) := by rw [BitVec.ult, hu]; rfl
  have hSw := w.isLt
  clear h5 h6 h28 h27 h30
  have hcl : S = w.toNat + 2 ^ 64 * h.toNat + 2 ^ 121 * u.toNat := by omega
  by_cases hc : S / 2 ^ 121 < 135
  · have hT : T = S - M21 := if_pos hc
    simp only [hlt, hc, decide_true, if_true]
    rw [show ((1 : Word) + 18446744073709551615#64 &&& 135#64) = 0#64 from rfl,
      show ((0#64 - 1 : Word) &&& W M21) = W M21 from rfl, BitVec.sub_zero]
    have g1 := sltu_toNat w (W M21)
    generalize (if w.ult (W M21) = true then (1 : Word) else 0) = k at *
    have g2 : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := or57' u h (by omega)
    generalize h ||| u <<< 57 = X at *
    have g3 := sltu_toNat X k
    generalize (if X.ult k = true then (1 : Word) else 0) = k2 at *
    clear_value T; clear hlt
    rw [show (W M21).toNat = M21 from rfl] at g1
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, show (W M21).toNat = M21 from rfl, BitVec.toNat_ofNat]; unfold M21 at *; omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold M21 at *; split_ifs at g1 <;> omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      unfold M21 at *; split_ifs at g1 g3 <;> omega
  · have hT : T = S - 135 * 2 ^ 121 := if_neg hc
    have hu135 : u = 135#64 := BitVec.eq_of_toNat_eq (by rw [hu]; change _ = 135; omega)
    have hun : u.toNat = 135 := by rw [hu135]; rfl
    simp only [hlt, hc, decide_false, if_false, Bool.false_eq_true]
    rw [show ((0 : Word) + 18446744073709551615#64 &&& 135#64) = 135#64 from rfl,
      show ((0#64 - 0 : Word) &&& W M21) = 0#64 from rfl, hu135,
      show (135#64 - 135#64 : Word) = 0#64 from rfl, show (0#64 : Word) <<< 57 = 0#64 from rfl,
      show (0#64 : Word) >>> 7 = 0#64 from rfl, BitVec.or_zero, BitVec.sub_zero]
    have k0 : ∀ y : Word, (if y.ult 0#64 = true then (1 : Word) else 0) = 0#64 :=
      fun y => if_neg (by simp [BitVec.ult])
    rw [k0, k0, BitVec.sub_zero]
    clear_value T
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; change 0 = _; omega

theorem muladd32_spec {image : Image} {b : Word} (hc : CodeAt image b muladdCode) (s : MachineState)
    (hpc : s.pc = b) (acc x c : Nat)
    (hacc : acc < PF) (hx : x ≤ 2 ^ 32) (hcP : c < PF) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = W x)
    (hcr : NatRegs s .x14 .x15 .x16 c) (h27 : s.getReg .x27 = W M21) :
    ∃ t, Steps image s 48 72 t ∧ Ret s t mulmodClob [] ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % PF) := by
  have hP : PF < 2 ^ 129 := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have hV : acc * x + c < PF * 2 ^ 32 := by
    rcases Nat.lt_or_ge x (2 ^ 32) with h | h
    · have := Nat.mul_le_mul (show acc ≤ PF - 1 by omega) (show x ≤ 2 ^ 32 - 1 by omega)
      simp only [PF, ShrincsGolfCandidate.S2769.P_F] at *; omega
    · obtain rfl : x = 2 ^ 32 := le_antisymm hx h
      have := hcx rfl; simp only [PF, ShrincsGolfCandidate.S2769.P_F] at *; omega
  obtain ⟨hH, hS, hm1, hm2⟩ := mm_math _ hV
  have n3 : ∀ y < 2 ^ 129, (W y).toNat + 2 ^ 64 * (W (y / 2 ^ 64)).toNat +
      2 ^ 128 * (W (y / 2 ^ 128)).toNat = y ∧ (W (y / 2 ^ 128)).toNat ≤ 1 :=
    fun y hy => by simp only [W, BitVec.toNat_ofNat]; omega
  have na := n3 acc (by omega)
  have nc := n3 c (by omega)
  have nx : (W x).toNat = x := bv_ofNat_toNat_of_lt (by omega)
  have s1 := symRun_reloc maSymA maIndA
    (by have h := CodeAt.sub hc 0 16 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h)
    s hpc (by simp [Result.obligs, maSymA.res, Oblig.all])
  have v1 := maA_val _ _ _ _ _ _ _ na.2 nc.2 (by rw [nx]; exact hx) s ha.1 ha.2.1 ha.2.2 h13 hcr.1 hcr.2.1 hcr.2.2
    (maSymA.res.pc.eval s + (b - 0x1000#64))
  simp only [na.1, nc.1, nx] at v1
  have r1 : RegsPreserved mulmodClob s (maSymA.res.st.toState s (maSymA.res.pc.eval s + (b - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := maSymA.res.st) rfl s (maSymA.res.pc.eval s + (b - 0x1000#64))
  have p1 : (maSymA.res.st.toState s (maSymA.res.pc.eval s + (b - 0x1000#64))).pc = b + BitVec.ofNat 64 (4 * 16) :=
    bv_reloc_eq b _ _ rfl
  generalize maSymA.res.st.toState s (maSymA.res.pc.eval s + (b - 0x1000#64)) = t1 at *
  generalize hVd : acc * x + c = V at *
  have s2 := symRun_reloc maSymB maIndB (CodeAt.sub hc 16 7 (by decide)) t1 p1
    (by simp [Result.obligs, maSymB.res, Oblig.all])
  generalize hq2 : maSymB.res.pc.eval t1 + (b + BitVec.ofNat 64 (4 * 16) - 0x1000#64) = q2 at *
  have v2 := maB_val _ _ (by rw [v1.2.2]; simp only [PF, ShrincsGolfCandidate.S2769.P_F] at hV; omega) t1 rfl rfl q2
  have r2 : RegsPreserved mulmodClob t1 (maSymB.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
  have w2 : (maSymB.res.st.toState t1 q2).getReg .x5 = t1.getReg .x5 ∧
      (maSymB.res.st.toState t1 q2).getReg .x6 = t1.getReg .x6 := ⟨rfl, rfl⟩
  have m2 := SymState.memEq_of_nil (st := maSymB.res.st) rfl t1 q2
  have p2 : (maSymB.res.st.toState t1 q2).pc = b + BitVec.ofNat 64 (4 * 23) :=
    hq2.symm.trans (bv_reloc_off b _ _ _ (by simp [maSymB.res, E.eval]))
  generalize maSymB.res.st.toState t1 q2 = t2 at *
  have hHv : (t1.getReg .x28).toNat * 2 ^ 7 + (t1.getReg .x6).toNat / 2 ^ 57 = V / 2 ^ 121 := by
    rw [v1.2.2, v1.2.1]; clear * -; omega
  simp only [hHv] at v2
  have s3 := symRun_reloc maSymC maIndC (CodeAt.sub hc 23 10 (by decide)) t2 p2
    (by simp [Result.obligs, maSymC.res, Oblig.all])
  generalize hq3 : maSymC.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64) = q3 at *
  have t2_27 : t2.getReg .x27 = W M21 := (r2 .x27 (by decide)).trans ((r1 .x27 (by decide)).trans h27)
  have v3 := maC_val _ _ _ _ (by rw [v2.1]; exact Nat.mod_lt _ (by decide)) (by rw [v2.2.1]; omega)
    t2 rfl rfl rfl rfl t2_27 q3
  have r3 : RegsPreserved mulmodClob t2 (maSymC.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have w3 : (maSymC.res.st.toState t2 q3).getReg .x30 = t2.getReg .x30 := rfl
  have m3 := SymState.memEq_of_nil (st := maSymC.res.st) rfl t2 q3
  have p3 : (maSymC.res.st.toState t2 q3).pc = b + BitVec.ofNat 64 (4 * 33) :=
    hq3.symm.trans (bv_reloc_off b _ _ _ (by simp [maSymC.res, E.eval]))
  generalize maSymC.res.st.toState t2 q3 = t3 at *
  have hSv : (t2.getReg .x28).toNat * 2 ^ 121 + ((t2.getReg .x5).toNat + 2 ^ 64 * ((t2.getReg .x6).toNat % 2 ^ 57)) +
      M21 * (t2.getReg .x17).toNat =
      V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + M21 * (V / 2 ^ 121 / 135 + 1) := by
    rw [w2.1, w2.2, v2.1, v2.2.1, v1.1, v1.2.1,
      show V % 2 ^ 121 = V % 2 ^ 64 + 2 ^ 64 * (V / 2 ^ 64 % 2 ^ 64 % 2 ^ 57) by clear * -; omega]
  obtain ⟨S, hSd⟩ : ∃ S, V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + M21 * (V / 2 ^ 121 / 135 + 1) = S := ⟨_, rfl⟩
  rw [hSd] at hS hm1 hm2 hSv
  simp only [hSv] at v3
  have s4 := symRun_reloc maSymD maIndD (CodeAt.sub hc 33 14 (by decide)) t3 p3
    (by simp [Result.obligs, maSymD.res, Oblig.all])
  generalize hq4 : maSymD.res.pc.eval t3 + (b + BitVec.ofNat 64 (4 * 33) - 0x1000#64) = q4 at *
  have t3_27 : t3.getReg .x27 = W M21 := (r3 .x27 (by decide)).trans t2_27
  have v4 := maD_val S _ _ _ hS (by rw [← hSd]; unfold M21; clear * -; omega) v3.2.2 v3.2.1 v3.1
    t3 rfl rfl rfl t3_27 (w3.trans v2.2.2) q4
  have r4 : RegsPreserved mulmodClob t3 (maSymD.res.st.toState t3 q4) := SymState.regsPreserved rfl t3 _
  have m4 := SymState.memEq_of_nil (st := maSymD.res.st) rfl t3 q4
  have p4 : (maSymD.res.st.toState t3 q4).pc = b + BitVec.ofNat 64 (4 * 47) :=
    hq4.symm.trans (bv_reloc_off b _ _ _ (by simp [maSymD.res, E.eval]))
  generalize maSymD.res.st.toState t3 q4 = t4 at *
  have s5 := Steps.of_ret hc 47 rfl t4 p4
  have hid : ∀ r ∈ mulmodClob, r ∈ mulmodClob := fun _ h => h
  have hr := ((r1.trans r2 hid hid).trans r3 hid hid).trans r4 hid hid
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).trans s5 |>.of_eq rfl rfl,
    ⟨?_, fun r h => MachineState.getReg_setPC.trans (hr r h), fun a _ => ?_⟩, ?_⟩
  · change t4.getReg .x1 &&& ~~~1#64 = _
    rw [hr .x1 (by decide)]
  · exact (((m4 a).trans (m3 a)).trans (m2 a)).trans (m1 a)
  · have hT : (if S / 2 ^ 121 < 135 then S - M21 else S - 135 * 2 ^ 121) = V % PF := by
      split_ifs with h
      · exact (hm1 h).2.symm
      · exact (hm2 h).2.symm
    simp only [hT] at v4
    simpa only [NatRegs, MachineState.getReg_setPC] using v4

theorem maCall {image : Image} {b target : Word} (hc : CodeAt image b muladdCode)
    {s : MachineState} {imm : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 imm)))
    (ht : s.pc + signExtend21 imm = b) (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hret : target = s.pc + 4#64)
    (acc x c : Nat) (hacc : acc < PF) (hx : x ≤ 2 ^ 32) (hcP : c < PF)
    (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = W x)
    (hcr : NatRegs s .x14 .x15 .x16 c) (h27 : s.getReg .x27 = W M21) :
    ∃ t, Steps image s 49 73 t ∧ t.pc = target ∧
      RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % PF) := by
  let u := (s.setReg .x1 (s.pc + 4#64)).setPC b
  have su : Steps image s 1 1 u := by
    have hs : ordinaryStep s (.base (.JAL .x1 imm)) = some u := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ht, u]
    exact Steps.step hf hs (Steps.refl _)
  have ku : ∀ r, r ≠ .x1 → u.getReg r = s.getReg r := fun r hr =>
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr))
  obtain ⟨t, st, ⟨tp, tr, tm⟩, res⟩ := muladd32_spec hc u rfl acc x c hacc hx hcP hcx
    ⟨(ku _ (by decide)).trans ha.1, (ku _ (by decide)).trans ha.2.1, (ku _ (by decide)).trans ha.2.2⟩
    ((ku _ (by decide)).trans h13)
    ⟨(ku _ (by decide)).trans hcr.1, (ku _ (by decide)).trans hcr.2.1, (ku _ (by decide)).trans hcr.2.2⟩
    ((ku _ (by decide)).trans h27)
  refine ⟨t, (su.trans st).of_eq rfl rfl, ?_, ?_, fun a => (tm a (by simp)).trans MachineState.getMem_setPC, res⟩
  · rw [tp, hret]
    change ((s.setReg .x1 (s.pc + 4#64)).getReg .x1) &&& ~~~1#64 = _
    rw [MachineState.getReg_setReg_eq (by decide)]
    exact hal
  · intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by simp [h])
    have h2 : r ∉ mulmodClob := fun h => hr (by simp [h])
    exact (tr r h2).trans (ku r h1)

/-! ### `mul129` (28 instructions, 112-bit + 1-bit loop via 4 × 32-bit Horner rounds) -/

def mul129Clob : List Reg :=
  [.x1, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x26, .x28, .x29, .x30, .x31]

private def m129Init : List (BitVec 32) := mul129Code.take 7
private def m129PrepA : List (BitVec 32) := (mul129Code.drop 7).take 5
private def m129PrepB : List (BitVec 32) := (mul129Code.drop 13).take 11
private def m129Step : List (BitVec 32) := (mul129Code.drop 25).take 2
shrincs_block m129InitSym := symRun {} m129Init 0x1000#64 7
shrincs_block m129PrepASym := symRun {} m129PrepA 0x1000#64 5
shrincs_block m129PrepBSym := symRun {} m129PrepB 0x1000#64 11
shrincs_block m129StepSym := symRun {} m129Step 0x1000#64 2

private theorem m129IndInit : allPcIndep m129Init = true := rfl
private theorem m129IndPrepA : allPcIndep m129PrepA = true := rfl
private theorem m129IndPrepB : allPcIndep m129PrepB = true := rfl
private theorem m129IndStep : allPcIndep m129Step = true := rfl

/-- One 32-bit MSB-first chunk step of `mul129`: `T ← (b * (a128 / 2^96) + T * 2^32) % PF`, `a128 ← (a128 * 2^32) % 2^128`. -/
def mulStep (b T a128 : Nat) : Nat → Nat
  | 0 => T
  | k + 1 =>
    let T' := (b * (a128 / 2 ^ 96) + (T * 2 ^ 32) % PF) % PF
    mulStep b T' ((a128 * 2 ^ 32) % 2 ^ 128) k

theorem mulStep_four (b a2 a128 : Nat) (_ha : a128 < 2 ^ 128) :
    mulStep b ((a2 * b) % PF) a128 4 = ((a128 + 2 ^ 128 * a2) * b) % PF := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have decomp : a128 =
      a128 / 2 ^ 96 * 2 ^ 96 + (a128 / 2 ^ 64 % 2 ^ 32) * 2 ^ 64 +
      (a128 / 2 ^ 32 % 2 ^ 32) * 2 ^ 32 + a128 % 2 ^ 32 := by omega
  have hmod1 : ∀ n, n * 2 ^ 32 % 2 ^ 128 = (n % 2 ^ 96) * 2 ^ 32 := fun n => by
    rw [show (2 : Nat) ^ 128 = 2 ^ 96 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
  have c1 : a128 * 2 ^ 32 % 2 ^ 128 / 2 ^ 96 = a128 / 2 ^ 64 % 2 ^ 32 := by
    rw [hmod1, show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]; omega
  have c2 : a128 * 2 ^ 32 % 2 ^ 128 * 2 ^ 32 % 2 ^ 128 / 2 ^ 96 = a128 / 2 ^ 32 % 2 ^ 32 := by
    rw [hmod1, hmod1, show (a128 % 2 ^ 96) * 2 ^ 32 % 2 ^ 96 = (a128 % 2 ^ 64) * 2 ^ 32 by
      rw [show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right,
        Nat.mod_mod_of_dvd a128 (by decide)]]
    rw [show (a128 % 2 ^ 64) * 2 ^ 32 * 2 ^ 32 = (a128 % 2 ^ 64) * 2 ^ 64 by ring,
      show (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 64 by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]; omega
  have c3 : a128 * 2 ^ 32 % 2 ^ 128 * 2 ^ 32 % 2 ^ 128 * 2 ^ 32 % 2 ^ 128 / 2 ^ 96 = a128 % 2 ^ 32 := by
    rw [hmod1, hmod1, hmod1,
      show (a128 % 2 ^ 96) * 2 ^ 32 % 2 ^ 96 = (a128 % 2 ^ 64) * 2 ^ 32 by
        rw [show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right,
          Nat.mod_mod_of_dvd a128 (by decide)],
      show (a128 % 2 ^ 64) * 2 ^ 32 * 2 ^ 32 % 2 ^ 96 = (a128 % 2 ^ 32) * 2 ^ 64 by
        rw [show (a128 % 2 ^ 64) * 2 ^ 32 * 2 ^ 32 = (a128 % 2 ^ 64) * 2 ^ 64 by ring,
          show (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 64 by norm_num, Nat.mul_mod_mul_right,
          Nat.mod_mod_of_dvd a128 (by decide)],
      show (a128 % 2 ^ 32) * 2 ^ 64 * 2 ^ 32 = (a128 % 2 ^ 32) * 2 ^ 96 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  simp only [mulStep, c1, c2, c3]
  have hnorm : ∀ x y, (x + y % PF) % PF = (x + y) % PF := fun x y => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmul : ∀ x y, (x % PF * y) % PF = (x * y) % PF := fun x y => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmulR : ∀ x y, (x * (y % PF)) % PF = (x * y) % PF := fun x y => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  simp only [hnorm, hmul]
  apply Eq.symm
  conv_lhs => rw [decomp]
  congr 1
  ring

private theorem shift_top32 (a0 a1 : Word) :
    (a1 >>> 32).toNat = (a0.toNat + 2 ^ 64 * a1.toNat) / 2 ^ 96 ∧
    (a1 <<< 32 ||| a0 >>> 32).toNat = ((a0.toNat + 2 ^ 64 * a1.toNat) * 2 ^ 32 / 2 ^ 64) % 2 ^ 64 ∧
    (a0 <<< 32).toNat = ((a0.toNat + 2 ^ 64 * a1.toNat) * 2 ^ 32) % 2 ^ 64 := by
  have h0 := a0.isLt; have h1 := a1.isLt
  have o1 : (a1 <<< 32 ||| a0 >>> 32).toNat = (a1.toNat % 2 ^ 32) * 2 ^ 32 + a0.toNat / 2 ^ 32 := by
    have hh : a0.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    have hl := nat_lor_eq_add_of_shift (b := a1.toNat % 2 ^ 32) hh
    rw [Nat.shiftLeft_eq] at hl
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.or_comm]
    have hm : a1.toNat * 2 ^ 32 % 2 ^ 64 = a1.toNat % 2 ^ 32 * 2 ^ 32 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
    rw [hm, hl, Nat.add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · rw [o1]; omega
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem m129PrepB_run {image : Image} {base : Word}
    (h129 : CodeAt image base mul129Code)
    (b T a128 : Nat) (ha : a128 < 2 ^ 128)
    (t1 : MachineState) (p1 : t1.pc = base + BitVec.ofNat 64 (4 * 13))
    (hb_1 : NatRegs t1 .x8 .x9 .x18 b)
    (hT'_1 : NatRegs t1 .x10 .x11 .x12 ((T * 2 ^ 32) % PF))
    (h25_1 : t1.getReg .x25 = W a128) (h26_1 : t1.getReg .x26 = W (a128 / 2 ^ 64)) :
    ∃ tB, Steps image t1 11 11 tB ∧ tB.pc = base + 96#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x25, .x26] t1 tB ∧
      (∀ p, tB.getMem p = t1.getMem p) ∧
      tB.getReg .x13 = W (a128 / 2 ^ 96) ∧
      tB.getReg .x25 = W ((a128 * 2 ^ 32) % 2 ^ 128) ∧
      tB.getReg .x26 = W (((a128 * 2 ^ 32) % 2 ^ 128) / 2 ^ 64) ∧
      NatRegs tB .x10 .x11 .x12 b ∧
      NatRegs tB .x14 .x15 .x16 ((T * 2 ^ 32) % PF) := by
  have hs32 := shift_top32 (W a128) (W (a128 / 2 ^ 64))
  have ha_sum : (W a128).toNat + 2 ^ 64 * (W (a128 / 2 ^ 64)).toNat = a128 := by
    simp only [W, BitVec.toNat_ofNat]; omega
  rw [ha_sum] at hs32
  have sB := symRun_reloc m129PrepBSym m129IndPrepB (CodeAt.sub h129 13 11 (by decide)) t1 p1
    (by simp [Result.obligs, m129PrepBSym.res, Oblig.all])
  have pB : (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))).pc = base + 96#64 :=
    bv_reloc_off base 52 _ 96 (by simp [m129PrepBSym.res, E.eval])
  have rB : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x25, .x26] t1
      (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))) :=
    SymState.regsPreserved rfl t1 _
  have mB : ∀ p, (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))).getMem p = t1.getMem p :=
    SymState.memEq_of_nil rfl t1 _
  have h13_B : (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))).getReg .x13 = W (a128 / 2 ^ 96) := by
    apply BitVec.eq_of_toNat_eq
    simp only [SymState.toState_getReg, m129PrepBSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h26_1, show (32#64 : Word).toNat % 64 = 32 from rfl, hs32.1, bv_ofNat_toNat_of_lt (by omega)]
  have h25_B : (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))).getReg .x25 = W ((a128 * 2 ^ 32) % 2 ^ 128) := by
    apply BitVec.eq_of_toNat_eq
    simp only [SymState.toState_getReg, m129PrepBSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h25_1, show (32#64 : Word).toNat % 64 = 32 from rfl, hs32.2.2]
    rw [W, BitVec.toNat_ofNat]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 128))).symm
  have h26_B : (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))).getReg .x26 = W (((a128 * 2 ^ 32) % 2 ^ 128) / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [SymState.toState_getReg, m129PrepBSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h25_1, h26_1, show (32#64 : Word).toNat % 64 = 32 from rfl, hs32.2.1]
    rw [W, BitVec.toNat_ofNat]
    have hq : (a128 * 2 ^ 32) % (2 ^ 64 * 2 ^ 64) / 2 ^ 64 = (a128 * 2 ^ 32 / 2 ^ 64) % 2 ^ 64 :=
      Nat.mod_mul_left_div_self (a128 * 2 ^ 32) (2 ^ 64) (2 ^ 64)
    have hlt64 : (a128 * 2 ^ 32 / 2 ^ 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, hq, Nat.mod_eq_of_lt hlt64]
  have hb_B : NatRegs (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))) .x10 .x11 .x12 b := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [SymState.toState_getReg, m129PrepBSym.res, RegFile.get, E.eval]
    · exact hb_1.1
    · exact hb_1.2.1
    · exact hb_1.2.2
  have hT'_B : NatRegs (m129PrepBSym.res.st.toState t1 (m129PrepBSym.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))) .x14 .x15 .x16 ((T * 2 ^ 32) % PF) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [SymState.toState_getReg, m129PrepBSym.res, RegFile.get, E.eval]
    · exact hT'_1.1
    · exact hT'_1.2.1
    · exact hT'_1.2.2
  exact ⟨_, sB, pB, rB, mB, h13_B, h25_B, h26_B, hb_B, hT'_B⟩

private theorem mul_step_run {image : Image} {base ma : Word}
    (h129 : CodeAt image base mul129Code) (hma : CodeAt image ma muladdCode)
    (hrel : ma = base + 112#64) (b : Nat) (hb : b < PF)
    (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4) (T a128 : Nat) (hT : T < PF) (ha : a128 < 2 ^ 128)
    (s : MachineState) (hpc : s.pc = base + 28#64)
    (h4 : s.getReg .x4 = W k) (hT_r : NatRegs s .x10 .x11 .x12 T)
    (hb_r : NatRegs s .x8 .x9 .x18 b) (h27 : s.getReg .x27 = W M21)
    (h25 : s.getReg .x25 = W a128) (h26 : s.getReg .x26 = W (a128 / 2 ^ 64)) :
    ∃ t, Steps image s 116 164 t ∧
      t.pc = (if k = 1 then base + 108#64 else base + 28#64) ∧
      RegsPreserved mul129Clob s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x4 = W (k - 1) ∧
      NatRegs t .x10 .x11 .x12 ((b * (a128 / 2 ^ 96) + (T * 2 ^ 32) % PF) % PF) ∧
      t.getReg .x25 = W ((a128 * 2 ^ 32) % 2 ^ 128) ∧
      t.getReg .x26 = W (((a128 * 2 ^ 32) % 2 ^ 128) / 2 ^ 64) := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have sA := symRun_reloc m129PrepASym m129IndPrepA (CodeAt.sub h129 7 5 (by decide)) s hpc
    (by simp [Result.obligs, m129PrepASym.res, Oblig.all])
  have pA : (m129PrepASym.res.st.toState s (m129PrepASym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))).pc = base + 48#64 :=
    bv_reloc_off base 28 _ 48 (by simp [m129PrepASym.res, E.eval])
  have rA : RegsPreserved [.x13, .x14, .x15, .x16] s (m129PrepASym.res.st.toState s (m129PrepASym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have mA : ∀ p, (m129PrepASym.res.st.toState s (m129PrepASym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))).getMem p = s.getMem p :=
    SymState.memEq_of_nil rfl s _
  have h13_A : (m129PrepASym.res.st.toState s (m129PrepASym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))).getReg .x13 = W (2 ^ 32) := by
    simp only [SymState.toState_getReg, m129PrepASym.res, RegFile.get, E.eval]; rfl
  have h0_A : NatRegs (m129PrepASym.res.st.toState s (m129PrepASym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))) .x14 .x15 .x16 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [SymState.toState_getReg, m129PrepASym.res, RegFile.get, E.eval] <;> rfl
  generalize m129PrepASym.res.st.toState s (m129PrepASym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64)) = tA at *
  have f1 : fetch image tA = some (.base (.JAL .x1 64#21)) :=
    (CodeAt.fetch_at h129 12 _ rfl tA pA).trans rfl
  obtain ⟨t1, st1, p1, r1, m1, v1⟩ := maCall hma f1
    (by rw [pA, hrel, BitVec.add_assoc]; rfl) (by rw [pA, BitVec.add_assoc]; exact ret_align h129.2.1 13) rfl
    T (2 ^ 32) 0 hT le_rfl hP (fun _ => Nat.two_pow_pos 32)
    ⟨(rA _ (by decide)).trans hT_r.1, (rA _ (by decide)).trans hT_r.2.1, (rA _ (by decide)).trans hT_r.2.2⟩
    h13_A h0_A ((rA _ (by decide)).trans h27)
  rw [pA, BitVec.add_assoc] at p1
  have r_s1 : RegsPreserved ((.x1 :: mulmodClob) ++ [.x13, .x14, .x15, .x16]) s t1 :=
    rA.trans r1 (by decide) (by decide)
  have hv1' : NatRegs t1 .x10 .x11 .x12 ((T * 2 ^ 32) % PF) := by simpa only [Nat.add_zero] using v1
  obtain ⟨tB, sB, pB, rB, mB, h13_B, h25_B, h26_B, hb_B, hT'_B⟩ := m129PrepB_run h129 b T a128 ha t1 p1
    ⟨(r_s1 .x8 (by decide)).trans hb_r.1, (r_s1 .x9 (by decide)).trans hb_r.2.1,
      (r_s1 .x18 (by decide)).trans hb_r.2.2⟩
    hv1' ((r_s1 .x25 (by decide)).trans h25) ((r_s1 .x26 (by decide)).trans h26)
  have f2 : fetch image tB = some (.base (.JAL .x1 16#21)) :=
    (CodeAt.fetch_at h129 24 _ rfl tB pB).trans rfl
  obtain ⟨t2, st2, p2, r2, m2, v2⟩ := maCall hma f2
    (by rw [pB, hrel, BitVec.add_assoc]; rfl) (by rw [pB, BitVec.add_assoc]; exact ret_align h129.2.1 25) rfl
    b (a128 / 2 ^ 96) ((T * 2 ^ 32) % PF) hb (by omega) (Nat.mod_lt _ hP) (fun h => absurd h (by omega))
    hb_B h13_B hT'_B ((rB _ (by decide)).trans ((r_s1 .x27 (by decide)).trans h27))
  rw [pB, BitVec.add_assoc] at p2
  have sS := symRun_reloc m129StepSym m129IndStep (CodeAt.sub h129 25 2 (by decide)) t2 p2
    (by simp [Result.obligs, m129StepSym.res, Oblig.all])
  have rS : RegsPreserved [.x4] t2 (m129StepSym.res.st.toState t2 (m129StepSym.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) :=
    SymState.regsPreserved rfl t2 _
  have mS : ∀ p, (m129StepSym.res.st.toState t2 (m129StepSym.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))).getMem p = t2.getMem p :=
    SymState.memEq_of_nil rfl t2 _
  have h4_2 : t2.getReg .x4 = W k :=
    (r2 .x4 (by decide)).trans ((rB .x4 (by decide)).trans ((r_s1 .x4 (by decide)).trans h4))
  have h4_3 : (m129StepSym.res.st.toState t2 (m129StepSym.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))).getReg .x4 = W (k - 1) := by
    simp only [SymState.toState_getReg, m129StepSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h4_2]; apply BitVec.eq_of_toNat_eq
    have hm1 : (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat]; omega
  have p3 : (m129StepSym.res.st.toState t2 (m129StepSym.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))).pc =
      (if k = 1 then base + 108#64 else base + 28#64) := by
    rw [SymState.toState_pc]
    simp only [m129StepSym.res, E.eval, BinOp.eval, CmpOp.eval, h4_2]
    have e : (W k + 18446744073709551615#64 != 0#64) = !decide (k = 1) := by
      have hk1 : W k + 18446744073709551615#64 = W (k - 1) := by
        apply BitVec.eq_of_toNat_eq
        have hm1 : (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat]; omega
      rw [hk1]
      by_cases h1 : k = 1
      · simp [h1]
      · simp only [h1, decide_false, Bool.not_false]
        have hne : W (k - 1) ≠ 0#64 := by
          intro eq
          have := congrArg BitVec.toNat eq
          change (k - 1) % 2 ^ 64 = 0 at this; omega
        simp [hne]
    by_cases h1 : k = 1
    · rw [if_pos h1, show (W k + 18446744073709551615#64 != 0#64) = false by rw [e, h1]; decide]
      exact bv_reloc_off base 100 _ 108 (by simp)
    · rw [if_neg h1, show (W k + 18446744073709551615#64 != 0#64) = true by rw [e]; simp [h1]]
      exact bv_reloc_off base 100 _ 28 (by simp)
  generalize m129StepSym.res.st.toState t2 (m129StepSym.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64)) = t3 at *
  have r_all : RegsPreserved mul129Clob s t3 :=
    (((r_s1.trans (c := mul129Clob) rB (by decide) (by decide)).trans
      (c := mul129Clob) r2 (by decide) (by decide)).trans
      (c := mul129Clob) rS (by decide) (by decide))
  refine ⟨t3, ((((sA.trans st1).trans sB).trans st2).trans sS).of_eq
      (by change 5 + 49 + 11 + 49 + 2 = 116; norm_num)
      (by change 5 + 73 + 11 + 73 + 2 = 164; norm_num),
    p3, r_all, fun p => (mS p).trans ((m2 p).trans ((mB p).trans ((m1 p).trans (mA p)))), h4_3,
    ⟨(rS _ (by decide)).trans v2.1, (rS _ (by decide)).trans v2.2.1, (rS _ (by decide)).trans v2.2.2⟩,
    (rS _ (by decide)).trans ((r2 _ (by decide)).trans h25_B),
    (rS _ (by decide)).trans ((r2 _ (by decide)).trans h26_B)⟩

private theorem mul_loop_run {image : Image} {base ma : Word}
    (h129 : CodeAt image base mul129Code) (hma : CodeAt image ma muladdCode)
    (hrel : ma = base + 112#64) (b : Nat) (hb : b < PF)
    (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4) (T a128 : Nat) (hT : T < PF) (ha : a128 < 2 ^ 128)
    (s : MachineState) (hpc : s.pc = base + 28#64)
    (h4 : s.getReg .x4 = W k) (hT_r : NatRegs s .x10 .x11 .x12 T)
    (hb_r : NatRegs s .x8 .x9 .x18 b) (h27 : s.getReg .x27 = W M21)
    (h25 : s.getReg .x25 = W a128) (h26 : s.getReg .x26 = W (a128 / 2 ^ 64)) :
    ∃ t, Steps image s (116 * k) (164 * k) t ∧ t.pc = base + 108#64 ∧
      RegsPreserved mul129Clob s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      NatRegs t .x10 .x11 .x12 (mulStep b T a128 k) := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  induction k generalizing T a128 s with
  | zero => omega
  | succ k ih =>
    obtain ⟨t1, st1, p1, r1, m1, h4_1, v1, h25_1, h26_1⟩ :=
      mul_step_run h129 hma hrel b hb (k + 1) hk T a128 hT ha s hpc h4 hT_r hb_r h27 h25 h26
    cases k with
    | zero =>
      simp only [↓reduceIte] at p1
      exact ⟨t1, st1.of_eq (by norm_num) (by norm_num), p1, r1, m1, v1⟩
    | succ k' =>
      have hne : k' + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte] at p1
      obtain ⟨t2, st2, p2, r2, m2, v2⟩ := ih (by omega)
        ((b * (a128 / 2 ^ 96) + (T * 2 ^ 32) % PF) % PF) ((a128 * 2 ^ 32) % 2 ^ 128)
        (Nat.mod_lt _ hP) (Nat.mod_lt _ (Nat.two_pow_pos 128)) t1 p1 h4_1 v1
        ⟨(r1 .x8 (by decide)).trans hb_r.1, (r1 .x9 (by decide)).trans hb_r.2.1,
          (r1 .x18 (by decide)).trans hb_r.2.2⟩
        ((r1 .x27 (by decide)).trans h27) h25_1 h26_1
      exact ⟨t2, (st1.trans st2).of_eq (by omega) (by omega), p2,
        r1.trans (c := mul129Clob) r2 (by decide) (by decide), fun p => (m2 p).trans (m1 p), v2⟩

theorem mul129_call {image : Image} {base ma target : Word}
    (h129 : CodeAt image base mul129Code) (hma : CodeAt image ma muladdCode)
    (hrel : ma = base + 112#64) {s : MachineState} {imm : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x3 imm)))
    (ht : s.pc + signExtend21 imm = base) (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hret : target = s.pc + 4#64)
    (a b : Nat) (ha : a < PF) (hb : b < PF)
    (ha_r : NatRegs s .x10 .x11 .x12 a) (hb_r : NatRegs s .x8 .x9 .x18 b)
    (h27 : s.getReg .x27 = W M21) :
    ∃ t, Steps image s 473 665 t ∧ t.pc = target ∧
      RegsPreserved (.x3 :: mul129Clob) s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      NatRegs t .x10 .x11 .x12 ((a * b) % PF) := by
  have hP : PF < 2 ^ 129 := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have hP0 : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  let u := (s.setReg .x3 (s.pc + 4#64)).setPC base
  have su : Steps image s 1 1 u := by
    have hs : ordinaryStep s (.base (.JAL .x3 imm)) = some u := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ht, u]
    exact Steps.step hf hs (Steps.refl _)
  have ku : ∀ r, r ≠ .x3 → u.getReg r = s.getReg r := fun r hr =>
    MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr))
  have s0 := symRun_reloc m129InitSym m129IndInit
    (by have h := CodeAt.sub h129 0 7 (by decide); rwa [show base + BitVec.ofNat 64 (4 * 0) = base from BitVec.add_zero base] at h)
    u rfl (by simp [Result.obligs, m129InitSym.res, Oblig.all])
  have p0 : (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))).pc = base + 28#64 :=
    bv_reloc_eq base _ _ rfl
  have r0 : RegsPreserved [.x4, .x5, .x10, .x11, .x12, .x25, .x26] u
      (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))) :=
    SymState.regsPreserved rfl u _
  have m0 : ∀ p, (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))).getMem p = u.getMem p :=
    SymState.memEq_of_nil rfl u _
  have ha2_lt : a / 2 ^ 128 ≤ 1 := by omega
  have ha12_r : u.getReg .x12 = W (a / 2 ^ 128) := (ku _ (by decide)).trans ha_r.2.2
  have h4_0 : (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))).getReg .x4 = W 4 := by
    simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval]
  have hT0 : NatRegs (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))) .x10 .x11 .x12 (((a / 2 ^ 128) * b) % PF) := by
    rcases (by omega : a / 2 ^ 128 = 0 ∨ a / 2 ^ 128 = 1) with hz | ho
    · have hc : u.getReg .x12 = 0#64 := by rw [ha12_r, hz]
      rw [hz, Nat.zero_mul, Nat.zero_mod]
      refine ⟨?_, ?_, ?_⟩ <;> (
        simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval, BinOp.eval, hc]
        rw [show (0#64 - 0#64 : Word) = 0#64 from rfl, BitVec.and_zero]) <;> try rfl
    · have hc : u.getReg .x12 = 1#64 := by rw [ha12_r, ho]
      rw [ho, Nat.one_mul, Nat.mod_eq_of_lt hb]
      refine ⟨?_, ?_, ?_⟩
      · simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval, BinOp.eval, hc]
        rw [show (0#64 - 1#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
        exact (ku _ (by decide)).trans hb_r.1
      · simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval, BinOp.eval, hc]
        rw [show (0#64 - 1#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
        exact (ku _ (by decide)).trans hb_r.2.1
      · simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval, BinOp.eval, hc]
        rw [show (0#64 - 1#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
        exact (ku _ (by decide)).trans hb_r.2.2
  have ha128_eq : a = a % 2 ^ 128 + 2 ^ 128 * (a / 2 ^ 128) := by omega
  have h25_0 : (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))).getReg .x25 = W (a % 2 ^ 128) := by
    simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval]
    rw [(ku _ (by decide)).trans ha_r.1]; apply BitVec.eq_of_toNat_eq
    simp only [W, BitVec.toNat_ofNat]; omega
  have h26_0 : (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))).getReg .x26 = W ((a % 2 ^ 128) / 2 ^ 64) := by
    simp only [SymState.toState_getReg, m129InitSym.res, RegFile.get, E.eval]
    rw [(ku _ (by decide)).trans ha_r.2.1]; apply BitVec.eq_of_toNat_eq
    simp only [W, BitVec.toNat_ofNat]; omega
  have s0' : Steps image u m129InitSym.res.steps m129InitSym.res.cycles
      (m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64))) := s0
  generalize m129InitSym.res.st.toState u (m129InitSym.res.pc.eval u + (base - 0x1000#64)) = t0 at p0 r0 m0 h4_0 hT0 h25_0 h26_0 s0'
  obtain ⟨t1, st1, p1, r1, m1, v1⟩ := mul_loop_run h129 hma hrel b hb 4 (by decide)
    (((a / 2 ^ 128) * b) % PF) (a % 2 ^ 128) (Nat.mod_lt _ hP0)
    (Nat.mod_lt _ (Nat.two_pow_pos 128)) t0 p0 h4_0 hT0
    ⟨(r0 _ (by decide)).trans ((ku _ (by decide)).trans hb_r.1),
      (r0 _ (by decide)).trans ((ku _ (by decide)).trans hb_r.2.1),
      (r0 _ (by decide)).trans ((ku _ (by decide)).trans hb_r.2.2)⟩
    ((r0 _ (by decide)).trans ((ku _ (by decide)).trans h27)) h25_0 h26_0
  rw [mulStep_four b (a / 2 ^ 128) (a % 2 ^ 128) (Nat.mod_lt _ (Nat.two_pow_pos 128)), ← ha128_eq] at v1
  have f_ret : fetch image t1 = some (.base (.JALR .x0 .x3 0#12)) :=
    (CodeAt.fetch_at h129 27 _ rfl t1 p1).trans rfl
  let t2 := t1.setPC ((t1.getReg .x3 + signExtend12 0#12) &&& ~~~1#64)
  have s_ret : Steps image t1 1 1 t2 := by
    have hs : ordinaryStep t1 (.base (.JALR .x0 .x3 0#12)) = some t2 := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, t2]
    exact Steps.step f_ret hs (Steps.refl _)
  have r3 : t1.getReg .x3 = s.pc + 4#64 :=
    (r1 .x3 (by decide)).trans ((r0 .x3 (by decide)).trans (MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))))
  refine ⟨t2, (((su.trans s0').trans st1).trans s_ret).of_eq
      (by change 1 + 7 + 116 * 4 + 1 = 473; norm_num)
      (by change 1 + 7 + 164 * 4 + 1 = 665; norm_num),
    ?_, ?_, ?_, ?_⟩
  · change (t1.getReg .x3 + 0#64) &&& ~~~1#64 = target
    rw [BitVec.add_zero, r3, hret]; exact hal
  · intro r hr
    have hr3 : r ≠ .x3 := fun h => hr (by simp [h])
    have hr1 : r ∉ mul129Clob := fun h => hr (by simp [mul129Clob] at h ⊢; tauto)
    have hr0 : r ∉ [Reg.x4, .x5, .x10, .x11, .x12, .x25, .x26] := fun h => hr (by simp [mul129Clob] at h ⊢; tauto)
    exact MachineState.getReg_setPC.trans ((r1 r hr1).trans ((r0 r hr0).trans (ku r hr3)))
  · intro p
    exact MachineState.getMem_setPC.trans ((m1 p).trans ((m0 p).trans MachineState.getMem_setPC))
  · exact ⟨MachineState.getReg_setPC.trans v1.1, MachineState.getReg_setPC.trans v1.2.1,
      MachineState.getReg_setPC.trans v1.2.2⟩

/-! ### Full Horner loops (`0x1164 -> 0x1370`) -/

def hornerEntry : Word := 0x1164#64
def hornerExit : Word := 0x1370#64
def mul129Base : Word := 0x1240#64
def muladdBase : Word := 0x12b0#64

private def hSetup : List (BitVec 32) := hornerCode.take 20
private def hJInit : List (BitVec 32) := (hornerCode.drop 20).take 4
private def hKInit : List (BitVec 32) := (hornerCode.drop 24).take 5
private def hMStep1 : List (BitVec 32) := (hornerCode.drop 29).take 1
private def hMStep2 : List (BitVec 32) := (hornerCode.drop 31).take 4
private def hMBack : List (BitVec 32) := (hornerCode.drop 36).take 2
private def hStore : List (BitVec 32) := (hornerCode.drop 38).take 7
private def hAdv : List (BitVec 32) := (hornerCode.drop 46).take 5
private def hJStep : List (BitVec 32) := (hornerCode.drop 51).take 3

shrincs_block hSetupSym := symRun {} hSetup 0x1164#64 20
shrincs_block hJInitSym := symRun {} hJInit 0x11b4#64 4
shrincs_block hKInitSym := symRun {} hKInit 0x11c4#64 5
shrincs_block hMStep1Sym := symRun {} hMStep1 0x11d8#64 1
shrincs_block hMStep2Sym := symRun {} hMStep2 0x11e0#64 4
shrincs_block hMBackSym := symRun {} hMBack 0x11f4#64 2
shrincs_block hStoreSym := symRun ⟨true⟩ hStore 0x11fc#64 7
shrincs_block hAdvSym := symRun {} hAdv 0x121c#64 5
shrincs_block hJStepSym := symRun {} hJStep 0x1230#64 3

private theorem coef_natRegs {s : MachineState} {i c : Nat} (_hc : c < PF)
    (h : CoefficientAt s i c) :
    s.getMem (W (coefBase + 24 * i)) = W c ∧
    s.getMem (W (coefBase + 24 * i + 8)) = W (c / 2 ^ 64) ∧
    s.getMem (W (coefBase + 24 * i + 16)) = W (c / 2 ^ 128) := by
  refine ⟨?_, ?_, h.2.2⟩
  · rw [h.1]; apply BitVec.eq_of_toNat_eq
    change (c % 2 ^ 64) % 2 ^ 64 = c % 2 ^ 64
    exact Nat.mod_mod _ _
  · rw [h.2.1]; apply BitVec.eq_of_toNat_eq
    change ((c / 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = (c / 2 ^ 64) % 2 ^ 64
    exact Nat.mod_mod _ _

def polyRev (x : Nat) (cs : List Nat) (m acc : Nat) : Nat :=
  match m with
  | 0 => acc
  | m' + 1 => polyRev x cs m' ((cs.getD m' 0 + (acc * x) % PF) % PF)

theorem polyRev_drop (x : Nat) (cs : List Nat) (m : Nat) (hm : m < cs.length) :
    ∀ acc, acc = polyAt x (cs.drop (m + 1)) →
      polyRev x cs m ((cs.getD m 0 + (acc * x) % PF) % PF) = polyAt x cs := by
  induction m with
  | zero =>
    intro acc hacc
    simp only [polyRev]
    have he : cs.drop 0 = cs.getD 0 0 :: cs.drop 1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.drop_eq_getElem_cons (by omega)
    rw [List.drop_zero] at he
    rw [he, polyAt, ← hacc, Nat.mul_comm acc x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rfl
  | succ m ih =>
    intro acc hacc
    simp only [polyRev]
    exact ih (by omega) _ (by
      have he : cs.drop (m + 1) = cs.getD (m + 1) 0 :: cs.drop (m + 2) := by
        rw [List.getD_eq_getElem _ _ hm]
        exact List.drop_eq_getElem_cons hm
      rw [he, polyAt, ← hacc, Nat.mul_comm acc x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])

theorem polyRev_start (x : Nat) (cs : List Nat) (hlen : cs.length = 329) :
    polyRev x cs 328 (cs.getD 328 0 % PF) = polyAt x cs := by
  have hd : cs.drop 329 = [] := List.drop_eq_nil_of_le (by omega)
  have h := polyRev_drop x cs 327 (by omega) (cs.getD 328 0 % PF) (by
    have he : cs.drop 328 = [cs.getD 328 0] := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      rw [List.drop_eq_getElem_cons (by omega), hd]
    rw [he]; simp [polyAt])
  simp only [polyRev]
  exact h

private def hMClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x25, .x26, .x28, .x29, .x30, .x31]

private theorem horner_m_step {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    (cs : List Nat) (hlen : cs.length = 329) (hcb : ∀ c ∈ cs, c < PF)
    (x : Nat) (hx : x < PF) (m : Nat) (hm : m ≤ 328) (acc : Nat) (hacc : acc < PF)
    (s : MachineState) (hpc : s.pc = 0x11d8#64)
    (h19 : s.getReg .x19 = W (coefBase + 24 * (m + 1)))
    (ha : NatRegs s .x10 .x11 .x12 acc) (hx_r : NatRegs s .x8 .x9 .x18 x)
    (h27 : s.getReg .x27 = W M21) (hcs : CoefficientsAt s 0 cs) :
    ∃ t, Steps image s 529 745 t ∧
      t.pc = (if m = 0 then 0x11fc#64 else 0x11d8#64) ∧
      t.getReg .x19 = W (coefBase + 24 * m) ∧
      NatRegs t .x10 .x11 .x12 ((cs.getD m 0 + (acc * x) % PF) % PF) ∧
      RegsPreserved hMClob s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have h129 : CodeAt image mul129Base mul129Code := CodeAt.sub hc 55 28 (by decide)
  have hma : CodeAt image muladdBase muladdCode := CodeAt.sub hc 83 48 (by decide)
  have s1 := symRun_sound hMStep1Sym (CodeAt.sub hc 29 1 (by decide)) s hpc trivial
  have h19_1 : (hMStep1Sym.res.toState s).getReg .x19 = W (coefBase + 24 * m) := by
    change s.getReg .x19 + (-24#64) = W (coefBase + 24 * m)
    rw [h19]; apply BitVec.eq_of_toNat_eq
    have hm1 : (-24#64 : Word).toNat = 2 ^ 64 - 24 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat]
    unfold coefBase; omega
  have r1 : RegsPreserved [.x19] s (hMStep1Sym.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ p, (hMStep1Sym.res.toState s).getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  have p1 : (hMStep1Sym.res.toState s).pc = 0x11dc#64 := rfl
  generalize hMStep1Sym.res.toState s = t1 at *
  have f1 : fetch image t1 = some (.base (.JAL .x3 100#21)) :=
    (CodeAt.fetch_at hc 30 _ rfl t1 p1).trans rfl
  obtain ⟨t2, st2, p2, r2, m2, v2⟩ := mul129_call h129 hma rfl f1
    (by rw [p1]; rfl) (by rw [p1]; decide) (by rw [p1])
    acc x hacc hx
    ⟨(r1 _ (by decide)).trans ha.1, (r1 _ (by decide)).trans ha.2.1, (r1 _ (by decide)).trans ha.2.2⟩
    ⟨(r1 _ (by decide)).trans hx_r.1, (r1 _ (by decide)).trans hx_r.2.1, (r1 _ (by decide)).trans hx_r.2.2⟩
    ((r1 _ (by decide)).trans h27)
  have cm_lt : cs.getD m 0 < PF := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hcb _ (List.getElem_mem _)
  have cm_at := coef_natRegs cm_lt (hcs m (by omega))
  have h19_2 : t2.getReg .x19 = W (coefBase + 24 * m) := (r2 _ (by decide)).trans h19_1
  have s2 := symRun_sound hMStep2Sym (CodeAt.sub hc 31 4 (by decide)) t2 p2 (by
    simp only [Result.obligs, hMStep2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h19_2]
    have hW : (W (coefBase + 24 * m)).toNat = coefBase + 24 * m := by
      simp only [W, BitVec.toNat_ofNat]; unfold coefBase; omega
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_align8 <;>
      simp only [hW, BitVec.toNat_ofNat, MEMORY_BYTES] <;> unfold coefBase <;> omega)
  have r3 : RegsPreserved [.x13, .x14, .x15, .x16] t2 (hMStep2Sym.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ p, (hMStep2Sym.res.toState t2).getMem p = t2.getMem p := SymState.memEq_of_nil rfl t2 _
  have p3 : (hMStep2Sym.res.toState t2).pc = 0x11f0#64 := rfl
  have h13_3 : (hMStep2Sym.res.toState t2).getReg .x13 = W 1 := rfl
  have cm_r : NatRegs (hMStep2Sym.res.toState t2) .x14 .x15 .x16 (cs.getD m 0) := by
    have h0 := cm_at.1; have h8 := cm_at.2.1; have h16 := cm_at.2.2
    simp only [Nat.zero_add] at h0 h8 h16
    simp only [NatRegs, Result.toState_getReg, hMStep2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19_2,
      BitVec.add_zero, bv_ofNat_add, m2, m1]
    exact ⟨h0, h8, h16⟩
  generalize hMStep2Sym.res.toState t2 = t3 at *
  have f2 : fetch image t3 = some (.base (.JAL .x1 192#21)) :=
    (CodeAt.fetch_at hc 35 _ rfl t3 p3).trans rfl
  obtain ⟨t4, st4, p4, r4, m4, v4⟩ := maCall hma f2
    (by rw [p3]; rfl) (by rw [p3]; decide) (by rw [p3])
    ((acc * x) % PF) 1 (cs.getD m 0) (Nat.mod_lt _ hP) (by decide) cm_lt (fun h => absurd h (by decide))
    ⟨(r3 _ (by decide)).trans v2.1, (r3 _ (by decide)).trans v2.2.1, (r3 _ (by decide)).trans v2.2.2⟩
    h13_3 cm_r ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h27)))
  have s3 := symRun_sound hMBackSym (CodeAt.sub hc 36 2 (by decide)) t4 p4 trivial
  have h19_4 : t4.getReg .x19 = W (coefBase + 24 * m) := (r4 _ (by decide)).trans ((r3 _ (by decide)).trans h19_2)
  have r5 : RegsPreserved [.x5] t4 (hMBackSym.res.toState t4) := SymState.regsPreserved rfl t4 _
  have m5 : ∀ p, (hMBackSym.res.toState t4).getMem p = t4.getMem p := SymState.memEq_of_nil rfl t4 _
  have p5 : (hMBackSym.res.toState t4).pc = (if m = 0 then 0x11fc#64 else 0x11d8#64) := by
    change (if t4.getReg .x19 != 0x44000#64 then 0x11d8#64 else 0x11fc#64) = _
    rw [h19_4]
    by_cases h0 : m = 0
    · simp [h0, coefBase]
    · have hne : (W (coefBase + 24 * m) != 0x44000#64) = true := by
        rw [bne_iff_ne]; intro e
        have := congrArg BitVec.toNat e
        change (coefBase + 24 * m) % 2 ^ 64 = 0x44000 at this; unfold coefBase at this; omega
      rw [if_neg h0, hne]; rfl
  generalize hMBackSym.res.toState t4 = t5 at *
  have r_all : RegsPreserved hMClob s t5 :=
    ((((r1.trans (c := hMClob) r2 (by decide) (by decide)).trans
      (c := hMClob) r3 (by decide) (by decide)).trans
      (c := hMClob) r4 (by decide) (by decide)).trans
      (c := hMClob) r5 (by decide) (by decide))
  rw [Nat.mul_one, Nat.add_comm] at v4
  refine ⟨t5, (((((s1.trans st2).trans s2).trans st4).trans s3).of_eq
      (by change 1 + 473 + 4 + 49 + 2 = 529; norm_num)
      (by change 1 + 665 + 4 + 73 + 2 = 745; norm_num)),
    p5, (r5 _ (by decide)).trans h19_4,
    ⟨(r5 _ (by decide)).trans v4.1, (r5 _ (by decide)).trans v4.2.1, (r5 _ (by decide)).trans v4.2.2⟩,
    r_all, fun p => (m5 p).trans ((m4 p).trans ((m3 p).trans ((m2 p).trans (m1 p))))⟩

theorem horner_m_loop {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    (cs : List Nat) (hlen : cs.length = 329) (hcb : ∀ c ∈ cs, c < PF)
    (x : Nat) (hx : x < PF) :
    ∀ m (hm : m ≤ 328) (acc : Nat) (hacc : acc < PF) (s : MachineState),
      s.pc = 0x11d8#64 →
      s.getReg .x19 = W (coefBase + 24 * (m + 1)) →
      NatRegs s .x10 .x11 .x12 acc →
      NatRegs s .x8 .x9 .x18 x →
      s.getReg .x27 = W M21 →
      CoefficientsAt s 0 cs →
      ∃ t, Steps image s (529 * (m + 1)) (745 * (m + 1)) t ∧
        t.pc = 0x11fc#64 ∧
        NatRegs t .x10 .x11 .x12 (polyRev x cs (m + 1) acc) ∧
        RegsPreserved hMClob s t ∧
        (∀ p, t.getMem p = s.getMem p) := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  intro m
  induction m with
  | zero =>
    intro hm acc hacc s hpc h19 ha hx_r h27 hcs
    obtain ⟨t, st, p, _, v, r, mm⟩ := horner_m_step hc cs hlen hcb x hx 0 hm acc hacc s hpc h19 ha hx_r h27 hcs
    exact ⟨t, st.of_eq (by norm_num) (by norm_num), by simpa using p, v, r, mm⟩
  | succ m ih =>
    intro hm acc hacc s hpc h19 ha hx_r h27 hcs
    obtain ⟨t1, st1, p1, h19_1, v1, r1, m1⟩ :=
      horner_m_step hc cs hlen hcb x hx (m + 1) hm acc hacc s hpc h19 ha hx_r h27 hcs
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at p1
    have hcs1 : CoefficientsAt t1 0 cs := fun i hi => by
      have h := hcs i hi
      simp only [CoefficientAt, m1] at h ⊢; exact h
    obtain ⟨t2, st2, p2, v2, r2, m2⟩ := ih (by omega)
      ((cs.getD (m + 1) 0 + (acc * x) % PF) % PF) (Nat.mod_lt _ hP) t1 p1 h19_1 v1
      ⟨(r1 .x8 (by decide)).trans hx_r.1, (r1 .x9 (by decide)).trans hx_r.2.1,
        (r1 .x18 (by decide)).trans hx_r.2.2⟩
      ((r1 .x27 (by decide)).trans h27) hcs1
    exact ⟨t2, (st1.trans st2).of_eq (by omega) (by omega), p2, v2,
      r1.trans (c := hMClob) r2 (by decide) (by decide), fun p => (m2 p).trans (m1 p)⟩

private theorem coefs_lt_pf (n X : Nat) : ∀ c ∈ coefsOf n X, c < PF := by
  induction n generalizing X with
  | zero => simp [coefsOf]
  | succ n ih =>
    intro c hc
    simp only [coefsOf, List.mem_cons] at hc
    rcases hc with rfl | h
    · exact Nat.mod_lt _ (by norm_num [PF, ShrincsGolfCandidate.S2769.P_F])
    · exact ih _ c h

private theorem coefs_len (n X : Nat) : (coefsOf n X).length = n := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp [coefsOf, ih]

private theorem nodeAt_of_natRegs {s : MachineState} {addr val : Nat}
    (h0 : s.getMem (W addr) = W val)
    (h1 : s.getMem (W (addr + 8)) = W (val / 2 ^ 64))
    (h2 : s.getMem (W (addr + 16)) = W (val / 2 ^ 128))
    (hval : val < 2 ^ 129) (_hbd : addr + 16 < 2 ^ 64) :
    NodeAt s (W addr) (BitVec.ofNat 129 val) := by
  unfold NodeAt nodeLo0 nodeLo1 nodeHiBit
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; apply BitVec.eq_of_toNat_eq
    change val % 2 ^ 64 = ((val % 2 ^ 129) >>> 0) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hval, Nat.shiftRight_zero]
  · rw [show W addr + 8#64 = W (addr + 8) from bv_ofNat_add addr 8, h1]
    apply BitVec.eq_of_toNat_eq
    change (val / 2 ^ 64) % 2 ^ 64 = ((val % 2 ^ 129) >>> 64) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hval, Nat.shiftRight_eq_div_pow]
  · rw [show W addr + 16#64 = W (addr + 16) from bv_ofNat_add addr 16, h2]
    have htb : (BitVec.ofNat 129 val).getLsbD 128 = decide (val / 2 ^ 128 = 1) := by
      rw [BitVec.getLsbD_ofNat]; simp only [show (128 : Nat) < 129 by decide, decide_true, Bool.true_and]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : val / 2 ^ 128 < 2 := by omega
      simp only [Nat.mod_eq_of_lt hdiv]
    rw [htb]
    rcases (by omega : val / 2 ^ 128 = 0 ∨ val / 2 ^ 128 = 1) with hz | ho
    · simp only [hz]; rfl
    · simp only [ho]; rfl

private def hKClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x22, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private def hEndClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private theorem horner_k_step {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    (cs : List Nat) (hlen : cs.length = 329) (hcb : ∀ c ∈ cs, c < PF)
    (j k cnt : Nat) (hj : j < 18) (hck : k + cnt = 512) (hpos : 1 ≤ cnt)
    (s : MachineState) (hpc : s.pc = 0x11c4#64)
    (h20 : s.getReg .x20 = W RT3_LO) (h21 : s.getReg .x21 = W RT3_HI)
    (h22 : s.getReg .x22 = W (0x50000 + 24 * (512 * j + k)))
    (h24 : s.getReg .x24 = W cnt) (h27 : s.getReg .x27 = W M21)
    (hx_r : NatRegs s .x8 .x9 .x18 ((2 ^ j * RT3 ^ k) % PF))
    (hcs : CoefficientsAt s 0 cs) :
    let dst := 0x50000 + 24 * (512 * j + k)
    ∃ t, Steps image s 174002 245042 t ∧
      t.pc = (if cnt = 1 then 0x1230#64 else 0x11c4#64) ∧
      t.getReg .x22 = W (dst + 24) ∧
      t.getReg .x24 = W (cnt - 1) ∧
      NatRegs t .x8 .x9 .x18 ((2 ^ j * RT3 ^ (k + 1)) % PF) ∧
      RegsPreserved hKClob s t ∧
      MemEqOutside [(dst, dst + 24)] s t ∧
      NodeAt t (W dst) (BitVec.ofNat 129 (polyAt ((2 ^ j * RT3 ^ k) % PF) cs)) := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have hP129 : PF < 2 ^ 129 := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have h129 : CodeAt image mul129Base mul129Code := CodeAt.sub hc 55 28 (by decide)
  have hma : CodeAt image muladdBase muladdCode := CodeAt.sub hc 83 48 (by decide)
  let x := (2 ^ j * RT3 ^ k) % PF
  have hx_lt : x < PF := Nat.mod_lt _ hP
  have c328_lt : cs.getD 328 0 < PF := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hcb _ (List.getElem_mem _)
  have c328_at := coef_natRegs c328_lt (hcs 328 (by omega))
  have sK := symRun_sound hKInitSym (CodeAt.sub hc 24 5 (by decide)) s hpc (by
    simp only [Result.obligs, hKInitSym.res, Oblig.all])
  have pK : (hKInitSym.res.toState s).pc = 0x11d8#64 := rfl
  have rK : RegsPreserved [.x10, .x11, .x12, .x19] s (hKInitSym.res.toState s) := SymState.regsPreserved rfl s _
  have mK : ∀ p, (hKInitSym.res.toState s).getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  have h19_K : (hKInitSym.res.toState s).getReg .x19 = W (coefBase + 24 * 328) := rfl
  have ha_K : NatRegs (hKInitSym.res.toState s) .x10 .x11 .x12 (cs.getD 328 0 % PF) := by
    rw [Nat.mod_eq_of_lt c328_lt]
    exact ⟨c328_at.1, c328_at.2.1, c328_at.2.2⟩
  generalize hKInitSym.res.toState s = tK at *
  obtain ⟨tM, stM, pM, vM, rM, mM⟩ := horner_m_loop hc cs hlen hcb x hx_lt 327 (by decide)
    (cs.getD 328 0 % PF) (Nat.mod_lt _ hP) tK pK h19_K ha_K
    ⟨(rK _ (by decide)).trans hx_r.1, (rK _ (by decide)).trans hx_r.2.1, (rK _ (by decide)).trans hx_r.2.2⟩
    ((rK _ (by decide)).trans h27) (fun i hi => by simp only [CoefficientAt, mK] at *; exact hcs i hi)
  rw [polyRev_start x cs hlen] at vM
  let dst := 0x50000 + 24 * (512 * j + k)
  have hdst_lo : 0x50000 ≤ dst := by omega
  have hdst_hi : dst + 24 ≤ 0x86000 := by omega
  have h22_M : tM.getReg .x22 = W dst := (rM _ (by decide)).trans ((rK _ (by decide)).trans h22)
  have sSt := symRun_sound hStoreSym (CodeAt.sub hc 38 7 (by decide)) tM pM (by
    simp only [Result.obligs, hStoreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22_M]
    have hW : (W dst).toNat = dst := by simp only [W, BitVec.toNat_ofNat]; omega
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_align8 <;>
      simp only [hW, BitVec.toNat_ofNat, MEMORY_BYTES] <;> dsimp only [dst] <;> omega)
  have pS : (hStoreSym.res.toState tM).pc = 0x1218#64 := rfl
  have rS : RegsPreserved [.x10, .x11, .x12, .x22] tM (hStoreSym.res.toState tM) := SymState.regsPreserved rfl tM _
  have mS : MemEqOutside [(dst, dst + 24)] tM (hStoreSym.res.toState tM) := by
    apply SymState.memEqOutside tM _
    intro kv hk p hp
    have out := hp _ (List.mem_cons_self ..)
    simp only [hStoreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, h22_M, W, BitVec.toNat_add, BitVec.toNat_ofNat] at out <;> omega
  have h22_S : (hStoreSym.res.toState tM).getReg .x22 = W (dst + 24) := by
    change tM.getReg .x22 + 24#64 = W (dst + 24)
    rw [h22_M]; exact bv_ofNat_add dst 24
  have hrt_S : NatRegs (hStoreSym.res.toState tM) .x10 .x11 .x12 RT3 := by
    refine ⟨?_, ?_, ?_⟩
    · change tM.getReg .x20 = W RT3
      rw [(rM _ (by decide)).trans ((rK _ (by decide)).trans h20)]
      apply BitVec.eq_of_toNat_eq; simp only [W, RT3_LO, BitVec.toNat_ofNat]; omega
    · change tM.getReg .x21 = W (RT3 / 2 ^ 64)
      exact (rM _ (by decide)).trans ((rK _ (by decide)).trans h21)
    · change (0#64 : Word) = W (RT3 / 2 ^ 128); rfl
  have hmS0 : (hStoreSym.res.toState tM).getMem (W dst) = W (polyAt x cs) := by
    have hmem : (hStoreSym.res.toState tM).getMem (tM.getReg .x22) = tM.getReg .x10 := by
      simp [Result.toState_getMem, SymState.toState_getMem, hStoreSym.res, memEval, Addr.eval, E.eval]
    rw [h22_M] at hmem; exact hmem.trans vM.1
  have hmS8 : (hStoreSym.res.toState tM).getMem (W (dst + 8)) = W (polyAt x cs / 2 ^ 64) := by
    have hmem : (hStoreSym.res.toState tM).getMem (tM.getReg .x22 + 8#64) = tM.getReg .x11 := by
      simp [Result.toState_getMem, SymState.toState_getMem, hStoreSym.res, memEval, Addr.eval, E.eval]
    rw [h22_M, bv_ofNat_add] at hmem; exact hmem.trans vM.2.1
  have hmS16 : (hStoreSym.res.toState tM).getMem (W (dst + 16)) = W (polyAt x cs / 2 ^ 128) := by
    have hmem : (hStoreSym.res.toState tM).getMem (tM.getReg .x22 + 16#64) = tM.getReg .x12 := by
      simp [Result.toState_getMem, SymState.toState_getMem, hStoreSym.res, memEval, Addr.eval, E.eval]
    rw [h22_M, bv_ofNat_add] at hmem; exact hmem.trans vM.2.2
  generalize hStoreSym.res.toState tM = tS at *
  have hx_S : NatRegs tS .x8 .x9 .x18 x :=
    ⟨(rS _ (by decide)).trans ((rM _ (by decide)).trans ((rK _ (by decide)).trans hx_r.1)),
      (rS _ (by decide)).trans ((rM _ (by decide)).trans ((rK _ (by decide)).trans hx_r.2.1)),
      (rS _ (by decide)).trans ((rM _ (by decide)).trans ((rK _ (by decide)).trans hx_r.2.2))⟩
  have fR : fetch image tS = some (.base (.JAL .x3 40#21)) :=
    (CodeAt.fetch_at hc 45 _ rfl tS pS).trans rfl
  obtain ⟨tR, stR, pR, rR, mR, vR⟩ := mul129_call h129 hma rfl fR
    (by rw [pS]; rfl) (by rw [pS]; decide) (by rw [pS])
    RT3 x rt3_lt hx_lt hrt_S hx_S
    ((rS _ (by decide)).trans ((rM _ (by decide)).trans ((rK _ (by decide)).trans h27)))
  have hmul_next : (RT3 * x) % PF = (2 ^ j * RT3 ^ (k + 1)) % PF := by
    simp only [x]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
  rw [hmul_next] at vR
  have sA := symRun_sound hAdvSym (CodeAt.sub hc 46 5 (by decide)) tR pR trivial
  have rA : RegsPreserved [.x8, .x9, .x18, .x24] tR (hAdvSym.res.toState tR) := SymState.regsPreserved rfl tR _
  have mA : ∀ p, (hAdvSym.res.toState tR).getMem p = tR.getMem p := SymState.memEq_of_nil rfl tR _
  have h24_R : tR.getReg .x24 = W cnt :=
    (rR _ (by decide)).trans ((rS _ (by decide)).trans ((rM _ (by decide)).trans ((rK _ (by decide)).trans h24)))
  have h24_A : (hAdvSym.res.toState tR).getReg .x24 = W (cnt - 1) := by
    change tR.getReg .x24 + (-1#64) = W (cnt - 1)
    rw [h24_R]; apply BitVec.eq_of_toNat_eq
    have hm1 : (-1#64 : Word).toNat = 2 ^ 64 - 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat]; omega
  have pA : (hAdvSym.res.toState tR).pc = (if cnt = 1 then 0x1230#64 else 0x11c4#64) := by
    have hpc_eq : (hAdvSym.res.toState tR).pc =
        (if tR.getReg .x24 + 18446744073709551615#64 != 0#64 then 0x11c4#64 else 0x1230#64) := by
      simp only [Result.toState, SymState.toState_pc, hAdvSym.res, E.eval, BinOp.eval, CmpOp.eval]; rfl
    have hc1 : tR.getReg .x24 + 18446744073709551615#64 = W (cnt - 1) := by
      rw [h24_R]; apply BitVec.eq_of_toNat_eq
      have hm1 : (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat]; omega
    rw [hpc_eq, hc1]
    by_cases h1 : cnt = 1
    · simp [h1]
    · have hne : W (cnt - 1) ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        change (cnt - 1) % 2 ^ 64 = 0 at this; omega
      simp [h1, hne]
  have hx_A : NatRegs (hAdvSym.res.toState tR) .x8 .x9 .x18 ((2 ^ j * RT3 ^ (k + 1)) % PF) :=
    ⟨vR.1, vR.2.1, vR.2.2⟩
  generalize hAdvSym.res.toState tR = tA at *
  have rr_all : RegsPreserved hKClob s tA :=
    ((((rK.trans (c := hKClob) rM (by decide) (by decide)).trans
      (c := hKClob) rS (by decide) (by decide)).trans
      (c := hKClob) rR (by decide) (by decide)).trans
      (c := hKClob) rA (by decide) (by decide))
  have rm_all : MemEqOutside [(dst, dst + 24)] s tA := fun p hp =>
    (mA p).trans ((mR p).trans ((mS p hp).trans ((mM p).trans (mK p))))
  have hpoly_lt : polyAt x cs < PF := by
    cases cs with
    | nil => simp only [polyAt]; exact hP
    | cons c cs' => simp only [polyAt]; exact Nat.mod_lt _ hP
  have hnode : NodeAt tA (W dst) (BitVec.ofNat 129 (polyAt x cs)) :=
    nodeAt_of_natRegs ((mA _).trans ((mR _).trans hmS0)) ((mA _).trans ((mR _).trans hmS8))
      ((mA _).trans ((mR _).trans hmS16)) (lt_trans hpoly_lt hP129) (by omega)
  exact ⟨tA, (((((sK.trans stM).trans sSt).trans stR).trans sA).of_eq
      (by change 5 + 529 * (327 + 1) + 7 + 473 + 5 = 174002; norm_num)
      (by change 5 + 745 * (327 + 1) + 7 + 665 + 5 = 245042; norm_num)),
    pA, (rA _ (by decide)).trans ((rR _ (by decide)).trans h22_S), h24_A, hx_A, rr_all, rm_all, hnode⟩

theorem horner_k_loop {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    (cs : List Nat) (hlen : cs.length = 329) (hcb : ∀ c ∈ cs, c < PF)
    (j : Nat) (hj : j < 18) :
    ∀ cnt k (hck : k + cnt = 512) (hpos : 1 ≤ cnt) (s : MachineState),
      s.pc = 0x11c4#64 →
      s.getReg .x20 = W RT3_LO →
      s.getReg .x21 = W RT3_HI →
      s.getReg .x22 = W (0x50000 + 24 * (512 * j + k)) →
      s.getReg .x24 = W cnt →
      s.getReg .x27 = W M21 →
      NatRegs s .x8 .x9 .x18 ((2 ^ j * RT3 ^ k) % PF) →
      CoefficientsAt s 0 cs →
      ∃ t, Steps image s (174002 * cnt) (245042 * cnt) t ∧
        t.pc = 0x1230#64 ∧
        t.getReg .x22 = W (0x50000 + 24 * (512 * j + 512)) ∧
        RegsPreserved hKClob s t ∧
        MemEqOutside [(0x50000 + 24 * (512 * j + k), 0x50000 + 24 * (512 * j + 512))] s t ∧
        (∀ i, k ≤ i → i < 512 →
          NodeAt t (W (0x50000 + 24 * (512 * j + i)))
            (BitVec.ofNat 129 (polyAt ((2 ^ j * RT3 ^ i) % PF) cs))) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h; omega
  | succ cnt ih =>
    intro k hck hpos s hpc h20 h21 h22 h24 h27 hx_r hcs
    obtain ⟨t1, st1, p1, h22_1, h24_1, hx_1, r1, m1, node_k⟩ :=
      horner_k_step hc cs hlen hcb j k (cnt + 1) hj hck hpos s hpc h20 h21 h22 h24 h27 hx_r hcs
    cases cnt with
    | zero =>
      simp only [↓reduceIte] at p1
      refine ⟨t1, st1.of_eq (by norm_num) (by norm_num), p1,
        by rw [h22_1]; congr 1; omega, r1,
        fun p hp => m1 p (by
          intro r hr; simp only [List.mem_singleton] at hr; subst hr
          have := hp _ (List.mem_cons_self ..); omega), ?_⟩
      intro i hki hi512
      obtain rfl : i = k := by omega
      exact node_k
    | succ cnt' =>
      have hne : cnt' + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte] at p1
      let dst := 0x50000 + 24 * (512 * j + k)
      have hcs1 : CoefficientsAt t1 0 cs := fun i hi => by
        have h := hcs i hi
        have keep : ∀ off ≤ 16, t1.getMem (W (coefBase + 24 * i + off)) = s.getMem (W (coefBase + 24 * i + off)) := by
          intro off hoff; apply m1
          simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by unfold coefBase; omega)]
          unfold coefBase; omega
        have keep0 := keep 0 (by omega); simp only [Nat.add_zero] at keep0
        simp only [CoefficientAt, Nat.zero_add] at h ⊢
        rw [keep0, keep 8 (by omega), keep 16 (by omega)]
        exact h
      obtain ⟨t2, st2, p2, h22_2, r2, m2, nodes2⟩ := ih (k + 1) (by omega) (by omega) t1 p1
        ((r1 .x20 (by decide)).trans h20) ((r1 .x21 (by decide)).trans h21)
        h22_1 h24_1 ((r1 .x27 (by decide)).trans h27) hx_1 hcs1
      refine ⟨t2, (st1.trans st2).of_eq (by omega) (by omega), p2, h22_2,
        r1.trans (c := hKClob) r2 (by decide) (by decide), ?_, ?_⟩
      · intro p hp
        have hlo_hi := hp _ (List.mem_cons_self ..)
        exact (m2 p (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr
            exact hlo_hi.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h
              (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.add_le_add_left (Nat.le_succ k) _)) _))) Or.inr)).trans
          (m1 p (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr
            exact hlo_hi.elim Or.inl (fun h => Or.inr (Nat.le_trans
              (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.add_le_add_left (show k + 1 ≤ 512 by omega) _)) _) h))))
      · intro i hki hi512
        by_cases he : i = k
        · subst he
          have keep : ∀ off ≤ 16, t2.getMem (W (dst + off)) = t1.getMem (W (dst + off)) := by
            intro off hoff; apply m2
            simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have keep0 := keep 0 (by omega); simp only [Nat.add_zero] at keep0
          unfold NodeAt at node_k ⊢
          rw [show W dst + 8#64 = W (dst + 8) from bv_ofNat_add dst 8,
            show W dst + 16#64 = W (dst + 16) from bv_ofNat_add dst 16,
            keep0, keep 8 (by omega), keep 16 (by omega)]
          rw [show W dst + 8#64 = W (dst + 8) from bv_ofNat_add dst 8,
            show W dst + 16#64 = W (dst + 16) from bv_ofNat_add dst 16] at node_k
          exact node_k
        · exact nodes2 i (by omega) hi512

private theorem horner_j_step {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    (cs : List Nat) (hlen : cs.length = 329) (hcb : ∀ c ∈ cs, c < PF)
    (j : Nat) (hj : j < 18) (s : MachineState) (hpc : s.pc = 0x11b4#64)
    (h20 : s.getReg .x20 = W RT3_LO) (h21 : s.getReg .x21 = W RT3_HI)
    (h22 : s.getReg .x22 = W (0x50000 + 24 * (512 * j)))
    (h23 : s.getReg .x23 = W (2 ^ j)) (h27 : s.getReg .x27 = W M21)
    (hcs : CoefficientsAt s 0 cs) :
    ∃ t, Steps image s 89089031 125461511 t ∧
      t.pc = (if j = 17 then 0x123c#64 else 0x11b4#64) ∧
      t.getReg .x22 = W (0x50000 + 24 * (512 * (j + 1))) ∧
      t.getReg .x23 = W (2 ^ (j + 1)) ∧
      RegsPreserved hEndClob s t ∧
      MemEqOutside [(0x50000 + 24 * (512 * j), 0x50000 + 24 * (512 * (j + 1)))] s t ∧
      (∀ k < 512, NodeAt t (W (0x50000 + 24 * (512 * j + k)))
        (BitVec.ofNat 129 (polyAt ((2 ^ j * RT3 ^ k) % PF) cs))) := by
  have hP : 0 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
  have sJ := symRun_sound hJInitSym (CodeAt.sub hc 20 4 (by decide)) s hpc trivial
  have pJ : (hJInitSym.res.toState s).pc = 0x11c4#64 := rfl
  have rJ : RegsPreserved [.x8, .x9, .x18, .x24] s (hJInitSym.res.toState s) := SymState.regsPreserved rfl s _
  have mJ : ∀ p, (hJInitSym.res.toState s).getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  have h24_J : (hJInitSym.res.toState s).getReg .x24 = W 512 := rfl
  have hx0 : NatRegs (hJInitSym.res.toState s) .x8 .x9 .x18 ((2 ^ j * RT3 ^ 0) % PF) := by
    have hj_lt : 2 ^ j < 2 ^ 18 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpf : 2 ^ 18 < PF := by norm_num [PF, ShrincsGolfCandidate.S2769.P_F]
    rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (lt_trans hj_lt hpf)]
    refine ⟨?_, ?_, ?_⟩
    · change s.getReg .x23 = W (2 ^ j); exact h23
    · change (0#64 : Word) = W (2 ^ j / 2 ^ 64); rw [Nat.div_eq_of_lt (by omega)]
    · change (0#64 : Word) = W (2 ^ j / 2 ^ 128); rw [Nat.div_eq_of_lt (by omega)]
  generalize hJInitSym.res.toState s = tJ at *
  obtain ⟨tK, stK, pK, h22K, rK, mK, nodesK⟩ := horner_k_loop hc cs hlen hcb j hj
    512 0 (by omega) (by decide) tJ pJ ((rJ _ (by decide)).trans h20) ((rJ _ (by decide)).trans h21)
    (by simpa only [Nat.add_zero] using ((rJ _ (by decide)).trans h22)) h24_J
    ((rJ _ (by decide)).trans h27) hx0 (fun i hi => by simp only [CoefficientAt, mJ] at *; exact hcs i hi)
  have sJS := symRun_sound hJStepSym (CodeAt.sub hc 51 3 (by decide)) tK pK trivial
  have rJS : RegsPreserved [.x5, .x23] tK (hJStepSym.res.toState tK) := SymState.regsPreserved rfl tK _
  have mJS : ∀ p, (hJStepSym.res.toState tK).getMem p = tK.getMem p := SymState.memEq_of_nil rfl tK _
  have h23_K : tK.getReg .x23 = W (2 ^ j) := (rK _ (by decide)).trans ((rJ _ (by decide)).trans h23)
  have h23_S : (hJStepSym.res.toState tK).getReg .x23 = W (2 ^ (j + 1)) := by
    change tK.getReg .x23 <<< 1 = W (2 ^ (j + 1))
    rw [h23_K]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : 2 ^ j < 2 ^ 18 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [W, BitVec.toNat_ofNat, Nat.pow_succ]; omega
  have pS : (hJStepSym.res.toState tK).pc = (if j = 17 then 0x123c#64 else 0x11b4#64) := by
    change (if tK.getReg .x23 <<< 1 != 0x40000#64 then 0x11b4#64 else 0x123c#64) = _
    have he : tK.getReg .x23 <<< 1 = W (2 ^ (j + 1)) := h23_S
    rw [he]
    by_cases h17 : j = 17
    · simp [h17]
    · have hne : (W (2 ^ (j + 1)) != 0x40000#64) = true := by
        rw [bne_iff_ne]; intro e
        have := congrArg BitVec.toNat e
        have hj_lt : 2 ^ (j + 1) < 2 ^ 18 := Nat.pow_lt_pow_right (by decide) (by omega)
        change (2 ^ (j + 1)) % 2 ^ 64 = 0x40000 at this
        have hlt1 : 2 ^ (j + 1) < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt1] at this
        have : j + 1 < 18 := by omega
        have : 2 ^ (j + 1) < 2 ^ 18 := Nat.pow_lt_pow_right (by decide) this
        omega
      rw [if_neg h17, hne]; rfl
  generalize hJStepSym.res.toState tK = tS at *
  have r_all : RegsPreserved hEndClob s tS :=
    ((rJ.trans (c := hEndClob) rK (by decide) (by decide)).trans
      (c := hEndClob) rJS (by decide) (by decide))
  refine ⟨tS, ((sJ.trans stK).trans sJS).of_eq
      (by change 4 + 174002 * 512 + 3 = 89089031; norm_num)
      (by change 4 + 245042 * 512 + 3 = 125461511; norm_num),
    pS, by rw [(rJS _ (by decide)).trans h22K]; congr 1, h23_S, r_all,
    fun p hp => by rw [mJS p, mK p, mJ p]; simp only [List.forall_mem_singleton] at hp ⊢; omega,
    fun k hk => by
      have hn := nodesK k (by omega) hk
      unfold NodeAt at hn ⊢; rw [mJS, mJS, mJS]; exact hn⟩

theorem horner_j_loop {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    (cs : List Nat) (hlen : cs.length = 329) (hcb : ∀ c ∈ cs, c < PF) :
    ∀ cnt j (hjc : j + cnt = 18) (hpos : 1 ≤ cnt) (s : MachineState),
      s.pc = 0x11b4#64 →
      s.getReg .x20 = W RT3_LO →
      s.getReg .x21 = W RT3_HI →
      s.getReg .x22 = W (0x50000 + 24 * (512 * j)) →
      s.getReg .x23 = W (2 ^ j) →
      s.getReg .x27 = W M21 →
      CoefficientsAt s 0 cs →
      ∃ t, Steps image s (89089031 * cnt) (125461511 * cnt) t ∧
        t.pc = 0x123c#64 ∧
        RegsPreserved hEndClob s t ∧
        MemEqOutside [(0x50000 + 24 * (512 * j), 0x50000 + 24 * (512 * 18))] s t ∧
        (∀ i, 512 * j ≤ i → i < 512 * 18 →
          NodeAt t (W (0x50000 + 24 * i))
            (BitVec.ofNat 129 (polyAt ((2 ^ (i / 512) * RT3 ^ (i % 512)) % PF) cs))) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h; omega
  | succ cnt ih =>
    intro j hjc _ s hpc h20 h21 h22 h23 h27 hcs
    obtain ⟨t1, st1, p1, h22_1, h23_1, r1, m1, nodes1⟩ :=
      horner_j_step hc cs hlen hcb j (by omega) s hpc h20 h21 h22 h23 h27 hcs
    cases cnt with
    | zero =>
      have hj17 : j = 17 := by omega
      simp only [hj17, ↓reduceIte] at p1
      refine ⟨t1, st1.of_eq (by norm_num) (by norm_num), p1, r1,
        fun p hp => m1 p (fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          have h := hp _ (List.mem_cons_self ..); subst hj17; exact h), ?_⟩
      intro i hi1 hi2
      have hq : i / 512 = j := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hr : i % 512 = i - 512 * j := by omega
      rw [hq, hr]
      have hn := nodes1 (i - 512 * j) (by omega)
      rwa [show 512 * j + (i - 512 * j) = i by omega] at hn
    | succ cnt' =>
      have hne : j ≠ 17 := by omega
      simp only [hne, ↓reduceIte] at p1
      have hcs1 : CoefficientsAt t1 0 cs := fun i hi => by
        have h := hcs i hi
        have keep : ∀ off ≤ 16, t1.getMem (W (coefBase + 24 * i + off)) = s.getMem (W (coefBase + 24 * i + off)) := by
          intro off hoff; apply m1
          simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by unfold coefBase; omega)]
          unfold coefBase; omega
        have keep0 := keep 0 (by omega); simp only [Nat.add_zero] at keep0
        simp only [CoefficientAt, Nat.zero_add] at h ⊢
        rw [keep0, keep 8 (by omega), keep 16 (by omega)]
        exact h
      obtain ⟨t2, st2, p2, r2, m2, nodes2⟩ := ih (j + 1) (by omega) (by omega) t1 p1
        ((r1 .x20 (by decide)).trans h20) ((r1 .x21 (by decide)).trans h21)
        h22_1 h23_1 ((r1 .x27 (by decide)).trans h27) hcs1
      refine ⟨t2, (st1.trans st2).of_eq (by omega) (by omega), p2,
        r1.trans (c := hEndClob) r2 (by decide) (by decide), ?_, ?_⟩
      · intro p hp
        have hlo_hi := hp _ (List.mem_cons_self ..)
        exact (m2 p (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr
            exact hlo_hi.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h
              (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.mul_le_mul_left 512 (Nat.le_succ j))) _))) Or.inr)).trans
          (m1 p (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr
            exact hlo_hi.elim Or.inl (fun h => Or.inr (Nat.le_trans
              (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.mul_le_mul_left 512 (show j + 1 ≤ 18 by omega))) _) h))))
      · intro i hi1 hi2
        by_cases hlt : i < 512 * (j + 1)
        · have hq : i / 512 = j := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hr : i % 512 = i - 512 * j := by omega
          rw [hq, hr]
          have hn := nodes1 (i - 512 * j) (by omega)
          rw [show 512 * j + (i - 512 * j) = i by omega] at hn
          have keep : ∀ off ≤ 16, t2.getMem (W (0x50000 + 24 * i + off)) = t1.getMem (W (0x50000 + 24 * i + off)) := by
            intro off hoff; apply m2
            simp only [List.forall_mem_singleton, W, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have keep0 := keep 0 (by omega); simp only [Nat.add_zero] at keep0
          unfold NodeAt at hn ⊢
          rw [show W (0x50000 + 24 * i) + 8#64 = W (0x50000 + 24 * i + 8) from bv_ofNat_add _ 8,
            show W (0x50000 + 24 * i) + 16#64 = W (0x50000 + 24 * i + 16) from bv_ofNat_add _ 16,
            keep0, keep 8 (by omega), keep 16 (by omega)]
          rw [show W (0x50000 + 24 * i) + 8#64 = W (0x50000 + 24 * i + 8) from bv_ofNat_add _ 8,
            show W (0x50000 + 24 * i) + 16#64 = W (0x50000 + 24 * i + 16) from bv_ofNat_add _ 16] at hn
          exact hn
        · exact nodes2 i (by omega) hi2

abbrev hornerSteps : Nat := 20 + 89089031 * 18 + 1
abbrev hornerCycles : Nat := 20 + 125461511 * 18 + 1

/-- Full Horner evaluation from `0x1164` to `0x1370`: preserves `x2`, writes only `[0x50000, 0x86000)`. -/
theorem horner_run {image : Image} (hc : CodeAt image hornerEntry hornerCode)
    {s : MachineState} (hpc : s.pc = hornerEntry) {ro X : Nat}
    (hsp : s.getReg .x2 = W ro)
    (hcs : CoefficientsAt s 0 (coefsOf (htCoefs 3) X)) :
    ∃ t, Steps image s hornerSteps hornerCycles t ∧
      t.pc = hornerExit ∧ t.getReg .x2 = W ro ∧
      MemEqOutside [(0x50000, 0x86000)] s t ∧
      (∀ i < 18 * 512, NodeAt t (W (0x50000 + 24 * i))
        (ShrincsGolfCandidate.S2769.startOf 3 (coefsOf (htCoefs 3) X) (i / 22) (i % 22))) := by
  have hlen : (coefsOf (htCoefs 3) X).length = 329 := coefs_len 329 X
  have hcb : ∀ c ∈ coefsOf (htCoefs 3) X, c < PF := coefs_lt_pf 329 X
  have s0 := symRun_sound hSetupSym (CodeAt.sub hc 0 20 (by decide)) s hpc trivial
  have p0 : (hSetupSym.res.toState s).pc = 0x11b4#64 := rfl
  have r0 : RegsPreserved [.x20, .x21, .x22, .x23, .x27] s (hSetupSym.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ p, (hSetupSym.res.toState s).getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  have h20 : (hSetupSym.res.toState s).getReg .x20 = W RT3_LO := rfl
  have h21 : (hSetupSym.res.toState s).getReg .x21 = W RT3_HI := rfl
  have h22 : (hSetupSym.res.toState s).getReg .x22 = W 0x50000 := rfl
  have h23 : (hSetupSym.res.toState s).getReg .x23 = W 1 := rfl
  have h27 : (hSetupSym.res.toState s).getReg .x27 = W M21 := rfl
  generalize hSetupSym.res.toState s = t0 at *
  obtain ⟨t1, st1, p1, r1, m1, nodes⟩ := horner_j_loop hc (coefsOf (htCoefs 3) X) hlen hcb
    18 0 (by omega) (by decide) t0 p0 h20 h21 h22 h23 h27
    (fun i hi => by simp only [CoefficientAt, m0] at *; exact hcs i hi)
  have fj : fetch image t1 = some (.base (.JAL .x0 308#21)) :=
    (CodeAt.fetch_at hc 54 _ rfl t1 p1).trans rfl
  let t2 := t1.setPC hornerExit
  have sj : Steps image t1 1 1 t2 := by
    have hs : ordinaryStep t1 (.base (.JAL .x0 308#21)) = some t2 := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, p1, t2, hornerExit]
      rfl
    exact Steps.step fj hs (Steps.refl _)
  refine ⟨t2, ((s0.trans st1).trans sj).of_eq
      (by simp only [hornerSteps, hSetupSym.res])
      (by simp only [hornerCycles, hSetupSym.res]),
    rfl, MachineState.getReg_setPC.trans ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans hsp)), ?_, ?_⟩
  · intro p hp
    refine MachineState.getMem_setPC.trans ((m1 p ?_).trans (m0 p))
    simp only [List.forall_mem_singleton] at hp ⊢; omega
  · intro i hi
    have hn := nodes i (by omega) (by omega)
    have hid : (i / 22) * 22 + i % 22 = i := by omega
    unfold ShrincsGolfCandidate.S2769.startOf ShrincsGolfCandidate.S2769.htPoint
    simp only [ShrincsGolfCandidate.S2769.htL, ShrincsGolfCandidate.S2769.htSize, hid, rt3_eq,
      show (if (3 : Nat) = 1 then 1024 else 512) = 512 from rfl]
    change NodeAt t2 (W (0x50000 + 24 * i)) (BitVec.ofNat 129 (polyAt (2 ^ (i / 512) * RT3 ^ (i % 512) % PF) (coefsOf (htCoefs 3) X)))
    unfold NodeAt at hn ⊢
    exact ⟨MachineState.getMem_setPC.trans hn.1, MachineState.getMem_setPC.trans hn.2.1,
      MachineState.getMem_setPC.trans hn.2.2⟩

/-! ### Complete keygen start sequence (`0x1004 -> 0x1370`) -/

def beginCode : List (BitVec 32) := [0x00003437#32,0x00140413#32,0x00000913#32,0x0a600993#32]
def startCodeH : List (BitVec 32) := beginCode ++ prfCode ++ conversionCode 3 ++ hornerCode

theorem startCodeH_length : startCodeH.length = 219 := by
  simp only [startCodeH, beginCode, prfCode, List.length_append,
    TreeField.conversion_code_length, hornerCode_length]
  decide

shrincs_block beginBlockH := symRun {} beginCode 0x1004#64 4

abbrev startFrameH : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x40000, 0x4e000), (0x50000, 0x86000)]

abbrev startStepsH : Nat := (4 + (17 + 6 * prfCalls 3) + conversionSteps 3) + hornerSteps
abbrev startCyclesH : Nat := (4 + (17 + 135 * prfCalls 3) + conversionCycles 3) + hornerCycles

private theorem ordinary_bound {im : Image} {s t : MachineState} {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

private theorem code_split {im : Image} {p : Word} {a b : List (BitVec 32)}
    (h : CodeAt im p (a ++ b)) : CodeAt im p a ∧ CodeAt im (p + W (4 * a.length)) b := by
  refine ⟨?_, ?_⟩
  · simpa only [List.drop_zero, List.take_left, Nat.mul_zero, show W 0 = 0#64 from rfl, BitVec.add_zero] using
      CodeAt.sub h 0 a.length (by rw [List.length_append]; omega)
  · simpa only [List.drop_left, List.take_length] using
      CodeAt.sub h a.length b.length (by rw [List.length_append])

theorem horner_starts_run {im : Image} {s : MachineState} {ro : Nat}
    (hc : CodeAt im 0x1004 startCodeH) (pc : s.pc = 0x1004)
    (sp : s.getReg .x2 = W ro) (seed : BitVec 128)
    (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (ShrincsGolfCandidate.S2769.Scheme.htCoefM seed 3 0)
      (4 + (17 + 6 * prfCalls 3) + (conversionCycles 3 + hornerCycles)) fun t cs c =>
      t.pc = 0x1370 ∧ t.getReg .x2 = W ro ∧ MemEqOutside startFrameH s t ∧
      (∃ X, cs = coefsOf (htCoefs 3) X ∧
        ∀ i < 18 * 512, NodeAt t (W (0x50000 + 24 * i))
          (ShrincsGolfCandidate.S2769.startOf 3 (coefsOf (htCoefs 3) X) (i / 22) (i % 22))) ∧
      c.cycles = 4 + 17 + 135 * 166 + conversionCycles 3 + hornerCycles ∧
      c.blocks = 166 ∧ c.calls = 166 := by
  have hStart : CodeAt im 0x1004 (beginCode ++ (prfCode ++ (conversionCode 3 ++ hornerCode))) := by
    simpa only [startCodeH, List.append_assoc] using hc
  obtain ⟨hBeg, hRest1⟩ := code_split hStart
  have hRest1' : CodeAt im 0x1014 (prfCode ++ (conversionCode 3 ++ hornerCode)) := by
    rw [show beginCode.length = 4 from rfl, show (0x1004 : Word) + W (4 * 4) = 0x1014 from rfl] at hRest1
    exact hRest1
  obtain ⟨hPrf, hRest2⟩ := code_split hRest1'
  have hRest2' : CodeAt im (0x1004 + BitVec.ofNat 64 (4 * 27)) (conversionCode 3 ++ hornerCode) := by
    rw [show prfCode.length = 23 from rfl, show (0x1014 : Word) + W (4 * 23) = 0x1004 + BitVec.ofNat 64 (4 * 27) from rfl] at hRest2
    exact hRest2
  obtain ⟨hConv, hHorner⟩ := code_split hRest2'
  have hHorner' : CodeAt im hornerEntry hornerCode := by
    rw [TreeField.conversion_code_length, show ((0x1004 : Word) + BitVec.ofNat 64 (4 * 27)) + W (4 * 61) = hornerEntry from rfl] at hHorner
    exact hHorner
  have sa : Steps im s 4 4 (beginBlockH.res.toState s) := symRun_sound beginBlockH hBeg s pc trivial
  have ap : (beginBlockH.res.toState s).pc = 0x1014 := rfl
  have a8 : (beginBlockH.res.toState s).getReg .x8 = prfHeader 3 0 := rfl
  have a18 : (beginBlockH.res.toState s).getReg .x18 = 0 := rfl
  have a19 : (beginBlockH.res.toState s).getReg .x19 = W (prfCalls 3) := rfl
  have asp : (beginBlockH.res.toState s).getReg .x2 = W ro := sp
  have am : ∀ p, (beginBlockH.res.toState s).getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  generalize beginBlockH.res.toState s = a at *
  have main := prf_run (entry := 0x1014) hPrf 3 0 seed a ap a8 a18 a19 ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := conversionCycles 3 + hornerCycles) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c', ⟨bp, br, ⟨as, len, ans, csEq⟩, bm, costEq⟩, _, totalEq⟩ _
  have f : MemEqOutside startFrameH s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    change ∀ r ∈ [(0x1000, 0x1040), (0x40000, 0x40000 + 32 * 166)], p.toNat < r.1 ∨ r.2 ≤ p.toNat
    simp only [startFrameH, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hp ⊢
    omega
  obtain ⟨d, sd, dp, dr, coeff, dm⟩ := ans.convert_run 3 hConv bp len
  obtain ⟨t, st, tp, tsp, tm, nodes⟩ := horner_run hHorner' dp ((dr _ (by decide)).trans ((br _ (by decide)).trans asp)) coeff
  refine ⟨conversionSteps 3 + hornerSteps, conversionCycles 3 + hornerCycles, t,
    Nat.add_le_add (ordinary_bound sd) (ordinary_bound st),
    sd.trans st, tp, tsp, ?_, ⟨S2795.joinAns as, csEq, nodes⟩, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hp
    simp only [startFrameH, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hp'
    rw [tm p (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; omega),
      dm p (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · change p.toNat < TreeField.rawBase ∨ coefBase ≤ p.toNat
          unfold TreeField.rawBase coefBase; omega
        · change p.toNat < coefBase ∨ coefBase + 24 * TreeField.coefficients 3 ≤ p.toNat
          rw [show TreeField.coefficients 3 = 329 from rfl]; unfold coefBase; omega),
      f p hp]
  · rw [totalEq, costEq]; simp only [ExecCost.add, prfCost]; decide
  · rw [totalEq, costEq]; simp only [ExecCost.add, prfCost]; decide
  · rw [totalEq, costEq]; simp only [ExecCost.add, prfCost]; decide

end ShrincsGolfCandidate.S2769.Machine.KeygenHorner
