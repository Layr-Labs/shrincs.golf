import ShrincsGolfCandidate.Bgs4.Machine.DrLemmas

/-!
# Direct-rank signer: the per-trial range test `dr_test` (`SignDrTest.lean`, M1MAX directrank machine-B)

`dr_test` (34 words, appended after `dr_full`) decides one `H_wots` trial of `sign_hwots_loop`.
In: `gp = l`, `s6 = targetCarry`, `ra`, `HOUT = ans`. With `M = M0 + 2^64 M1` loaded from the direct-rank constant
block `DR_CONST + 128 * (l / 2)` and `A = ans[0, 136)`, it computes `D = A - target * M` as three limbs (top limb at full
64 bits) and accepts iff `D2 = 0 ∧ (D1, D0) < (M1, M0)`, i.e. iff `target * M ≤ A < (target + 1) * M`.
Hit: `a0 = l`, tail call `jal zero, decode_wots` (`dr_full` returns to the caller's `ra`). Miss: `a0 = 0`, `ret`.
Clobbers `t0..t6, a0..a6` only; no stores; `≤ 32` steps, `≤ 44` cycles on every path.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignDrTest

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 0. Layout -/

/-- First word of `dr_test` (sign word `1856`, right after the `96`-word `dr_full`). -/
def DRT_BASE : Word := 0x2d00#64
/-- The `decode_wots` entry (`jal zero, dr_full`), target of the hit tail call. -/
def DRT_DW_ENTRY : Word := 0x1b44#64
/-- Direct-rank constant block (type `t` at `+ 128 t`; dwords `[0] = M mod 2^64`, `[1] = M / 2^64`). -/
def DR_CONST_ADDR : Nat := 0xf68a40

def drTestCode : List (BitVec 32) := [0x0011d293#32, 0x00729293#32, 0x00f69337#32, 0x006282b3#32, 0xa402b303#32, 0xa482b383#32, 0x026b0e33#32, 0x026b3eb3#32, 0x027b0f33#32, 0x027b3fb3#32, 0x01df0f33#32, 0x01df3eb3#32, 0x01df8fb3#32, 0x00001537#32, 0x20053583#32, 0x20853603#32, 0x21054683#32, 0x01c5b733#32, 0x41c585b3#32, 0x01e637b3#32, 0x41e60633#32, 0x00e63833#32, 0x40e60633#32, 0x010787b3#32, 0x41f686b3#32, 0x40f686b3#32, 0x00069c63#32, 0x00766663#32, 0x00761863#32, 0x0065f663#32, 0x00018513#32, 0xdc9fe06f#32, 0x00000513#32, 0x00008067#32]

/-- Registers `dr_test` may change: `t0..t6`, `a0..a6`. -/
def drTestClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

def DRT_STEPS : Nat := 32
def DRT_CYCLES : Nat := 44

/-! ### 1. Arithmetic core (pure `Nat`) -/

theorem drt_carry (L1 H0 P1 c1 : Nat) (hL1 : L1 < 2 ^ 64) (hH0 : H0 < 2 ^ 64)
    (hP1 : P1 = (L1 + H0) % 2 ^ 64) (hc1 : c1 = if P1 < H0 then 1 else 0) :
    c1 ≤ 1 ∧ P1 + 2 ^ 64 * c1 = L1 + H0 ∧ P1 < 2 ^ 64 := by
  by_cases h : P1 < H0
  · rw [if_pos h] at hc1; subst hc1; omega
  · rw [if_neg h] at hc1; subst hc1; omega

theorem drt_borrow (a p b D : Nat) (ha : a < 2 ^ 64) (hp : p < 2 ^ 64)
    (hb : b = if a < p then 1 else 0) (hD : D = (2 ^ 64 - p + a) % 2 ^ 64) :
    b ≤ 1 ∧ D + p = a + 2 ^ 64 * b ∧ D < 2 ^ 64 := by
  by_cases h : a < p
  · rw [if_pos h] at hb; subst hb; omega
  · rw [if_neg h] at hb; subst hb; omega

theorem drt_top (a2 P2 b1 E D2 : Nat) (ha2 : a2 < 2 ^ 8) (hP2 : P2 < 2 ^ 10) (hb1 : b1 ≤ 1)
    (hE : E = (2 ^ 64 - P2 + a2) % 2 ^ 64) (hD2 : D2 = (2 ^ 64 - b1 + E) % 2 ^ 64) :
    D2 = 0 ↔ a2 = P2 + b1 := by
  subst hE hD2; omega

theorem drt_range (A TM D0 D1 m0 m1 : Nat) (Δ : Int) (hD0 : D0 < 2 ^ 64) (hD1 : D1 < 2 ^ 64)
    (hm0 : m0 < 2 ^ 64) (hm1 : m1 < 2 ^ 57)
    (hid : (A : Int) - TM = D0 + 2 ^ 64 * D1 + 2 ^ 128 * Δ) :
    (Δ = 0 ∧ (D1 < m1 ∨ (D1 = m1 ∧ D0 < m0))) ↔ (TM ≤ A ∧ A < TM + (m0 + 2 ^ 64 * m1)) := by
  rcases lt_trichotomy Δ 0 with h | h | h
  · constructor
    · rintro ⟨h0, _⟩; omega
    · rintro ⟨h1, h2⟩; exfalso; omega
  · subst h; constructor
    · rintro ⟨_, h⟩; omega
    · rintro ⟨h1, h2⟩; omega
  · constructor
    · rintro ⟨h0, _⟩; omega
    · rintro ⟨h1, h2⟩; exfalso; omega

theorem drt_ident (a0 a1 a2 P0 P1 P2 D0 X D1 b0 b1a b1b b1 : Nat)
    (hD0 : D0 + P0 = a0 + 2 ^ 64 * b0) (hX : X + P1 = a1 + 2 ^ 64 * b1a)
    (hD1 : D1 + b0 = X + 2 ^ 64 * b1b) (hb1 : b1 = b1a + b1b) :
    ((a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 : Nat) : Int) - ((P0 + 2 ^ 64 * P1 + 2 ^ 128 * P2 : Nat) : Int) =
      D0 + 2 ^ 64 * D1 + 2 ^ 128 * ((a2 : Int) - P2 - b1) := by
  subst hb1; push_cast; omega

/-- **Arithmetic core of `dr_test`.** -/
theorem drt_decide (t m0 m1 a0 a1 a2 : Nat) (ht : t < 2 ^ 16) (hm0 : m0 < 2 ^ 64) (hm1 : m1 < 2 ^ 57)
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 8)
    (P0 H0 L1 H1 P1 c1 P2 b0 D0 b1a X b1b D1 b1 E D2 : Nat)
    (hP0 : P0 = t * m0 % 2 ^ 64) (hH0 : H0 = t * m0 / 2 ^ 64)
    (hL1 : L1 = t * m1 % 2 ^ 64) (hH1 : H1 = t * m1 / 2 ^ 64)
    (hP1 : P1 = (L1 + H0) % 2 ^ 64) (hc1 : c1 = if P1 < H0 then 1 else 0) (hP2 : P2 = (H1 + c1) % 2 ^ 64)
    (hb0 : b0 = if a0 < P0 then 1 else 0) (hD0 : D0 = (2 ^ 64 - P0 + a0) % 2 ^ 64)
    (hb1a : b1a = if a1 < P1 then 1 else 0) (hX : X = (2 ^ 64 - P1 + a1) % 2 ^ 64)
    (hb1b : b1b = if X < b0 then 1 else 0) (hD1 : D1 = (2 ^ 64 - b0 + X) % 2 ^ 64)
    (hb1 : b1 = (b1a + b1b) % 2 ^ 64) (hE : E = (2 ^ 64 - P2 + a2) % 2 ^ 64)
    (hD2 : D2 = (2 ^ 64 - b1 + E) % 2 ^ 64) :
    (D2 = 0 ∧ (D1 < m1 ∨ (D1 = m1 ∧ D0 < m0))) ↔
      (t * (m0 + 2 ^ 64 * m1) ≤ a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 ∧
       a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 < (t + 1) * (m0 + 2 ^ 64 * m1)) := by
  have hXb : t * m0 < 2 ^ 80 := by
    calc t * m0 < 2 ^ 16 * 2 ^ 64 := Nat.mul_lt_mul'' ht hm0
      _ = 2 ^ 80 := by norm_num
  have hYb : t * m1 < 2 ^ 73 := by
    calc t * m1 < 2 ^ 16 * 2 ^ 57 := Nat.mul_lt_mul'' ht hm1
      _ = 2 ^ 73 := by norm_num
  have hTM : t * (m0 + 2 ^ 64 * m1) = t * m0 + 2 ^ 64 * (t * m1) := by ring
  have hTM1 : (t + 1) * (m0 + 2 ^ 64 * m1) = t * (m0 + 2 ^ 64 * m1) + (m0 + 2 ^ 64 * m1) := by ring
  have hX0 : t * m0 = P0 + 2 ^ 64 * H0 := by rw [hP0, hH0]; omega
  have hY0 : t * m1 = L1 + 2 ^ 64 * H1 := by rw [hL1, hH1]; omega
  have hH0lt : H0 < 2 ^ 16 := by rw [hH0]; omega
  have hH1lt : H1 < 2 ^ 9 := by rw [hH1]; omega
  have hP0lt : P0 < 2 ^ 64 := by rw [hP0]; omega
  have hL1lt : L1 < 2 ^ 64 := by rw [hL1]; omega
  obtain ⟨hc1le, hc1e, hP1lt⟩ := drt_carry L1 H0 P1 c1 hL1lt (by omega) hP1 hc1
  have hP2e : P2 = H1 + c1 := by rw [hP2]; omega
  have hTMe : t * (m0 + 2 ^ 64 * m1) = P0 + 2 ^ 64 * P1 + 2 ^ 128 * P2 := by
    rw [hTM, hX0, hY0, hP2e]; omega
  obtain ⟨hb0le, hD0e, hD0lt⟩ := drt_borrow a0 P0 b0 D0 ha0 hP0lt hb0 hD0
  obtain ⟨hb1ale, hXe, hXlt⟩ := drt_borrow a1 P1 b1a X ha1 hP1lt hb1a hX
  obtain ⟨hb1ble, hD1e, hD1lt⟩ := drt_borrow X b0 b1b D1 hXlt (by omega) hb1b hD1
  have hb1e : b1 = b1a + b1b := by rw [hb1]; omega
  have hb1le : b1 ≤ 1 := by omega
  have htop := drt_top a2 P2 b1 E D2 ha2 (by omega) hb1le hE hD2
  have hid := drt_ident a0 a1 a2 P0 P1 P2 D0 X D1 b0 b1a b1b b1 hD0e hXe hD1e hb1e
  rw [← hTMe] at hid
  have hr := drt_range (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2) (t * (m0 + 2 ^ 64 * m1)) D0 D1 m0 m1
    ((a2 : Int) - P2 - b1) hD0lt hD1lt hm0 hm1 hid
  rw [hTM1, htop, ← hr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-! ### 2. The `BitVec` view -/

theorem toNat_mulhu (x y : Word) : (rv64_mulhu x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.isLt
  have hy := y.isLt
  have hab : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by norm_num
  have hq : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc x.toNat * y.toNat < 2 ^ 128 := hab
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num
  simp only [rv64_mulhu, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hq]

theorem toNat_sltu (x y : Word) :
    (if BitVec.ult x y = true then (1 : Word) else 0).toNat = if x.toNat < y.toNat then 1 else 0 := by
  by_cases h : x.toNat < y.toNat
  · have h' : BitVec.ult x y = true := by simp [BitVec.ult, h]
    rw [if_pos h', if_pos h]; rfl
  · have h' : ¬ BitVec.ult x y = true := by simp [BitVec.ult, h]
    rw [if_neg h', if_neg h]; rfl

theorem toNat_lbu0 (x : Word) : ((extractByte x 0).zeroExtend 64).toNat = x.toNat % 256 := by
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.zero_mul, Nat.shiftRight_zero]
  omega

/-- `P1 = L1 + H0` (word `t5` after word `10`). -/
def drtP1 (T M0 M1 : Word) : Word := T * M1 + rv64_mulhu T M0
/-- `b0 = [A0 < P0]` (word `a4`). -/
def drtB0 (T M0 A0 : Word) : Word := if BitVec.ult A0 (T * M0) = true then 1 else 0
/-- `D0 = A0 - P0` (word `a1`). -/
def drtD0 (T M0 A0 : Word) : Word := A0 - T * M0
/-- `D1 = A1 - P1 - b0` (word `a2`). -/
def drtD1 (T M0 M1 A0 A1 : Word) : Word := A1 - drtP1 T M0 M1 - drtB0 T M0 A0
/-- `b1 = [A1 < P1] + [A1 - P1 < b0]` (word `a5`). -/
def drtB1 (T M0 M1 A0 A1 : Word) : Word :=
  (if BitVec.ult A1 (drtP1 T M0 M1) = true then 1 else 0) +
    (if BitVec.ult (A1 - drtP1 T M0 M1) (drtB0 T M0 A0) = true then 1 else 0)
/-- `P2 = H1 + c1` (word `t6`). -/
def drtP2 (T M0 M1 : Word) : Word :=
  rv64_mulhu T M1 + (if BitVec.ult (drtP1 T M0 M1) (rv64_mulhu T M0) = true then 1 else 0)
/-- `D2 = A2 - P2 - b1` (word `a3`). -/
def drtD2 (T M0 M1 A0 A1 A2 : Word) : Word := A2 - drtP2 T M0 M1 - drtB1 T M0 M1 A0 A1

/-- **`BitVec` form of the core.** -/
theorem drt_decide_bv (T M0 M1 A0 A1 A2 : Word) (hT : T.toNat < 2 ^ 16) (hM1 : M1.toNat < 2 ^ 57)
    (hA2 : A2.toNat < 2 ^ 8) :
    ((drtD2 T M0 M1 A0 A1 A2).toNat = 0 ∧ ((drtD1 T M0 M1 A0 A1).toNat < M1.toNat ∨
      ((drtD1 T M0 M1 A0 A1).toNat = M1.toNat ∧ (drtD0 T M0 A0).toNat < M0.toNat))) ↔
    (T.toNat * (M0.toNat + 2 ^ 64 * M1.toNat) ≤ A0.toNat + 2 ^ 64 * A1.toNat + 2 ^ 128 * A2.toNat ∧
     A0.toNat + 2 ^ 64 * A1.toNat + 2 ^ 128 * A2.toNat < (T.toNat + 1) * (M0.toNat + 2 ^ 64 * M1.toNat)) := by
  have hT64 : T.toNat < 2 ^ 64 := T.isLt
  have hM0 := M0.isLt
  have hTM0 : (T * M0).toNat = T.toNat * M0.toNat % 2 ^ 64 := BitVec.toNat_mul T M0
  have hTM1 : (T * M1).toNat = T.toNat * M1.toNat % 2 ^ 64 := BitVec.toNat_mul T M1
  refine drt_decide T.toNat M0.toNat M1.toNat A0.toNat A1.toNat A2.toNat hT M0.isLt hM1 A0.isLt A1.isLt hA2
    (T * M0).toNat (rv64_mulhu T M0).toNat (T * M1).toNat (rv64_mulhu T M1).toNat (drtP1 T M0 M1).toNat
    (if BitVec.ult (drtP1 T M0 M1) (rv64_mulhu T M0) = true then (1 : Word) else 0).toNat
    (drtP2 T M0 M1).toNat (drtB0 T M0 A0).toNat (drtD0 T M0 A0).toNat
    (if BitVec.ult A1 (drtP1 T M0 M1) = true then (1 : Word) else 0).toNat (A1 - drtP1 T M0 M1).toNat
    (if BitVec.ult (A1 - drtP1 T M0 M1) (drtB0 T M0 A0) = true then (1 : Word) else 0).toNat
    (drtD1 T M0 M1 A0 A1).toNat (drtB1 T M0 M1 A0 A1).toNat (A2 - drtP2 T M0 M1).toNat
    (drtD2 T M0 M1 A0 A1 A2).toNat
    hTM0 (toNat_mulhu T M0) hTM1 (toNat_mulhu T M1) ?_ (toNat_sltu _ _) ?_ ?_ ?_ (toNat_sltu _ _) ?_
    (toNat_sltu _ _) ?_ ?_ ?_ ?_
  · unfold drtP1; rw [BitVec.toNat_add]
  · unfold drtP2; rw [BitVec.toNat_add]
  · unfold drtB0; exact toNat_sltu _ _
  · unfold drtD0; rw [BitVec.toNat_sub]
  · rw [BitVec.toNat_sub]
  · unfold drtD1; rw [BitVec.toNat_sub]
  · unfold drtB1; rw [BitVec.toNat_add]
  · rw [BitVec.toNat_sub]
  · unfold drtD2; rw [BitVec.toNat_sub]

/-! ### 3. Blocks -/

def dtBlkA : List (BitVec 32) := (drTestCode.drop 0).take 27
def dtBlkLt : List (BitVec 32) := (drTestCode.drop 27).take 1
def dtBlkNe : List (BitVec 32) := (drTestCode.drop 28).take 1
def dtBlkGe : List (BitVec 32) := (drTestCode.drop 29).take 1
def dtBlkHit : List (BitVec 32) := (drTestCode.drop 30).take 2
def dtBlkMiss : List (BitVec 32) := (drTestCode.drop 32).take 1

shrincs_block dtSymA := symRun {} dtBlkA 0x1000#64 30
shrincs_block dtSymLt := symRun {} dtBlkLt 0x1000#64 4
shrincs_block dtSymNe := symRun {} dtBlkNe 0x1000#64 4
shrincs_block dtSymGe := symRun {} dtBlkGe 0x1000#64 4
shrincs_block dtSymHit := symRun {} dtBlkHit 0x1000#64 4
shrincs_block dtSymMiss := symRun {} dtBlkMiss 0x1000#64 4

theorem dtIndepA : allPcIndep dtBlkA = true := rfl
theorem dtIndepLt : allPcIndep dtBlkLt = true := rfl
theorem dtIndepNe : allPcIndep dtBlkNe = true := rfl
theorem dtIndepGe : allPcIndep dtBlkGe = true := rfl
theorem dtIndepHit : allPcIndep dtBlkHit = true := rfl
theorem dtIndepMiss : allPcIndep dtBlkMiss = true := rfl

theorem dtPresA : regFilePreserved drTestClob dtSymA.res.st.regs = true := rfl
theorem dtPresLt : regFilePreserved [] dtSymLt.res.st.regs = true := rfl
theorem dtPresNe : regFilePreserved [] dtSymNe.res.st.regs = true := rfl
theorem dtPresGe : regFilePreserved [] dtSymGe.res.st.regs = true := rfl
theorem dtPresHit : regFilePreserved [.x10] dtSymHit.res.st.regs = true := rfl
theorem dtPresMiss : regFilePreserved [.x10] dtSymMiss.res.st.regs = true := rfl

theorem dtMemA : dtSymA.res.st.mem = [] := rfl
theorem dtMemLt : dtSymLt.res.st.mem = [] := rfl
theorem dtMemNe : dtSymNe.res.st.mem = [] := rfl
theorem dtMemGe : dtSymGe.res.st.mem = [] := rfl
theorem dtMemHit : dtSymHit.res.st.mem = [] := rfl
theorem dtMemMiss : dtSymMiss.res.st.mem = [] := rfl

theorem dtStepsA : dtSymA.res.steps = 27 ∧ dtSymA.res.cycles = 39 := ⟨rfl, rfl⟩

/-! ### 4. The two tails -/

theorem drt_hit_tail {img : Image} (hcode : CodeAt img DRT_BASE drTestCode) (u : MachineState)
    (hpc : u.pc = DRT_BASE + BitVec.ofNat 64 (4 * 30)) :
    ∃ t, Steps img u 2 2 t ∧ t.pc = DRT_DW_ENTRY ∧ t.getReg .x10 = u.getReg .x3 ∧
      RegsPreserved [.x10] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hc : CodeAt img (DRT_BASE + BitVec.ofNat 64 (4 * 30)) dtBlkHit := CodeAt.sub hcode 30 2 (by decide)
  have hst := symRun_reloc dtSymHit dtIndepHit hc u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved dtPresHit u _, SymState.memEq_of_nil dtMemHit u _⟩
  · simp only [SymState.toState_pc, dtSymHit.res, E.eval]; decide
  · simp only [SymState.toState_getReg, dtSymHit.res, RegFile.get, E.eval, BinOp.eval]

theorem drt_miss_tail {img : Image} (hcode : CodeAt img DRT_BASE drTestCode) (u : MachineState)
    (hpc : u.pc = DRT_BASE + BitVec.ofNat 64 (4 * 32)) :
    ∃ t, Steps img u 2 2 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hc : CodeAt img (DRT_BASE + BitVec.ofNat 64 (4 * 32)) dtBlkMiss := CodeAt.sub hcode 32 1 (by decide)
  have hst := symRun_reloc dtSymMiss dtIndepMiss hc u hpc trivial
  set u1 := dtSymMiss.res.st.toState u (dtSymMiss.res.pc.eval u + (DRT_BASE + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
    with hu1
  have hr1 : RegsPreserved [.x10] u u1 := SymState.regsPreserved dtPresMiss u _
  have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil dtMemMiss u _
  have hpc1 : u1.pc = DRT_BASE + BitVec.ofNat 64 (4 * 33) := by
    simp only [hu1, SymState.toState_pc, dtSymMiss.res, E.eval]; decide
  have hret := Steps.of_ret hcode 33 rfl u1 hpc1
  refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl,
    by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hr1 .x1 (by decide)], ?_,
    hr1.trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC]; exact hm1 a⟩
  simp only [MachineState.getReg_setPC, hu1, SymState.toState_getReg, dtSymMiss.res, RegFile.get, E.eval]

theorem bv_toNat_zero_iff (x : Word) : x.toNat = 0 ↔ x = 0#64 :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => by subst h; rfl⟩

theorem bv_ult_iff (x y : Word) : BitVec.ult x y = true ↔ x.toNat < y.toNat := by
  simp [BitVec.ult]

theorem bv_eq_iff_toNat (x y : Word) : x = y ↔ x.toNat = y.toNat :=
  ⟨congrArg _, BitVec.eq_of_toNat_eq⟩

/-! ### 5. The spec -/

/-- \`A = ans[0, 136)\` from the three \`HOUT\` limbs \`dr_test\` reads. -/
def drA (ans : BitVec 256) : Nat :=
  (ans.extractLsb' 0 64).toNat + 2 ^ 64 * (ans.extractLsb' 64 64).toNat +
    2 ^ 128 * ((ans.extractLsb' 128 64).toNat % 256)

theorem drt_addr (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 l >>> ((1#64 : Word).toNat % 64) <<< ((7#64 : Word).toNat % 64) + 16157248#64 =
      BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2)) := by
  interval_cases l <;> decide

theorem drt_addr8 (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 l >>> ((1#64 : Word).toNat % 64) <<< ((7#64 : Word).toNat % 64) + 16157256#64 =
      BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2) + 8) := by
  interval_cases l <;> decide

theorem drt_valid (l : Nat) (hl : l < 4) (k : Nat) (hk : k = 0 ∨ k = 8) :
    accessValid (BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2) + k)) 8 = true := by
  rcases hk with rfl | rfl <;> interval_cases l <;> decide

/-- **\`dr_test\` spec.** One run from \`DRT_BASE\`: on \`t·M ≤ A < (t+1)·M\` it reaches the \`decode_wots\` entry
    with \`a0 = l\`; otherwise it returns to \`ra\` with \`a0 = 0\`. Only \`drTestClob\` changes; memory is untouched. -/
theorem drTest_spec {img : Image} (hcode : CodeAt img DRT_BASE drTestCode)
    (l tc m0 m1 : Nat) (hl : l < 4) (htc : tc < 2 ^ 16) (hm0 : m0 < 2 ^ 64) (hm1 : m1 < 2 ^ 57)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = DRT_BASE)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx22 : s.getReg .x22 = BitVec.ofNat 64 tc)
    (hM0 : s.getMem (BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2))) = BitVec.ofNat 64 m0)
    (hM1 : s.getMem (BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2) + 8)) = BitVec.ofNat 64 m1)
    (hA0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hA1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hA2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t n c, Steps img s n c t ∧ n ≤ DRT_STEPS ∧ c ≤ DRT_CYCLES ∧
      RegsPreserved drTestClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1) →
        t.pc = DRT_DW_ENTRY ∧ t.getReg .x10 = BitVec.ofNat 64 l) ∧
      (¬ (tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1)) →
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64) := by
  have hTn : (BitVec.ofNat 64 tc).toNat = tc := bv_ofNat_toNat_of_lt (by omega)
  have hM0n : (BitVec.ofNat 64 m0).toNat = m0 := bv_ofNat_toNat_of_lt hm0
  have hM1n : (BitVec.ofNat 64 m1).toNat = m1 := bv_ofNat_toNat_of_lt (by omega)
  have hA2n : ((extractByte (ans.extractLsb' 128 64) 0).zeroExtend 64 : Word).toNat =
      (ans.extractLsb' 128 64).toNat % 256 := toNat_lbu0 _
  have hdec := drt_decide_bv (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 m1)
    (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) ((extractByte (ans.extractLsb' 128 64) 0).zeroExtend 64)
    (by omega) (by omega) (by omega)
  rw [hTn, hM0n, hM1n, hA2n] at hdec
  change _ ↔ (tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1)) at hdec
  have hA0' : s.getMem 4608#64 = ans.extractLsb' 0 64 := hA0
  have hA1' : s.getMem 4616#64 = ans.extractLsb' 64 64 := hA1
  have hA2' : s.getMem 4624#64 = ans.extractLsb' 128 64 := hA2
  -- block A: words 0..26
  have hcA : CodeAt img DRT_BASE dtBlkA := by
    have := CodeAt.sub hcode 0 27 (by decide); simpa [dtBlkA] using this
  have hoblA : dtSymA.res.obligs s := by
    simp only [Result.obligs, dtSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3]
    rw [drt_addr l hl, drt_addr8 l hl]
    exact ⟨drt_valid l hl 8 (by omega), by simpa using drt_valid l hl 0 (by omega)⟩
  have hst1 := symRun_reloc dtSymA dtIndepA hcA s hpc hoblA
  set s1 := dtSymA.res.st.toState s (dtSymA.res.pc.eval s + (DRT_BASE - 0x1000#64)) with hs1
  have hr1 : RegsPreserved drTestClob s s1 := SymState.regsPreserved dtPresA s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dtMemA s _
  have e6 : s1.getReg .x6 = BitVec.ofNat 64 m0 := by
    simp only [hs1, SymState.toState_getReg, dtSymA.res, RegFile.get, E.eval, BinOp.eval, hx3, drt_addr l hl, hM0]
  have e7 : s1.getReg .x7 = BitVec.ofNat 64 m1 := by
    simp only [hs1, SymState.toState_getReg, dtSymA.res, RegFile.get, E.eval, BinOp.eval, hx3, drt_addr8 l hl, hM1]
  have e11 : s1.getReg .x11 = drtD0 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (ans.extractLsb' 0 64) := by
    simp only [hs1, SymState.toState_getReg, dtSymA.res, RegFile.get, E.eval, BinOp.eval, hx3, hx22,
      drt_addr l hl, hM0, hA0']
    rfl
  have e12 : s1.getReg .x12 = drtD1 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 m1)
      (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) := by
    simp only [hs1, SymState.toState_getReg, dtSymA.res, RegFile.get, E.eval, BinOp.eval, hx3, hx22,
      drt_addr l hl, drt_addr8 l hl, hM0, hM1, hA0', hA1']
    rfl
  have e13 : s1.getReg .x13 = drtD2 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 m1)
      (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) ((extractByte (ans.extractLsb' 128 64) 0).zeroExtend 64) := by
    simp only [hs1, SymState.toState_getReg, dtSymA.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
      LoadKind.fromWord, hx3, hx22, drt_addr l hl, drt_addr8 l hl, hM0, hM1, hA0', hA1', hA2']
    rfl
  have hst1' : Steps img s 27 39 s1 := Steps.of_eq hst1 rfl rfl
  have hpcA : s1.pc = (if (drtD2 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 m1)
      (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) ((extractByte (ans.extractLsb' 128 64) 0).zeroExtend 64)
      != 0#64) = true then 0x1080#64 else 0x106c#64) + (DRT_BASE - 0x1000#64) := by
    simp only [hs1, SymState.toState_pc, dtSymA.res, E.eval, CmpOp.eval, BinOp.eval, UnOp.eval,
      LoadKind.fromWord, hx3, hx22, drt_addr l hl, drt_addr8 l hl, hM0, hM1, hA0', hA1', hA2']
    rfl
  set D0 := drtD0 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (ans.extractLsb' 0 64) with hD0def
  set D1 := drtD1 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 m1)
      (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) with hD1def
  set D2 := drtD2 (BitVec.ofNat 64 tc) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 m1)
      (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) ((extractByte (ans.extractLsb' 128 64) 0).zeroExtend 64)
    with hD2def
  have hx1 : s1.getReg .x1 = s.getReg .x1 := hr1 .x1 (by decide)
  have hx3' : s1.getReg .x3 = BitVec.ofNat 64 l := (hr1 .x3 (by decide)).trans hx3
  have hlv : (BitVec.ofNat 64 l : Word) = BitVec.ofNat 64 l := rfl
  by_cases hz : D2 = 0#64
  swap
  · -- `bne a3, zero, miss`
    have hpcM : s1.pc = DRT_BASE + BitVec.ofNat 64 (4 * 32) := by
      rw [hpcA, if_pos (by simpa using hz)]; decide
    have hnot : ¬ (tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1)) := by
      intro h; exact hz ((bv_toNat_zero_iff D2).mp (hdec.mpr h).1)
    obtain ⟨t, hstT, hpcT, hx10T, hrT, hmT⟩ := drt_miss_tail hcode s1 hpcM
    exact ⟨t, 27 + 2, 39 + 2, hst1'.trans hstT, by decide, by decide,
      hr1.trans hrT (fun _ h => h) (by decide), fun a => (hmT a).trans (hm1 a),
      fun h => absurd h hnot, fun _ => ⟨by rw [hpcT, hx1], hx10T⟩⟩
  -- fall through: `bltu a2, t2, hit`
  have hpc2 : s1.pc = DRT_BASE + BitVec.ofNat 64 (4 * 27) := by
    rw [hpcA, hz]; decide
  have hc2 : CodeAt img (DRT_BASE + BitVec.ofNat 64 (4 * 27)) dtBlkLt := CodeAt.sub hcode 27 1 (by decide)
  have hst2 := symRun_reloc dtSymLt dtIndepLt hc2 s1 hpc2 trivial
  set s2 := dtSymLt.res.st.toState s1 (dtSymLt.res.pc.eval s1 + (DRT_BASE + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    with hs2
  have hst2' : Steps img s1 1 1 s2 := Steps.of_eq hst2 rfl rfl
  have hr2 : RegsPreserved [] s1 s2 := SymState.regsPreserved dtPresLt s1 _
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil dtMemLt s1 _
  have hpc2' : s2.pc = if BitVec.ult D1 (BitVec.ofNat 64 m1) = true then DRT_BASE + BitVec.ofNat 64 (4 * 30)
      else DRT_BASE + BitVec.ofNat 64 (4 * 28) := by
    simp only [hs2, SymState.toState_pc, dtSymLt.res, E.eval, CmpOp.eval, RegFile.get, e12, e7]
    split <;> decide
  by_cases hlt : BitVec.ult D1 (BitVec.ofNat 64 m1) = true
  · -- hit via `bltu`
    have hin : tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1) :=
      hdec.mp ⟨(bv_toNat_zero_iff D2).mpr hz, Or.inl (by rw [← hM1n]; exact (bv_ult_iff _ _).mp hlt)⟩
    obtain ⟨t, hstT, hpcT, hx10T, hrT, hmT⟩ := drt_hit_tail hcode s2 (by rw [hpc2', if_pos hlt])
    exact ⟨t, 27 + 1 + 2, 39 + 1 + 2, hst1'.trans (hst2'.trans hstT), by decide, by decide,
      (hr1.trans hr2 (fun _ h => h) (by simp)).trans hrT (fun _ h => h) (by decide),
      fun a => (hmT a).trans ((hm2 a).trans (hm1 a)),
      fun _ => ⟨hpcT, by rw [hx10T, hr2 .x3 (by simp), hx3']⟩, fun h => absurd hin h⟩
  -- `bne a2, t2, miss`
  have hpc3 : s2.pc = DRT_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hpc2', if_neg hlt]
  have hc3 : CodeAt img (DRT_BASE + BitVec.ofNat 64 (4 * 28)) dtBlkNe := CodeAt.sub hcode 28 1 (by decide)
  have hst3 := symRun_reloc dtSymNe dtIndepNe hc3 s2 hpc3 trivial
  set s3 := dtSymNe.res.st.toState s2 (dtSymNe.res.pc.eval s2 + (DRT_BASE + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
    with hs3
  have hst3' : Steps img s2 1 1 s3 := Steps.of_eq hst3 rfl rfl
  have hr3 : RegsPreserved [] s2 s3 := SymState.regsPreserved dtPresNe s2 _
  have hm3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dtMemNe s2 _
  have e12' : s2.getReg .x12 = D1 := (hr2 .x12 (by simp)).trans e12
  have e7' : s2.getReg .x7 = BitVec.ofNat 64 m1 := (hr2 .x7 (by simp)).trans e7
  have hpc3' : s3.pc = if (D1 != BitVec.ofNat 64 m1) = true then DRT_BASE + BitVec.ofNat 64 (4 * 32)
      else DRT_BASE + BitVec.ofNat 64 (4 * 29) := by
    simp only [hs3, SymState.toState_pc, dtSymNe.res, E.eval, CmpOp.eval, RegFile.get, e12', e7']
    split <;> decide
  have hlt' : ¬ D1.toNat < m1 := by rw [← hM1n]; exact fun h => hlt ((bv_ult_iff _ _).mpr h)
  by_cases hne : D1 = BitVec.ofNat 64 m1
  swap
  · -- miss via `bne`
    have hnot : ¬ (tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1)) := by
      intro h
      rcases (hdec.mpr h).2 with h1 | ⟨h1, _⟩
      · exact hlt' h1
      · exact hne ((bv_eq_iff_toNat _ _).mpr (by rw [h1, hM1n]))
    obtain ⟨t, hstT, hpcT, hx10T, hrT, hmT⟩ := drt_miss_tail hcode s3 (by rw [hpc3', if_pos (by simpa using hne)])
    exact ⟨t, 27 + 1 + 1 + 2, 39 + 1 + 1 + 2, hst1'.trans (hst2'.trans (hst3'.trans hstT)), by decide, by decide,
      ((hr1.trans hr2 (fun _ h => h) (by simp)).trans hr3 (fun _ h => h) (by simp)).trans hrT
        (fun _ h => h) (by decide),
      fun a => (hmT a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a))), fun h => absurd h hnot,
      fun _ => ⟨by rw [hpcT, hr3 .x1 (by simp), hr2 .x1 (by simp), hx1], hx10T⟩⟩
  -- `bgeu a1, t1, miss`
  have hpc4 : s3.pc = DRT_BASE + BitVec.ofNat 64 (4 * 29) := by
    rw [hpc3', if_neg (by simpa using hne)]
  have hc4 : CodeAt img (DRT_BASE + BitVec.ofNat 64 (4 * 29)) dtBlkGe := CodeAt.sub hcode 29 1 (by decide)
  have hst4 := symRun_reloc dtSymGe dtIndepGe hc4 s3 hpc4 trivial
  set s4 := dtSymGe.res.st.toState s3 (dtSymGe.res.pc.eval s3 + (DRT_BASE + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
    with hs4
  have hst4' : Steps img s3 1 1 s4 := Steps.of_eq hst4 rfl rfl
  have hr4 : RegsPreserved [] s3 s4 := SymState.regsPreserved dtPresGe s3 _
  have hm4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil dtMemGe s3 _
  have e11' : s3.getReg .x11 = D0 := (hr3 .x11 (by simp)).trans ((hr2 .x11 (by simp)).trans e11)
  have e6' : s3.getReg .x6 = BitVec.ofNat 64 m0 := (hr3 .x6 (by simp)).trans ((hr2 .x6 (by simp)).trans e6)
  have hpc4' : s4.pc = if (!BitVec.ult D0 (BitVec.ofNat 64 m0)) = true then DRT_BASE + BitVec.ofNat 64 (4 * 32)
      else DRT_BASE + BitVec.ofNat 64 (4 * 30) := by
    simp only [hs4, SymState.toState_pc, dtSymGe.res, E.eval, CmpOp.eval, RegFile.get, e11', e6']
    split <;> decide
  have hD1eq : D1.toNat = m1 := by rw [hne, hM1n]
  by_cases hge : BitVec.ult D0 (BitVec.ofNat 64 m0) = true
  · -- hit via `bgeu` not taken
    have hin : tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1) :=
      hdec.mp ⟨(bv_toNat_zero_iff D2).mpr hz, Or.inr ⟨hD1eq, by rw [← hM0n]; exact (bv_ult_iff _ _).mp hge⟩⟩
    obtain ⟨t, hstT, hpcT, hx10T, hrT, hmT⟩ := drt_hit_tail hcode s4 (by rw [hpc4', if_neg (by simpa using hge)])
    exact ⟨t, 27 + 1 + 1 + 1 + 2, 39 + 1 + 1 + 1 + 2, hst1'.trans (hst2'.trans (hst3'.trans (hst4'.trans hstT))),
      by decide, by decide,
      (((hr1.trans hr2 (fun _ h => h) (by simp)).trans hr3 (fun _ h => h) (by simp)).trans hr4
        (fun _ h => h) (by simp)).trans hrT (fun _ h => h) (by decide),
      fun a => (hmT a).trans ((hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a)))),
      fun _ => ⟨hpcT, by rw [hx10T, hr4 .x3 (by simp), hr3 .x3 (by simp), hr2 .x3 (by simp), hx3']⟩,
      fun h => absurd hin h⟩
  · -- miss via `bgeu`
    have hnot : ¬ (tc * (m0 + 2 ^ 64 * m1) ≤ drA ans ∧ drA ans < (tc + 1) * (m0 + 2 ^ 64 * m1)) := by
      intro h
      rcases (hdec.mpr h).2 with h1 | ⟨_, h2⟩
      · exact hlt' h1
      · exact hge ((bv_ult_iff _ _).mpr (by rw [hM0n]; exact h2))
    obtain ⟨t, hstT, hpcT, hx10T, hrT, hmT⟩ := drt_miss_tail hcode s4 (by rw [hpc4', if_pos (by simpa using hge)])
    exact ⟨t, 27 + 1 + 1 + 1 + 2, 39 + 1 + 1 + 1 + 2,
      hst1'.trans (hst2'.trans (hst3'.trans (hst4'.trans hstT))), by decide, by decide,
      (((hr1.trans hr2 (fun _ h => h) (by simp)).trans hr3 (fun _ h => h) (by simp)).trans hr4
        (fun _ h => h) (by simp)).trans hrT (fun _ h => h) (by decide),
      fun a => (hmT a).trans ((hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a)))), fun h => absurd h hnot,
      fun _ => ⟨by rw [hpcT, hr4 .x1 (by simp), hr3 .x1 (by simp), hr2 .x1 (by simp), hx1], hx10T⟩⟩

/-! ### 6. The signer image -/

theorem drTestCode_eq : AutoLayout.SG_CODE_dr_test = drTestCode := by decide

theorem DRT_BASE_eq : AutoLayout.SG_PC_dr_test = DRT_BASE := rfl

/-- `dr_test` sits at sign word `1856`. -/
theorem codeAt_drTest_sign : CodeAt signImage DRT_BASE drTestCode := by
  have h := AutoLayout.codeAt_SG_dr_test
  rw [drTestCode_eq, DRT_BASE_eq] at h
  exact h

/-- The two `M` dwords of the type-`l / 2` constant block, read from the data blob. -/
theorem drt_const_M {s : MachineState} (hsel : SelTableAt s) (l : Nat) (hl : l < 4) :
    s.getMem (BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2))) =
      BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * (l / 2)))) ∧
    s.getMem (BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2) + 8)) =
      BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * (l / 2) + 1))) := by
  have h0 := DrLemmas.drConst_dword hsel (16 * (l / 2)) (by omega)
  have h1 := DrLemmas.drConst_dword hsel (16 * (l / 2) + 1) (by omega)
  have a0 : SEL_BASE + BitVec.ofNat 64 (10704 + 8 * (16 * (l / 2))) =
      BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2)) := by
    interval_cases l <;> decide
  have a1 : SEL_BASE + BitVec.ofNat 64 (10704 + 8 * (16 * (l / 2) + 1)) =
      BitVec.ofNat 64 (DR_CONST_ADDR + 128 * (l / 2) + 8) := by
    interval_cases l <;> decide
  rw [a0] at h0
  rw [a1] at h1
  exact ⟨h0, h1⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignDrTest
