import ShrincsGolfCandidate.F5d.CountBuild

/-!
# F5d · the split-prefix builder `sbuild` (sign image)

The split tables `splitPrefix l u` (`splitLo l ≤ u ≤ splitHi l`, 128 bits each, low word first) are no longer sign
data: after the count tables are built (`CountBuild`), an 18-word routine `sbuild` accumulates

  `H u = H (u - 1) + n(a, u) · n(b, s - u)`        (`splitPrefix_eq_add`)

in a 128-bit accumulator (`mul`, `mulhu`, carry by `sltu`), reading row `a = denseA l` of the count block forwards and
row `b = denseB l` backwards, and stores each prefix.

```
sbuild:  addi t0, zero, 0        # lo
         addi t1, zero, 0        # hi
loop:    ld   a5, 0(a1)          # n(a, u)
         ld   a6, 0(a2)          # n(b, s - u)
         mul  a7, a5, a6
         mulhu t2, a5, a6
         add  t0, t0, a7
         sltu t3, t0, a7         # carry
         add  t1, t1, t2
         add  t1, t1, t3
         sd   t0, 0(a0)
         sd   t1, 8(a0)
         addi a0, a0, 16
         addi a1, a1, 8
         addi a2, a2, -8
         addi a3, a3, -1
         bne  a3, zero, loop
         jalr zero, 0(t6)
```
-/

namespace ShrincsGolfCandidate.F5d.SplitBuild

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5d.DenseEval
open ShrincsGolfCandidate.F5d.CountBuild

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### 128-bit accumulation -/

theorem bv_mulhu_ofNat {X Y : Nat} (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 X) (BitVec.ofNat 64 Y) = BitVec.ofNat 64 (X * Y / 2 ^ 64) := by
  have hXY : X * Y < 2 ^ 128 := by
    calc X * Y < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hX hY
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  apply BitVec.eq_of_toNat_eq
  simp only [rv64_mulhu, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt hY, Nat.mod_eq_of_lt (by omega : X < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : Y < 2 ^ 128), Nat.mod_eq_of_lt hXY]

theorem acc128 (P X Y : Nat) (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) (hP : P + X * Y < 2 ^ 128) :
    BitVec.ofNat 64 (P % 2 ^ 64) + BitVec.ofNat 64 X * BitVec.ofNat 64 Y =
        BitVec.ofNat 64 ((P + X * Y) % 2 ^ 64) ∧
      BitVec.ofNat 64 (P / 2 ^ 64) + rv64_mulhu (BitVec.ofNat 64 X) (BitVec.ofNat 64 Y) +
        (if BitVec.ult (BitVec.ofNat 64 (P % 2 ^ 64) + BitVec.ofNat 64 X * BitVec.ofNat 64 Y)
            (BitVec.ofNat 64 X * BitVec.ofNat 64 Y) then 1#64 else 0#64) =
        BitVec.ofNat 64 ((P + X * Y) / 2 ^ 64) := by
  have hm : BitVec.ofNat 64 X * BitVec.ofNat 64 Y = BitVec.ofNat 64 (X * Y) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    exact (Nat.mul_mod X Y _).symm
  rw [hm, bv_mulhu_ofNat hX hY]
  generalize X * Y = M at hP ⊢
  have hlo : BitVec.ofNat 64 (P % 2 ^ 64) + BitVec.ofNat 64 M = BitVec.ofNat 64 ((P + M) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨hlo, ?_⟩
  rw [hlo]
  by_cases hc : (P + M) % 2 ^ 64 % 2 ^ 64 < M % 2 ^ 64
  · rw [if_pos (by simp only [BitVec.ult, BitVec.toNat_ofNat]; exact decide_eq_true hc)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [if_neg (by simp only [BitVec.ult, BitVec.toNat_ofNat]; exact fun h => hc (of_decide_eq_true h))]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem bv_add_m1 {r : Nat} (hr : 1 ≤ r) (hr' : r < 2 ^ 64) :
    BitVec.ofNat 64 r + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1) := by
  rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) by rfl, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem bv_add_m8 {r : Nat} (hr : 8 ≤ r) (hr' : r < 2 ^ 64) :
    BitVec.ofNat 64 r + 18446744073709551608#64 = BitVec.ofNat 64 (r - 8) := by
  rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) by rfl, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

/-! ### Blocks -/

def sbBlk (i n : Nat) : List (BitVec 32) := (CODE_sbuild.drop i).take n

/-- `sbuild`'s words 2 .. 27 (the loop and the return) sit at `C + 8`; its first two words sit in a stub (`SbCode`). -/
theorem sbCode {image : Image} {C : Word} (hcode : CodeAt image (C + 8#64) (CODE_sbuild.drop 2)) (i n : Nat)
    (h : 2 ≤ i ∧ i + n ≤ 28) : CodeAt image (C + BitVec.ofNat 64 (4 * i)) (sbBlk i n) := by
  obtain ⟨h1, h2⟩ := h
  have hs := CodeAt.sub hcode (i - 2) n (by simp only [List.length_drop, show CODE_sbuild.length = 28 from rfl]; omega)
  rw [List.drop_drop, show 2 + (i - 2) = i by omega] at hs
  have ha : C + 8#64 + BitVec.ofNat 64 (4 * (i - 2)) = C + BitVec.ofNat 64 (4 * i) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha] at hs; exact hs

/-- Where `sbuild` lives: its loop (words 2 .. 27) at `C + 8`, and a stub at `I`: words 0, 1, then `jal zero` to the
loop. -/
def SbCode (image : Image) (C I : Word) : Prop :=
  CodeAt image (C + 8#64) (CODE_sbuild.drop 2) ∧ CodeAt image I (sbBlk 0 2) ∧
    ∃ off : BitVec 21, (∀ t : MachineState, t.pc = I + 8#64 → fetch image t = some (.base (.JAL .x0 off))) ∧
      I + 8#64 + signExtend21 off = C + BitVec.ofNat 64 (4 * 2)

shrincs_block sbSymI := symRun {} (sbBlk 0 2) 0x1000#64 4
shrincs_block sbSymN := symRun {} (sbBlk 2 25) 0x1000#64 27

theorem sbIndepI : allPcIndep (sbBlk 0 2) = true := by decide
theorem sbIndepN : allPcIndep (sbBlk 2 25) = true := by decide

/-- The registers `sbuild` writes. -/
def sbClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x30]

theorem sbN_steps : sbSymN.res.steps = 25 := by decide
theorem sbN_cycles : sbSymN.res.cycles = 37 := by decide

section
variable {image : Image} {C : Word} (hcode : CodeAt image (C + 8#64) (CODE_sbuild.drop 2))
include hcode

theorem bv_add_neg {r c : Nat} (hc : c ≤ r) (hr' : r < 2 ^ 64) (hc' : 0 < c) (hc2 : c < 2 ^ 64) :
    BitVec.ofNat 64 r + BitVec.ofNat 64 (2 ^ 64 - c) = BitVec.ofNat 64 (r - c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- One loop iteration (words 2 to 26): two entries. -/
theorem sb_N2 (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 2)) (O Xp Yp r P X0 Y0 X1 Y1 : Nat)
    (hO : O + 32 ≤ 2 ^ 24) (hO8 : O % 8 = 0) (hXp : Xp + 16 ≤ 2 ^ 24) (hXp8 : Xp % 8 = 0)
    (hYp : Yp + 8 ≤ 2 ^ 24) (hYp8 : Yp % 8 = 0) (hYp' : 16 ≤ Yp) (hr : 2 ≤ r) (hr' : r < 2 ^ 20)
    (hX0 : X0 < 2 ^ 64) (hY0 : Y0 < 2 ^ 64) (hX1 : X1 < 2 ^ 64) (hY1 : Y1 < 2 ^ 64)
    (hP : P + X0 * Y0 + X1 * Y1 < 2 ^ 128)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 O) (h11 : u.getReg .x11 = BitVec.ofNat 64 Xp)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 Yp) (h13 : u.getReg .x13 = BitVec.ofNat 64 r)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (P % 2 ^ 64)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (P / 2 ^ 64))
    (hmX0 : u.getMem (BitVec.ofNat 64 Xp) = BitVec.ofNat 64 X0)
    (hmY0 : u.getMem (BitVec.ofNat 64 Yp) = BitVec.ofNat 64 Y0)
    (hmX1 : u.getMem (BitVec.ofNat 64 (Xp + 8)) = BitVec.ofNat 64 X1)
    (hmY1 : u.getMem (BitVec.ofNat 64 (Yp - 8)) = BitVec.ofNat 64 Y1) :
    ∃ v, Steps image u 25 37 v ∧
      v.pc = (if r - 2 ≠ 0 then C + BitVec.ofNat 64 (4 * 2) else C + BitVec.ofNat 64 (4 * 27)) ∧
      v.getReg .x10 = BitVec.ofNat 64 (O + 32) ∧ v.getReg .x11 = BitVec.ofNat 64 (Xp + 16) ∧
      v.getReg .x12 = BitVec.ofNat 64 (Yp - 16) ∧ v.getReg .x13 = BitVec.ofNat 64 (r - 2) ∧
      v.getReg .x5 = BitVec.ofNat 64 ((P + X0 * Y0 + X1 * Y1) % 2 ^ 64) ∧
      v.getReg .x6 = BitVec.ofNat 64 ((P + X0 * Y0 + X1 * Y1) / 2 ^ 64) ∧
      v.getMem (BitVec.ofNat 64 O) = BitVec.ofNat 64 ((P + X0 * Y0) % 2 ^ 64) ∧
      v.getMem (BitVec.ofNat 64 (O + 8)) = BitVec.ofNat 64 ((P + X0 * Y0) / 2 ^ 64) ∧
      v.getMem (BitVec.ofNat 64 (O + 16)) = BitVec.ofNat 64 ((P + X0 * Y0 + X1 * Y1) % 2 ^ 64) ∧
      v.getMem (BitVec.ofNat 64 (O + 24)) = BitVec.ofNat 64 ((P + X0 * Y0 + X1 * Y1) / 2 ^ 64) ∧
      (∀ a, a ≠ BitVec.ofNat 64 O → a ≠ BitVec.ofNat 64 (O + 8) → a ≠ BitVec.ofNat 64 (O + 16) →
        a ≠ BitVec.ofNat 64 (O + 24) → v.getMem a = u.getMem a) ∧
      RegsPreserved sbClob u v := by
  obtain ⟨hlo1, hhi1⟩ := acc128 P X0 Y0 hX0 hY0 (by omega)
  obtain ⟨hlo2, hhi2⟩ := acc128 (P + X0 * Y0) X1 Y1 hX1 hY1 hP
  have hhi1' : BitVec.ofNat 64 (P / 2 ^ 64) + rv64_mulhu (BitVec.ofNat 64 X0) (BitVec.ofNat 64 Y0) +
      (if BitVec.ult (BitVec.ofNat 64 (P % 2 ^ 64) + BitVec.ofNat 64 X0 * BitVec.ofNat 64 Y0)
          (BitVec.ofNat 64 X0 * BitVec.ofNat 64 Y0) then (1 : Word) else 0) =
      BitVec.ofNat 64 ((P + X0 * Y0) / 2 ^ 64) := hhi1
  have e8 : BitVec.ofNat 64 O + 8#64 = BitVec.ofNat 64 (O + 8) := bv_ofNat_add _ _
  have e16 : BitVec.ofNat 64 O + 16#64 = BitVec.ofNat 64 (O + 16) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 O + 24#64 = BitVec.ofNat 64 (O + 24) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 O + 32#64 = BitVec.ofNat 64 (O + 32) := bv_ofNat_add _ _
  have x8 : BitVec.ofNat 64 Xp + 8#64 = BitVec.ofNat 64 (Xp + 8) := bv_ofNat_add _ _
  have x16 : BitVec.ofNat 64 Xp + 16#64 = BitVec.ofNat 64 (Xp + 16) := bv_ofNat_add _ _
  have y8 : BitVec.ofNat 64 Yp + 18446744073709551608#64 = BitVec.ofNat 64 (Yp - 8) := by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have y16 : BitVec.ofNat 64 Yp + 18446744073709551600#64 = BitVec.ofNat 64 (Yp - 16) := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have r2 : BitVec.ofNat 64 r + 18446744073709551614#64 = BitVec.ofNat 64 (r - 2) := by
    rw [show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hobl : sbSymN.res.obligs u := by
    simp only [Result.obligs, sbSymN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, h12,
      BitVec.add_zero, e8, e16, e24, x8, y8]
    and_intros
    all_goals first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
      | exact bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have hst := symRun_reloc sbSymN sbIndepN (sbCode hcode 2 25 (by decide)) u hpc hobl
  set v := sbSymN.res.st.toState u (sbSymN.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
    with hv
  have n01 : BitVec.ofNat 64 O ≠ BitVec.ofNat 64 (O + 8) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n02 : BitVec.ofNat 64 O ≠ BitVec.ofNat 64 (O + 16) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n03 : BitVec.ofNat 64 O ≠ BitVec.ofNat 64 (O + 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12 : BitVec.ofNat 64 (O + 8) ≠ BitVec.ofNat 64 (O + 16) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n13 : BitVec.ofNat 64 (O + 8) ≠ BitVec.ofNat 64 (O + 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n23 : BitVec.ofNat 64 (O + 16) ≠ BitVec.ofNat 64 (O + 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  refine ⟨v, Steps.of_eq hst sbN_steps sbN_cycles, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved (by decide) u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, sbSymN.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 2 2 27 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h13]
    rw [bne_iff_ne, ne_eq, r2]
    constructor
    · intro h h0; apply h; rw [h0]
    · intro h h0; apply h
      have := congrArg BitVec.toNat h0
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
  · rw [hv]; simp only [SymState.toState_getReg, sbSymN.res, RegFile.get, E.eval, BinOp.eval, h10, e32]
  · rw [hv]; simp only [SymState.toState_getReg, sbSymN.res, RegFile.get, E.eval, BinOp.eval, h11, x16]
  · rw [hv]; simp only [SymState.toState_getReg, sbSymN.res, RegFile.get, E.eval, BinOp.eval, h12, y16]
  · rw [hv]; simp only [SymState.toState_getReg, sbSymN.res, RegFile.get, E.eval, BinOp.eval, h13, r2]
  · rw [hv]; simp only [SymState.toState_getReg, sbSymN.res, RegFile.get, E.eval, BinOp.eval, h5, h11, h12,
      BitVec.add_zero, x8, y8, hmX0, hmY0, hmX1, hmY1]
    rw [hlo1]; exact hlo2
  · rw [hv]; simp only [SymState.toState_getReg, sbSymN.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h11, h12,
      BitVec.add_zero, x8, y8, hmX0, hmY0, hmX1, hmY1]
    rw [hhi1', hlo1]; exact hhi2
  · rw [hv]
    simp only [SymState.toState_getMem, sbSymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h10, h11, h12,
      BitVec.add_zero, x8, y8, hmX0, hmY0, hmX1, hmY1, e8, e16, e24, n01, n02, n03, n01.symm, n02.symm, n03.symm, ↓reduceIte]
    exact hlo1
  · rw [hv]
    simp only [SymState.toState_getMem, sbSymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h6, h10, h11, h12,
      BitVec.add_zero, x8, y8, hmX0, hmY0, hmX1, hmY1, e8, e16, e24, n12, n13, n12.symm, n13.symm, ↓reduceIte]
    exact hhi1
  · rw [hv]
    simp only [SymState.toState_getMem, sbSymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h10, h11, h12,
      BitVec.add_zero, x8, y8, hmX0, hmY0, hmX1, hmY1, e8, e16, e24, n23, n23.symm, ↓reduceIte]
    rw [hlo1]; exact hlo2
  · rw [hv]
    simp only [SymState.toState_getMem, sbSymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h6, h10, h11, h12,
      BitVec.add_zero, x8, y8, hmX0, hmY0, hmX1, hmY1, e8, e16, e24, ↓reduceIte]
    rw [hhi1', hlo1]; exact hhi2
  · intro a h1 h2 h3 h4
    rw [hv]
    simp only [SymState.toState_getMem, sbSymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, BitVec.add_zero,
      e8, e16, e24, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, ↓reduceIte]

/-- The loop: iterations (of two entries) `t .. n - 1`. -/
theorem sb_loop (O0 X0 Y0 n : Nat) (Xf Yf Q : Nat → Nat)
    (hO : O0 + 32 * n ≤ 2 ^ 24) (hO8 : O0 % 8 = 0) (hX0 : X0 + 16 * n ≤ O0) (hX8 : X0 % 8 = 0)
    (hY0 : Y0 + 8 ≤ O0) (hY8 : Y0 % 8 = 0) (hYn : 16 * n ≤ Y0) (hn : n < 2 ^ 19)
    (hXf : ∀ t < 2 * n, Xf t < 2 ^ 64) (hYf : ∀ t < 2 * n, Yf t < 2 ^ 64)
    (hQ : ∀ t < 2 * n, Q (t + 1) = Q t + Xf t * Yf t) (hQlt : ∀ t ≤ 2 * n, Q t < 2 ^ 128) :
    ∀ k t (u : MachineState), t + k = n → 1 ≤ k →
      u.pc = C + BitVec.ofNat 64 (4 * 2) →
      u.getReg .x10 = BitVec.ofNat 64 (O0 + 32 * t) → u.getReg .x11 = BitVec.ofNat 64 (X0 + 16 * t) →
      u.getReg .x12 = BitVec.ofNat 64 (Y0 - 16 * t) → u.getReg .x13 = BitVec.ofNat 64 (2 * k) →
      u.getReg .x5 = BitVec.ofNat 64 (Q (2 * t) % 2 ^ 64) → u.getReg .x6 = BitVec.ofNat 64 (Q (2 * t) / 2 ^ 64) →
      (∀ t' < 2 * n, u.getMem (BitVec.ofNat 64 (X0 + 8 * t')) = BitVec.ofNat 64 (Xf t')) →
      (∀ t' < 2 * n, u.getMem (BitVec.ofNat 64 (Y0 - 8 * t')) = BitVec.ofNat 64 (Yf t')) →
      ∃ v, Steps image u (25 * k) (37 * k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 27) ∧
        v.getReg .x10 = BitVec.ofNat 64 (O0 + 32 * n) ∧
        (∀ t', 2 * t ≤ t' → t' < 2 * n →
          v.getMem (BitVec.ofNat 64 (O0 + 16 * t')) = BitVec.ofNat 64 (Q (t' + 1) % 2 ^ 64) ∧
          v.getMem (BitVec.ofNat 64 (O0 + 16 * t' + 8)) = BitVec.ofNat 64 (Q (t' + 1) / 2 ^ 64)) ∧
        (∀ a : Word, (a.toNat < O0 + 32 * t ∨ O0 + 32 * n ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        RegsPreserved sbClob u v := by
  intro k
  induction k with
  | zero => intro t u _ hk; omega
  | succ k ih =>
    intro t u htk _ hpc h10 h11 h12 h13 h5 h6 hX hY
    have hP1 := hQ (2 * t) (by omega)
    have hP2 := hQ (2 * t + 1) (by omega)
    have hPlt := hQlt (2 * t + 2) (by omega)
    rw [hP2, hP1] at hPlt
    obtain ⟨v, hst, hpcv, h10v, h11v, h12v, h13v, h5v, h6v, hm0, hm8, hm16, hm24, hmo, hreg⟩ :=
      sb_N2 hcode u hpc (O0 + 32 * t) (X0 + 16 * t) (Y0 - 16 * t) (2 * (k + 1)) (Q (2 * t))
        (Xf (2 * t)) (Yf (2 * t)) (Xf (2 * t + 1)) (Yf (2 * t + 1))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hXf _ (by omega)) (hYf _ (by omega)) (hXf _ (by omega)) (hYf _ (by omega)) hPlt h10 h11 h12 h13 h5 h6
        (by rw [show X0 + 16 * t = X0 + 8 * (2 * t) by omega]; exact hX _ (by omega))
        (by rw [show Y0 - 16 * t = Y0 - 8 * (2 * t) by omega]; exact hY _ (by omega))
        (by rw [show X0 + 16 * t + 8 = X0 + 8 * (2 * t + 1) by omega]; exact hX _ (by omega))
        (by rw [show Y0 - 16 * t - 8 = Y0 - 8 * (2 * t + 1) by omega]; exact hY _ (by omega))
    rw [← hP1] at hm0 hm8
    rw [← hP1, ← hP2] at h5v h6v hm16 hm24
    have hneO : ∀ a : Word, (a.toNat < O0 + 32 * t ∨ O0 + 32 * n ≤ a.toNat) →
        a ≠ BitVec.ofNat 64 (O0 + 32 * t) ∧ a ≠ BitVec.ofNat 64 (O0 + 32 * t + 8) ∧
        a ≠ BitVec.ofNat 64 (O0 + 32 * t + 16) ∧ a ≠ BitVec.ofNat 64 (O0 + 32 * t + 24) := by
      intro a ha
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    have hrd : ∀ x, (x < O0 + 32 * t ∨ O0 + 32 * t + 32 ≤ x) → x < 2 ^ 64 →
        BitVec.ofNat 64 x ≠ BitVec.ofNat 64 (O0 + 32 * t) ∧ BitVec.ofNat 64 x ≠ BitVec.ofNat 64 (O0 + 32 * t + 8) ∧
        BitVec.ofNat 64 x ≠ BitVec.ofNat 64 (O0 + 32 * t + 16) ∧
        BitVec.ofNat 64 x ≠ BitVec.ofNat 64 (O0 + 32 * t + 24) := by
      intro x hx hx'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
    have hpair : ∀ t', 2 * t ≤ t' → t' < 2 * t + 2 →
        v.getMem (BitVec.ofNat 64 (O0 + 16 * t')) = BitVec.ofNat 64 (Q (t' + 1) % 2 ^ 64) ∧
        v.getMem (BitVec.ofNat 64 (O0 + 16 * t' + 8)) = BitVec.ofNat 64 (Q (t' + 1) / 2 ^ 64) := by
      intro t' h1 h2
      by_cases ht : t' = 2 * t
      · subst ht
        rw [show O0 + 16 * (2 * t) = O0 + 32 * t by ring]; exact ⟨hm0, hm8⟩
      · obtain rfl : t' = 2 * t + 1 := by omega
        rw [show O0 + 16 * (2 * t + 1) = O0 + 32 * t + 16 by ring,
          show O0 + 32 * t + 16 + 8 = O0 + 32 * t + 24 by ring]
        exact ⟨hm16, hm24⟩
    by_cases hlast : k = 0
    · subst hlast
      refine ⟨v, Steps.of_eq hst (by omega) (by omega), by rw [hpcv, if_neg (by omega)],
        by rw [h10v]; congr 1; omega, ?_, ?_, hreg⟩
      · intro t' h1 h2
        exact hpair t' h1 (by omega)
      · intro a ha
        obtain ⟨a1, a2, a3, a4⟩ := hneO a ha
        exact hmo a a1 a2 a3 a4
    · have hpcv' : v.pc = C + BitVec.ofNat 64 (4 * 2) := by rw [hpcv, if_pos (by omega)]
      obtain ⟨w, hst2, hpcw, h10w, hmw, hmow, hregw⟩ := ih (t + 1) v (by omega) (by omega) hpcv'
        (by rw [h10v, show O0 + 32 * t + 32 = O0 + 32 * (t + 1) by ring])
        (by rw [h11v, show X0 + 16 * t + 16 = X0 + 16 * (t + 1) by ring])
        (by rw [h12v, show Y0 - 16 * t - 16 = Y0 - 16 * (t + 1) by omega])
        (by rw [h13v, show 2 * (k + 1) - 2 = 2 * k by omega])
        (by rw [h5v, show 2 * (t + 1) = 2 * t + 1 + 1 by ring]) (by rw [h6v, show 2 * (t + 1) = 2 * t + 1 + 1 by ring])
        (fun t' ht' => by
          obtain ⟨a1, a2, a3, a4⟩ := hrd (X0 + 8 * t') (by omega) (by omega)
          rw [hmo _ a1 a2 a3 a4]; exact hX t' ht')
        (fun t' ht' => by
          obtain ⟨a1, a2, a3, a4⟩ := hrd (Y0 - 8 * t') (by omega) (by omega)
          rw [hmo _ a1 a2 a3 a4]; exact hY t' ht')
      refine ⟨w, Steps.of_eq (hst.trans hst2) (by ring) (by ring), hpcw, h10w, ?_, ?_,
        hreg.trans hregw (fun _ h => h) (fun _ h => h)⟩
      · intro t' h1 h2
        by_cases ht : t' < 2 * t + 2
        · rw [hmow _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hmow _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hpair t' h1 ht
        · exact hmw t' (by omega) h2
      · intro a ha
        rw [hmow a (by omega)]
        obtain ⟨a1, a2, a3, a4⟩ := hneO a ha
        exact hmo a a1 a2 a3 a4

end

/-! ### One layer -/

theorem sbVals :
    splitLo 0 = 24 ∧ splitLo 1 = 55 ∧ splitLo 2 = 49 ∧ splitLo 3 = 171 ∧
    splitHi 0 = 385 ∧ splitHi 1 = 462 ∧ splitHi 2 = 510 ∧ splitHi 3 = 680 ∧
    htTargetSum 0 = 444 ∧ htTargetSum 1 = 517 ∧ htTargetSum 2 = 610 ∧ htTargetSum 3 = 851 ∧
    denseA 0 = 11 ∧ denseA 1 = 11 ∧ denseA 2 = 10 ∧ denseA 3 = 10 ∧
    denseSplitBase 0 = 0xff8d80 ∧ denseSplitBase 1 = 0xffa420 ∧ denseSplitBase 2 = 0xffbda0 ∧
    denseSplitBase 3 = 0xffda80 := by decide

/-- Facts of one layer (numerals of the layout). -/
theorem sbFacts (l : Fin 4) :
    splitLo l ≤ splitHi l ∧ splitHi l ≤ htTargetSum l ∧ htTargetSum l - splitLo l ≤ denseU l ∧
      splitHi l ≤ denseU l ∧ denseA l ≤ denseB l ∧
      denseCountBase l + cbS l * (denseB l + 1) ≤ 0xff8d80 ∧ 0xff8d80 ≤ denseSplitBase l ∧
      denseSplitBase l + 16 * (splitHi l + 1 - splitLo l) ≤ 0xfffa60 ∧ denseSplitBase l % 8 = 0 ∧
      splitHi l + 1 - splitLo l < 2 ^ 20 ∧ 8 * (splitHi l + 1 - splitLo l) ≤ 8 * (htTargetSum l - splitLo l) + 8 ∧
      denseCountBase l % 8 = 0 ∧ cbS l = 8 * (denseU l + 1) ∧ (splitHi l + 1 - splitLo l) % 2 = 0 := by
  fin_cases l <;> decide

/-- The split entries of layer `l`. -/
def SbDone (l : Fin 4) (s : MachineState) : Prop :=
  ∀ u : Nat, splitLo l ≤ u → u ≤ splitHi l →
    s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l))) =
        BitVec.ofNat 64 (splitPrefix l u) ∧
      s.getMem (BitVec.ofNat 64 (denseSplitBase l + 16 * (u - splitLo l) + 8)) =
        BitVec.ofNat 64 (splitPrefix l u / 2 ^ 64)

def sbN (l : Fin 4) : Nat := splitHi l + 1 - splitLo l
def sbX (l : Fin 4) : Nat := denseCountBase l + cbS l * denseA l + 8 * splitLo l
def sbY (l : Fin 4) : Nat := denseCountBase l + cbS l * denseB l + 8 * (htTargetSum l - splitLo l)
def sbLayerSteps (l : Fin 4) : Nat := 2 + 1 + 25 * (sbN l / 2) + 1
def sbLayerCycles (l : Fin 4) : Nat := 2 + 1 + 37 * (sbN l / 2) + 1

theorem sb_layer {image : Image} {C I : Word} (hcode : SbCode image C I) (l : Fin 4)
    (u : MachineState) (hpc : u.pc = I)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (sbX l))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 (sbY l)) (h13 : u.getReg .x13 = BitVec.ofNat 64 (sbN l))
    (hD : CbDone l u (denseB l + 1)) :
    ∃ v, Steps image u (sbLayerSteps l) (sbLayerCycles l) v ∧ v.pc = u.getReg .x31 &&& ~~~1#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l + 16 * sbN l) ∧ SbDone l v ∧
      (∀ a : Word, (a.toNat < denseSplitBase l ∨ denseSplitBase l + 16 * sbN l ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved sbClob u v := by
  obtain ⟨hlh, hhs, hsU, hhU, hab, hcnt, hsb0, hsbE, hsb8, hn20, hnY, hcb8, hS, hev⟩ := sbFacts l
  obtain ⟨_, _, hTop, _, _, _, _, _, _, _, _⟩ := cbFacts l
  have hSa : cbS l * denseA l ≤ cbS l * denseB l := cbS_mono l hab
  have hSb : cbS l * (denseB l + 1) = cbS l * denseB l + cbS l := cbS_succ l _
  have hSa8 : (cbS l * denseA l) % 8 = 0 := by rw [hS, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  have hSb8 : (cbS l * denseB l) % 8 = 0 := by rw [hS, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  -- words 0, 1
  obtain ⟨hrows, hI, offI, hjI, hoffI⟩ := hcode
  have hstI0 := symRun_reloc sbSymI sbIndepI hI u hpc (by simp [Result.obligs, sbSymI.res, Oblig.all])
  set u0 := sbSymI.res.st.toState u (sbSymI.res.pc.eval u + (I - 0x1000#64)) with hu0
  have hu0pc : u0.pc = I + 8#64 := by
    rw [hu0]; simp only [SymState.toState_pc, sbSymI.res, E.eval]
    first | exact bv_reloc_pc0 I 8#64 | (rw [← bv_reloc_pc0 I 8#64]; rfl)
  have hstJI : Steps image u0 1 1 (u0.setPC (u0.pc + signExtend21 offI)) := Steps.of_jal_x (hjI u0 hu0pc)
  have hstI := hstI0.trans hstJI
  set u1 := u0.setPC (u0.pc + signExtend21 offI) with hu1
  have hg1 : ∀ r, u1.getReg r = u0.getReg r := fun r => by rw [hu1, MachineState.getReg_setPC]
  have hregI : RegsPreserved [.x5, .x6] u u1 := fun r hr => by
    rw [hg1]; exact SymState.regsPreserved (by decide) u _ r hr
  have hmemI : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl u _ a
  have hu1pc : u1.pc = C + BitVec.ofNat 64 (4 * 2) := by
    rw [hu1]; show u0.pc + signExtend21 offI = _; rw [hu0pc, hoffI]
  have hu1_5 : u1.getReg .x5 = 0#64 := by
    rw [hg1, hu0]; simp only [SymState.toState_getReg, sbSymI.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_6 : u1.getReg .x6 = 0#64 := by
    rw [hg1, hu0]; simp only [SymState.toState_getReg, sbSymI.res, RegFile.get, E.eval, BinOp.eval]
  set Q : Nat → Nat := fun t => splitBefore l (splitLo l + t) with hQdef
  have hQ0 : Q 0 = 0 := by rw [hQdef]; simp only [Nat.add_zero]; exact splitBefore_lo l
  have hn1 : 1 ≤ sbN l := by unfold sbN; omega
  have hev' : sbN l % 2 = 0 := hev
  obtain ⟨v, hstL, hpcv, h10v, hmv, hmov, hregv⟩ := sb_loop hrows (denseSplitBase l) (sbX l) (sbY l) (sbN l / 2)
    (fun t => cnt (htW l) (denseA l) (splitLo l + t))
    (fun t => cnt (htW l) (denseB l) (htTargetSum l - (splitLo l + t))) Q
    (by unfold sbN; omega) hsb8 (by unfold sbX sbN; omega) (by unfold sbX; omega) (by unfold sbY; omega)
    (by unfold sbY; omega) (by unfold sbY sbN; omega) (by unfold sbN; omega)
    (fun t _ => cnt_lt_pow64 l hab _) (fun t _ => cnt_lt_pow64 l le_rfl _)
    (fun t ht => by
      rw [hQdef]; dsimp only
      rw [show splitLo l + (t + 1) = splitLo l + t + 1 by omega, ← splitPrefix_eq_splitBefore,
        splitPrefix_eq_add l (by unfold sbN at ht; omega)])
    (fun t _ => lt_of_le_of_lt (splitBefore_le_splitPrefix l _) (splitPrefix_lt_pow128 l _))
    (sbN l / 2) 0 u1 (by omega) (by omega) hu1pc
    (by rw [hregI .x10 (by decide), h10]; simp) (by rw [hregI .x11 (by decide), h11]; simp)
    (by rw [hregI .x12 (by decide), h12]; simp) (by rw [hregI .x13 (by decide), h13]; congr 1; omega)
    (by rw [hu1_5, hQ0]; rfl) (by rw [hu1_6, hQ0]; rfl)
    (fun t' ht' => by
      rw [hmemI]
      have := hD (denseA l) (by omega) (splitLo l + t') (by unfold sbN at ht'; omega)
      rw [show sbX l + 8 * t' = denseCountBase l + cbS l * denseA l + 8 * (splitLo l + t') by unfold sbX; ring]
      exact this)
    (fun t' ht' => by
      rw [hmemI]
      have := hD (denseB l) (by omega) (htTargetSum l - (splitLo l + t')) (by unfold sbN at ht'; omega)
      rw [show sbY l - 8 * t' = denseCountBase l + cbS l * denseB l + 8 * (htTargetSum l - (splitLo l + t')) by
        unfold sbY; unfold sbN at ht'; omega]
      exact this)
  -- word 17: `jalr zero, 0(t6)`
  have hf : fetch image v = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at (sbCode hrows 27 1 (by decide)) 0 0x000f8067#32 rfl v
      (by rw [hpcv]; exact (BitVec.add_zero _).symm)]; rfl
  have hstJ := Steps.of_jalr0 hf
  have h31 : v.getReg .x31 = u.getReg .x31 := by
    rw [hregv .x31 (by decide), hregI .x31 (by decide)]
  refine ⟨_, Steps.of_eq ((hstI.trans hstL).trans hstJ) (by simp [sbSymI.res, sbLayerSteps])
      (by simp [sbSymI.res, sbLayerCycles]), ?_, ?_, ?_, ?_, ?_⟩
  · show v.getReg .x31 &&& ~~~1#64 = _; rw [h31]
  · rw [MachineState.getReg_setPC, h10v]; congr 1; omega
  · intro uu h1 h2
    obtain ⟨e0, e8⟩ := hmv (uu - splitLo l) (Nat.zero_le _) (by unfold sbN; omega)
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, e0, e8]
    have hq : Q (uu - splitLo l + 1) = splitPrefix l uu := by
      rw [hQdef]; dsimp only
      rw [show splitLo l + (uu - splitLo l + 1) = uu + 1 by omega]; rfl
    rw [hq]
    refine ⟨?_, rfl⟩
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro a ha
    rw [MachineState.getMem_setPC, hmov a (by omega), hmemI]
  · intro r hr
    rw [MachineState.getReg_setPC, hregv r hr, hregI r (fun h => hr (by simp [sbClob] at h ⊢; tauto))]

/-! ### The split driver -/

/-- `jal t6, sbuild` from `P`: layer `l`'s split entries, back at `P + 4`. -/
theorem sb_call {image : Image} {C I : Word} (hcode : SbCode image C I) (l : Fin 4)
    (u : MachineState) (P : Word) (off : BitVec 21) (hpc : u.pc = P)
    (hf : fetch image u = some (.base (.JAL .x31 off))) (hoff : P + signExtend21 off = I)
    (hal : (P + 4#64) &&& ~~~1#64 = P + 4#64)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (sbX l))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 (sbY l)) (h13 : u.getReg .x13 = BitVec.ofNat 64 (sbN l))
    (hD : CbDone l u (denseB l + 1)) :
    ∃ v, Steps image u (1 + sbLayerSteps l) (1 + sbLayerCycles l) v ∧ v.pc = P + 4#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l + 16 * sbN l) ∧ SbDone l v ∧
      (∀ a : Word, (a.toNat < denseSplitBase l ∨ denseSplitBase l + 16 * sbN l ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved (.x31 :: sbClob) u v := by
  have hst := Steps.of_jal_x hf
  set u1 := (u.setReg .x31 (u.pc + 4#64)).setPC (u.pc + signExtend21 off) with hu1
  have hg : ∀ r, r ≠ .x31 → u1.getReg r = u.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hm : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨v, hstL, hpcv, h10', hD', hmo, hreg⟩ := sb_layer hcode l u1 (by rw [hu1]; show u.pc + _ = _; rw [hpc, hoff])
    (by rw [hg _ (by decide), h10]) (by rw [hg _ (by decide), h11]) (by rw [hg _ (by decide), h12])
    (by rw [hg _ (by decide), h13]) (fun i' hi j hj => by rw [hm]; exact hD i' hi j hj)
  have h31 : u1.getReg .x31 = P + 4#64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
  refine ⟨v, Steps.of_eq (hst.trans hstL) rfl rfl, by rw [hpcv, h31, hal], h10', hD',
    fun a ha => by rw [hmo a ha, hm], fun r hr => ?_⟩
  rw [hreg r (fun h => hr (List.mem_cons_of_mem _ h)), hg r (fun h => hr (by rw [h]; exact List.mem_cons_self))]

def sdBlk0 : List (BitVec 32) := [0x00ff9537#32, 0xd8050513#32, 0x00fd05b7#32, 0x35058593#32, 0x00fd2637#32, 0xcd860613#32, 0x16a00693#32]
shrincs_block sdSym0 := symRun {} sdBlk0 0x1000#64 9
theorem sdIndep0 : allPcIndep sdBlk0 = true := by decide

theorem sd_P0 {image : Image} {P : Word} (hc : CodeAt image P sdBlk0) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase 0) ∧ v.getReg .x11 = BitVec.ofNat 64 (sbX 0) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 0) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 0) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x10, .x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSym0 sdIndep0 hc u hpc (by simp [Result.obligs, sdSym0.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSym0.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSym0.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def sdBlk1 : List (BitVec 32) := [0x00ffa537#32, 0x42050513#32, 0x00fdc5b7#32, 0xf7058593#32, 0x00fdd637#32, 0xc2860613#32, 0x19800693#32]
shrincs_block sdSym1 := symRun {} sdBlk1 0x1000#64 9
theorem sdIndep1 : allPcIndep sdBlk1 = true := by decide

theorem sd_P1 {image : Image} {P : Word} (hc : CodeAt image P sdBlk1) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase 1) ∧ v.getReg .x11 = BitVec.ofNat 64 (sbX 1) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 1) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 1) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x10, .x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSym1 sdIndep1 hc u hpc (by simp [Result.obligs, sdSym1.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSym1.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSym1.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def sdBlk2 : List (BitVec 32) := [0x00ffc537#32, 0xda050513#32, 0x00fe85b7#32, 0xf0058593#32, 0x00fea637#32, 0x09060613#32, 0x1ce00693#32]
shrincs_block sdSym2 := symRun {} sdBlk2 0x1000#64 9
theorem sdIndep2 : allPcIndep sdBlk2 = true := by decide

theorem sd_P2 {image : Image} {P : Word} (hc : CodeAt image P sdBlk2) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase 2) ∧ v.getReg .x11 = BitVec.ofNat 64 (sbX 2) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 2) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 2) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x10, .x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSym2 sdIndep2 hc u hpc (by simp [Result.obligs, sdSym2.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSym2.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSym2.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def sdBlk3 : List (BitVec 32) := [0x00ffe537#32, 0xa8050513#32, 0x00ff85b7#32, 0xd5858593#32, 0x00ff9637#32, 0xd4060613#32, 0x1fe00693#32]
shrincs_block sdSym3 := symRun {} sdBlk3 0x1000#64 9
theorem sdIndep3 : allPcIndep sdBlk3 = true := by decide

theorem sd_P3 {image : Image} {P : Word} (hc : CodeAt image P sdBlk3) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase 3) ∧ v.getReg .x11 = BitVec.ofNat 64 (sbX 3) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 3) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 3) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x10, .x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSym3 sdIndep3 hc u hpc (by simp [Result.obligs, sdSym3.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSym3.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSym3.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def sbRegs : List Reg := [.x10, .x11, .x12, .x13] ++ .x31 :: sbClob

def SbLayerRun (image : Image) (l : Fin 4) (Q Q' : Word) : Prop :=
  ∀ u : MachineState, u.pc = Q → CbDone l u (denseB l + 1) →
    ∃ v, Steps image u (8 + sbLayerSteps l) (8 + sbLayerCycles l) v ∧ v.pc = Q' ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l + 16 * sbN l) ∧ SbDone l v ∧
      (∀ a : Word, (a.toNat < denseSplitBase l ∨ denseSplitBase l + 16 * sbN l ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved sbRegs u v

theorem sd_layer {image : Image} {C I P : Word} (hcode : SbCode image C I) (l : Fin 4)
    (hblk : ∀ u : MachineState, u.pc = P → ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l) ∧ v.getReg .x11 = BitVec.ofNat 64 (sbX l) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY l) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN l) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x10, .x11, .x12, .x13] u v)
    (off : BitVec 21) (hj : ∀ t : MachineState, t.pc = P + 28#64 → fetch image t = some (.base (.JAL .x31 off)))
    (hoff : P + 28#64 + signExtend21 off = I) (hal : (P + 28#64 + 4#64) &&& ~~~1#64 = P + 28#64 + 4#64) :
    SbLayerRun image l P (P + 28#64 + 4#64) := by
  intro u hpc hD
  obtain ⟨v1, hs1, hpc1, h10, h11, h12, h13, hm1, hr1⟩ := hblk u hpc
  obtain ⟨v, hs2, hpc2, h10', hS, hfr, hr2⟩ := sb_call hcode l v1 (P + 28#64) off hpc1 (hj v1 hpc1) hoff
    hal h10 h11 h12 h13 (fun i' hi j hj => by rw [hm1]; exact hD i' hi j hj)
  refine ⟨v, Steps.of_eq (hs1.trans hs2) (by omega) (by omega), hpc2, h10', hS, fun a ha => by rw [hfr a ha, hm1],
    fun r hr => ?_⟩
  rw [hr2 r (fun h => hr (by simp only [sbRegs, List.mem_append]; exact Or.inr h)),
    hr1 r (fun h => hr (by simp only [sbRegs, List.mem_append]; exact Or.inl h))]

def sdBlkC1 : List (BitVec 32) := [0x00fdc5b7#32, 0xf7058593#32, 0x00fdd637#32, 0xc2860613#32, 0x19800693#32]
shrincs_block sdSymC1 := symRun {} sdBlkC1 0x1000#64 7
theorem sdIndepC1 : allPcIndep sdBlkC1 = true := by decide

theorem sd_PC1 {image : Image} {P : Word} (hc : CodeAt image P sdBlkC1) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 5 5 v ∧ v.pc = P + 20#64 ∧
      v.getReg .x11 = BitVec.ofNat 64 (sbX 1) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 1) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 1) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSymC1 sdIndepC1 hc u hpc (by simp [Result.obligs, sdSymC1.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSymC1.res, E.eval]; first | exact bv_reloc_pc0 P 20#64 | (rw [← bv_reloc_pc0 P 20#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSymC1.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def sdBlkC2 : List (BitVec 32) := [0x00fe85b7#32, 0xf0058593#32, 0x00fea637#32, 0x09060613#32, 0x1ce00693#32]
shrincs_block sdSymC2 := symRun {} sdBlkC2 0x1000#64 7
theorem sdIndepC2 : allPcIndep sdBlkC2 = true := by decide

theorem sd_PC2 {image : Image} {P : Word} (hc : CodeAt image P sdBlkC2) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 5 5 v ∧ v.pc = P + 20#64 ∧
      v.getReg .x11 = BitVec.ofNat 64 (sbX 2) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 2) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 2) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSymC2 sdIndepC2 hc u hpc (by simp [Result.obligs, sdSymC2.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSymC2.res, E.eval]; first | exact bv_reloc_pc0 P 20#64 | (rw [← bv_reloc_pc0 P 20#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSymC2.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def sdBlkC3 : List (BitVec 32) := [0x00ff85b7#32, 0xd5858593#32, 0x00ff9637#32, 0xd4060613#32, 0x1fe00693#32]
shrincs_block sdSymC3 := symRun {} sdBlkC3 0x1000#64 7
theorem sdIndepC3 : allPcIndep sdBlkC3 = true := by decide

theorem sd_PC3 {image : Image} {P : Word} (hc : CodeAt image P sdBlkC3) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 5 5 v ∧ v.pc = P + 20#64 ∧
      v.getReg .x11 = BitVec.ofNat 64 (sbX 3) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY 3) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN 3) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x11, .x12, .x13] u v := by
  have hst := symRun_reloc sdSymC3 sdIndepC3 hc u hpc (by simp [Result.obligs, sdSymC3.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, sdSymC3.res, E.eval]; first | exact bv_reloc_pc0 P 20#64 | (rw [← bv_reloc_pc0 P 20#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, sdSymC3.res, RegFile.get, E.eval, BinOp.eval]; try decide)

/-- A chained driver block: `a0` already holds the layer's split base (where the previous layer's `sbuild` left
it), so the block sets only `a1`, `a2`, `a3`. -/
def SbLayerRunC (image : Image) (l : Fin 4) (Q Q' : Word) : Prop :=
  ∀ u : MachineState, u.pc = Q → u.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l) → CbDone l u (denseB l + 1) →
    ∃ v, Steps image u (6 + sbLayerSteps l) (6 + sbLayerCycles l) v ∧ v.pc = Q' ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l + 16 * sbN l) ∧ SbDone l v ∧
      (∀ a : Word, (a.toNat < denseSplitBase l ∨ denseSplitBase l + 16 * sbN l ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved sbRegs u v

theorem sd_layerC {image : Image} {C I P : Word} (hcode : SbCode image C I) (l : Fin 4)
    (hblk : ∀ u : MachineState, u.pc = P → ∃ v, Steps image u 5 5 v ∧ v.pc = P + 20#64 ∧
      v.getReg .x11 = BitVec.ofNat 64 (sbX l) ∧
      v.getReg .x12 = BitVec.ofNat 64 (sbY l) ∧ v.getReg .x13 = BitVec.ofNat 64 (sbN l) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x11, .x12, .x13] u v)
    (off : BitVec 21) (hj : ∀ t : MachineState, t.pc = P + 20#64 → fetch image t = some (.base (.JAL .x31 off)))
    (hoff : P + 20#64 + signExtend21 off = I) (hal : (P + 20#64 + 4#64) &&& ~~~1#64 = P + 20#64 + 4#64) :
    SbLayerRunC image l P (P + 20#64 + 4#64) := by
  intro u hpc h10u hD
  obtain ⟨v1, hs1, hpc1, h11, h12, h13, hm1, hr1⟩ := hblk u hpc
  have h10 : v1.getReg .x10 = BitVec.ofNat 64 (denseSplitBase l) := by rw [hr1 .x10 (by decide), h10u]
  obtain ⟨v, hs2, hpc2, h10', hS, hfr, hr2⟩ := sb_call hcode l v1 (P + 20#64) off hpc1 (hj v1 hpc1) hoff
    hal h10 h11 h12 h13 (fun i' hi j hj => by rw [hm1]; exact hD i' hi j hj)
  refine ⟨v, Steps.of_eq (hs1.trans hs2) (by omega) (by omega), hpc2, h10', hS, fun a ha => by rw [hfr a ha, hm1],
    fun r hr => ?_⟩
  rw [hr2 r (fun h => hr (by simp only [sbRegs, List.mem_append]; exact Or.inr h)),
    hr1 r (fun h => hr (by simp only [sbRegs, List.mem_append]; exact Or.inl (List.mem_cons_of_mem _ h)))]

theorem sbBase_chain : denseSplitBase 0 + 16 * sbN 0 = denseSplitBase 1 ∧
    denseSplitBase 1 + 16 * sbN 1 = denseSplitBase 2 ∧ denseSplitBase 2 + 16 * sbN 2 = denseSplitBase 3 := by
  decide

theorem sbCode_SG : SbCode signImage 0x2e20#64 0x1660#64 := by
  refine ⟨by rw [show (0x2e20#64 : Word) + 8#64 = 0x2e28#64 by decide]; rw [← CODE_sbuild_rows_eq]; exact codeAt_SG_sbuild, ?_,
    6080#21, fun t ht => ?_, by decide⟩
  · have h := CodeAt.sub codeAt_SG_pre 4 2 (by decide)
    rw [show (0x1650#64 : Word) + BitVec.ofNat 64 (4 * 4) = 0x1660#64 by decide,
      show (SG_CODE_pre.drop 4).take 2 = sbBlk 0 2 by decide] at h
    exact h
  · rw [CodeAt.fetch_at codeAt_SG_pre 6 0x7c00106f#32 rfl t (by rw [ht]; try rfl)]; rfl

theorem sg_sd0 : SbLayerRun signImage 0 0x15e4#64 0x1604#64 :=
  sd_layer sbCode_SG 0
    (fun u hu => sd_P0 (CodeAt.sub codeAt_SG_sdrv 0 7 (by decide)) u (by rw [hu]; rfl))
    96#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 7 0x06000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_sd1 : SbLayerRunC signImage 1 0x1604#64 0x161c#64 :=
  sd_layerC sbCode_SG 1
    (fun u hu => sd_PC1 (CodeAt.sub codeAt_SG_sdrv 8 5 (by decide)) u (by rw [hu]; rfl))
    72#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 13 0x04800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_sd2 : SbLayerRunC signImage 2 0x161c#64 0x1634#64 :=
  sd_layerC sbCode_SG 2
    (fun u hu => sd_PC2 (CodeAt.sub codeAt_SG_sdrv 14 5 (by decide)) u (by rw [hu]; rfl))
    48#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 19 0x03000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_sd3 : SbLayerRunC signImage 3 0x1634#64 0x164c#64 :=
  sd_layerC sbCode_SG 3
    (fun u hu => sd_PC3 (CodeAt.sub codeAt_SG_sdrv 20 5 (by decide)) u (by rw [hu]; rfl))
    24#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 25 0x01800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sbDone_keep (l : Fin 4) (u v : MachineState) (hS : SbDone l u)
    (hf : ∀ a : Word, denseSplitBase l ≤ a.toNat → a.toNat < denseSplitBase l + 16 * sbN l →
      v.getMem a = u.getMem a) : SbDone l v := by
  obtain ⟨hlh, -, -, -, -, -, -, hsbE, -, -, -, -, -, -⟩ := sbFacts l
  intro uu h1 h2
  have hn : sbN l = splitHi l + 1 - splitLo l := rfl
  have e1 : (BitVec.ofNat 64 (denseSplitBase l + 16 * (uu - splitLo l))).toNat =
      denseSplitBase l + 16 * (uu - splitLo l) := by rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have e2 : (BitVec.ofNat 64 (denseSplitBase l + 16 * (uu - splitLo l) + 8)).toNat =
      denseSplitBase l + 16 * (uu - splitLo l) + 8 := by rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [hf _ (by rw [e1]; omega) (by rw [e1]; omega), hf _ (by rw [e2]; omega) (by rw [e2]; omega)]
  exact hS uu h1 h2

theorem cbDone_keep' (l : Fin 4) (u v : MachineState) (hD : CbDone l u (denseB l + 1))
    (hf : ∀ a : Word, a.toNat < 0xff8d80 → v.getMem a = u.getMem a) : CbDone l v (denseB l + 1) :=
  cbDone_keep l (denseB l) le_rfl u v 0xff8d80 hD (sbFacts l).2.2.2.2.2.1 hf

def sbChainSteps : Nat := 26 + sbLayerSteps 0 + sbLayerSteps 1 + sbLayerSteps 2 + sbLayerSteps 3 + 1
def sbChainCycles : Nat := 26 + sbLayerCycles 0 + sbLayerCycles 1 + sbLayerCycles 2 + sbLayerCycles 3 + 1

set_option maxRecDepth 100000 in
theorem sg_sb_run (u : MachineState) (hpc : u.pc = 0x15e4#64)
    (D0 : CbDone 0 u (denseB 0 + 1)) (D1 : CbDone 1 u (denseB 1 + 1)) (D2 : CbDone 2 u (denseB 2 + 1))
    (D3 : CbDone 3 u (denseB 3 + 1)) :
    ∃ v, Steps signImage u sbChainSteps sbChainCycles v ∧ v.pc = 0x2730#64 ∧
      CbDone 0 v (denseB 0 + 1) ∧ CbDone 1 v (denseB 1 + 1) ∧ CbDone 2 v (denseB 2 + 1) ∧
      CbDone 3 v (denseB 3 + 1) ∧ SbDone 0 v ∧ SbDone 1 v ∧ SbDone 2 v ∧ SbDone 3 v ∧
      (∀ a : Word, (a.toNat < 0xff8d80 ∨ 0xfffa60 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: sbRegs) u v := by
  have F0 := sbFacts 0; have F1 := sbFacts 1; have F2 := sbFacts 2; have F3 := sbFacts 3
  have N : sbN 0 = 362 ∧ sbN 1 = 408 ∧ sbN 2 = 462 ∧ sbN 3 = 510 := by decide
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, B0, B1, B2, B3⟩ := sbVals
  obtain ⟨u1, hs1, hp1, x1, S0, f1, r1⟩ := sg_sd0 u hpc D0
  rw [sbBase_chain.1] at x1
  have D1' := cbDone_keep' 1 u u1 D1 (fun a ha => f1 a (Or.inl (by rw [B0]; omega)))
  obtain ⟨u2, hs2, hp2, x2, S1, f2, r2⟩ := sg_sd1 u1 hp1 x1 D1'
  rw [sbBase_chain.2.1] at x2
  have D2' := cbDone_keep' 2 u u2 D2 (fun a ha => by
    rw [f2 a (Or.inl (by rw [B1]; omega)), f1 a (Or.inl (by rw [B0]; omega))])
  obtain ⟨u3, hs3, hp3, x3, S2, f3, r3⟩ := sg_sd2 u2 hp2 x2 D2'
  rw [sbBase_chain.2.2] at x3
  have D3' := cbDone_keep' 3 u u3 D3 (fun a ha => by
    rw [f3 a (Or.inl (by rw [B2]; omega)), f2 a (Or.inl (by rw [B1]; omega)), f1 a (Or.inl (by rw [B0]; omega))])
  obtain ⟨u4, hs4, hp4, -, S3, f4, r4⟩ := sg_sd3 u3 hp3 x3 D3'
  rw [B0, N.1] at f1; rw [B1, N.2.1] at f2; rw [B2, N.2.2.1] at f3; rw [B3, N.2.2.2] at f4
  have hfr : ∀ a : Word, (a.toNat < 0xff8d80 ∨ 0xfffa60 ≤ a.toNat) → u4.getMem a = u.getMem a := by
    intro a ha
    rw [f4 a (by omega), f3 a (by omega), f2 a (by omega), f1 a (by omega)]
  have hfj : fetch signImage u4 = some (.base (.JAL .x0 4324#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_sdrv 26 0x0e40106f#32 rfl u4 (by rw [hp4]; rfl)]; rfl
  have hj := Steps.of_jal_x hfj
  set w := (u4.setReg .x0 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 4324#21) with hw
  have hmw : ∀ a, w.getMem a = u4.getMem a := fun a => by
    rw [hw, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨w, Steps.of_eq ((((hs1.trans hs2).trans hs3).trans hs4).trans hj)
      (by unfold sbChainSteps; omega) (by unfold sbChainCycles; omega),
    by rw [hw]; change u4.pc + signExtend21 _ = _; rw [hp4]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cbDone_keep' 0 u w D0 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 1 u w D1 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 2 u w D2 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 3 u w D3 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact sbDone_keep 0 u1 w S0 (fun a h1 h2 => by
      rw [B0] at h1; rw [B0, N.1] at h2; rw [hmw, f4 a (by omega), f3 a (by omega), f2 a (by omega)])
  · exact sbDone_keep 1 u2 w S1 (fun a h1 h2 => by
      rw [B1] at h1; rw [B1, N.2.1] at h2; rw [hmw, f4 a (by omega), f3 a (by omega)])
  · exact sbDone_keep 2 u3 w S2 (fun a h1 h2 => by
      rw [B2] at h1; rw [B2, N.2.2.1] at h2; rw [hmw, f4 a (by omega)])
  · exact sbDone_keep 3 u4 w S3 (fun a _ _ => hmw a)
  · intro a ha; rw [hmw]; exact hfr a ha
  · intro r hr'
    rw [hw, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr' (by rw [← h]; exact List.mem_cons_self))]
    have hr : r ∉ sbRegs := fun h => hr' (List.mem_cons_of_mem _ h)
    rw [r4 r hr, r3 r hr, r2 r hr, r1 r hr]

/-! ### Verify: the same four split builds -/

theorem sbCode_VF : SbCode verifyImage 0x2708#64 0x15f4#64 := by
  refine ⟨by rw [show (0x2708#64 : Word) + 8#64 = 0x2710#64 by decide]; rw [← CODE_sbuild_rows_eq]; exact codeAt_VF_sbuild, ?_,
    4372#21, fun t ht => ?_, by decide⟩
  · have h := CodeAt.sub codeAt_VF_pre 4 2 (by decide)
    rw [show (0x15e4#64 : Word) + BitVec.ofNat 64 (4 * 4) = 0x15f4#64 by decide,
      show (VF_CODE_pre.drop 4).take 2 = sbBlk 0 2 by decide] at h
    exact h
  · rw [CodeAt.fetch_at codeAt_VF_pre 6 0x1140106f#32 rfl t (by rw [ht]; try rfl)]; rfl

theorem vf_sd0 : SbLayerRun verifyImage 0 0x1578#64 0x1598#64 :=
  sd_layer sbCode_VF 0
    (fun u hu => sd_P0 (CodeAt.sub codeAt_VF_sdrv 0 7 (by decide)) u (by rw [hu]; rfl))
    96#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_sdrv 7 0x06000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_sd1 : SbLayerRunC verifyImage 1 0x1598#64 0x15b0#64 :=
  sd_layerC sbCode_VF 1
    (fun u hu => sd_PC1 (CodeAt.sub codeAt_VF_sdrv 8 5 (by decide)) u (by rw [hu]; rfl))
    72#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_sdrv 13 0x04800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_sd2 : SbLayerRunC verifyImage 2 0x15b0#64 0x15c8#64 :=
  sd_layerC sbCode_VF 2
    (fun u hu => sd_PC2 (CodeAt.sub codeAt_VF_sdrv 14 5 (by decide)) u (by rw [hu]; rfl))
    48#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_sdrv 19 0x03000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_sd3 : SbLayerRunC verifyImage 3 0x15c8#64 0x15e0#64 :=
  sd_layerC sbCode_VF 3
    (fun u hu => sd_PC3 (CodeAt.sub codeAt_VF_sdrv 20 5 (by decide)) u (by rw [hu]; rfl))
    24#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_sdrv 25 0x01800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem vf_sb_run (u : MachineState) (hpc : u.pc = 0x1578#64)
    (D0 : CbDone 0 u (denseB 0 + 1)) (D1 : CbDone 1 u (denseB 1 + 1)) (D2 : CbDone 2 u (denseB 2 + 1))
    (D3 : CbDone 3 u (denseB 3 + 1)) :
    ∃ v, Steps verifyImage u sbChainSteps sbChainCycles v ∧ v.pc = 0x16c0#64 ∧
      CbDone 0 v (denseB 0 + 1) ∧ CbDone 1 v (denseB 1 + 1) ∧ CbDone 2 v (denseB 2 + 1) ∧
      CbDone 3 v (denseB 3 + 1) ∧ SbDone 0 v ∧ SbDone 1 v ∧ SbDone 2 v ∧ SbDone 3 v ∧
      (∀ a : Word, (a.toNat < 0xff8d80 ∨ 0xfffa60 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: sbRegs) u v := by
  have F0 := sbFacts 0; have F1 := sbFacts 1; have F2 := sbFacts 2; have F3 := sbFacts 3
  have N : sbN 0 = 362 ∧ sbN 1 = 408 ∧ sbN 2 = 462 ∧ sbN 3 = 510 := by decide
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, B0, B1, B2, B3⟩ := sbVals
  obtain ⟨u1, hs1, hp1, x1, S0, f1, r1⟩ := vf_sd0 u hpc D0
  rw [sbBase_chain.1] at x1
  have D1' := cbDone_keep' 1 u u1 D1 (fun a ha => f1 a (Or.inl (by rw [B0]; omega)))
  obtain ⟨u2, hs2, hp2, x2, S1, f2, r2⟩ := vf_sd1 u1 hp1 x1 D1'
  rw [sbBase_chain.2.1] at x2
  have D2' := cbDone_keep' 2 u u2 D2 (fun a ha => by
    rw [f2 a (Or.inl (by rw [B1]; omega)), f1 a (Or.inl (by rw [B0]; omega))])
  obtain ⟨u3, hs3, hp3, x3, S2, f3, r3⟩ := vf_sd2 u2 hp2 x2 D2'
  rw [sbBase_chain.2.2] at x3
  have D3' := cbDone_keep' 3 u u3 D3 (fun a ha => by
    rw [f3 a (Or.inl (by rw [B2]; omega)), f2 a (Or.inl (by rw [B1]; omega)), f1 a (Or.inl (by rw [B0]; omega))])
  obtain ⟨u4, hs4, hp4, -, S3, f4, r4⟩ := vf_sd3 u3 hp3 x3 D3'
  rw [B0, N.1] at f1; rw [B1, N.2.1] at f2; rw [B2, N.2.2.1] at f3; rw [B3, N.2.2.2] at f4
  have hfr : ∀ a : Word, (a.toNat < 0xff8d80 ∨ 0xfffa60 ≤ a.toNat) → u4.getMem a = u.getMem a := by
    intro a ha
    rw [f4 a (by omega), f3 a (by omega), f2 a (by omega), f1 a (by omega)]
  have hfj : fetch verifyImage u4 = some (.base (.JAL .x0 224#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_sdrv 26 0x0e00006f#32 rfl u4 (by rw [hp4]; rfl)]; rfl
  have hj := Steps.of_jal_x hfj
  set w := (u4.setReg .x0 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 224#21) with hw
  have hmw : ∀ a, w.getMem a = u4.getMem a := fun a => by
    rw [hw, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨w, Steps.of_eq ((((hs1.trans hs2).trans hs3).trans hs4).trans hj)
      (by unfold sbChainSteps; omega) (by unfold sbChainCycles; omega),
    by rw [hw]; change u4.pc + signExtend21 _ = _; rw [hp4]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cbDone_keep' 0 u w D0 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 1 u w D1 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 2 u w D2 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 3 u w D3 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact sbDone_keep 0 u1 w S0 (fun a h1 h2 => by
      rw [B0] at h1; rw [B0, N.1] at h2; rw [hmw, f4 a (by omega), f3 a (by omega), f2 a (by omega)])
  · exact sbDone_keep 1 u2 w S1 (fun a h1 h2 => by
      rw [B1] at h1; rw [B1, N.2.1] at h2; rw [hmw, f4 a (by omega), f3 a (by omega)])
  · exact sbDone_keep 2 u3 w S2 (fun a h1 h2 => by
      rw [B2] at h1; rw [B2, N.2.2.1] at h2; rw [hmw, f4 a (by omega)])
  · exact sbDone_keep 3 u4 w S3 (fun a _ _ => hmw a)
  · intro a ha; rw [hmw]; exact hfr a ha
  · intro r hr'
    rw [hw, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr' (by rw [← h]; exact List.mem_cons_self))]
    have hr : r ∉ sbRegs := fun h => hr' (List.mem_cons_of_mem _ h)
    rw [r4 r hr, r3 r hr, r2 r hr, r1 r hr]

end ShrincsGolfCandidate.F5d.SplitBuild
