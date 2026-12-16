-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.S54BootNtt
import ShrincsGolfCandidate.Match.Machine.WotsDpRows

/-! # Fold table generator (`FoldGen`, link A2)

`tabCode` (28 words, position independent, shared by the sign and keygen boot code) writes one
padded fold table: 9 rows of `W` four-byte cells and one zero cell. Row `i` reads one descriptor
halfword `e`; cell 0 is zero and cell `d ≥ 1` follows
`q ← (q % m + 1 + e % 16) % 16`, `e ← e / 16`, `M ← M ||| 0x8000 * 2^q`, cell = `(72 q + M) % 2^32`,
from `q = 0`, `M = 0x35c0`. `tab_run` proves the cells written (`Wrote`), the frame and the cost;
`tabWords_odd/even` identify the cells with `paddedFoldTable`. Kernel-checked: no kernel-skip option in this file. -/

namespace ShrincsGolfCandidate.S2769.Machine.FoldGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.BootNtt (W)
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-! ### 1. Code and blocks -/

def tabCode : List (BitVec 32) := [
  0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32,
  0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32,
  0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32,
  0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]

theorem tabCode_length : tabCode.length = 28 := rfl

abbrev proCode : List (BitVec 32) := (tabCode.drop 0).take 1
abbrev spCode : List (BitVec 32) := (tabCode.drop 2).take 1
abbrev rowACode : List (BitVec 32) := (tabCode.drop 4).take 5
abbrev cellACode : List (BitVec 32) := (tabCode.drop 9).take 10
abbrev cellBCode : List (BitVec 32) := (tabCode.drop 20).take 3
abbrev tailCode : List (BitVec 32) := (tabCode.drop 23).take 2
abbrev finCode : List (BitVec 32) := (tabCode.drop 26).take 1

shrincs_block proBlock := symRun {} proCode 0x1000#64 1
shrincs_block spBlock := symRun {} spCode 0x1000#64 1
shrincs_block rowABlock := symRun {} rowACode 0x1000#64 5
shrincs_block cellABlock := symRun {} cellACode 0x1000#64 10
shrincs_block cellBBlock := symRun {} cellBCode 0x1000#64 3
shrincs_block tailBlock := symRun {} tailCode 0x1000#64 2
shrincs_block finBlock := symRun {} finCode 0x1000#64 1

/-! ### 2. Model -/

def qNext (m q e : Nat) : Nat := (q % m + 1 + e % 16) % 16
def mNext (M q : Nat) : Nat := M ||| 32768 * 2 ^ q
def cellVal (q M : Nat) : Nat := (q * 72 + M) % 2 ^ 32

/-- Cells `d = 1 .. n` of a row from descriptor rest `e`, index `q` and mask word `M`. -/
def cellsFrom (m : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | n + 1, e, q, M =>
    cellVal (qNext m q e) (mNext M (qNext m q e)) :: cellsFrom m n (e / 16) (qNext m q e) (mNext M (qNext m q e))

def rowCells (m w e : Nat) : List Nat := 0 :: cellsFrom m (w - 1) e 0 13760

def tabCells (m w : Nat) (ds : List Nat) : List Nat := ds.flatMap (rowCells m w) ++ [0]

theorem cellsFrom_length (m : Nat) : ∀ n e q M, (cellsFrom m n e q M).length = n
  | 0, _, _, _ => rfl
  | n + 1, e, q, M => by rw [cellsFrom, List.length_cons, cellsFrom_length m n]

theorem rowCells_length (m w e : Nat) (hw : 1 ≤ w) : (rowCells m w e).length = w := by
  rw [rowCells, List.length_cons, cellsFrom_length]; omega

/-! ### 3. Word32 view of memory -/

/-- The 32-bit word at byte address `a`. -/
def w32 (s : MachineState) (a : Nat) : Nat := (s.getWord32 (W a)).toNat

theorem extract_replace (w : Word) (v : BitVec 32) (k j : Nat) (hk : k < 2) (hj : j < 2) :
    extractWord32 (replaceWord32 w k v) j = if j = k then v else extractWord32 w j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [extractWord32, replaceWord32, hi, show i < 64 by omega, show 32 + i < 64 by omega,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth] <;>
    first | omega | (intro h1; (first | (intro h2; exfalso; revert h2) | skip); clear h1; interval_cases i <;> decide +revert)

theorem extract_toNat (w : Word) (j : Nat) (hj : j < 2) :
    (extractWord32 w j).toNat = w.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [extractWord32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl

theorem align_toNat {a : Nat} (ha : a < 2 ^ 64) : (alignToDword (W a)).toNat = a - a % 8 := by
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt ha]

theorem w32_def (s : MachineState) {a : Nat} (ha : a % 4 = 0) (hz : a + 4 ≤ MEMORY_BYTES) :
    w32 s a = (s.getMem (W (a - a % 8))).toNat / 2 ^ (32 * (a % 8 / 4)) % 2 ^ 32 := by
  have hm := mem24
  unfold w32 MachineState.getWord32
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega), extract_toNat _ _ (by omega)]
  congr 4
  apply BitVec.eq_of_toNat_eq
  rw [align_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]

theorem w32_lt (s : MachineState) (a : Nat) : w32 s a < 2 ^ 32 := (s.getWord32 (W a)).isLt

/-- One SW: the written word, every other aligned word, and every other memory key. -/
theorem w32_setWord32 (s : MachineState) {p a : Nat} (v : BitVec 32) (hp : p % 4 = 0)
    (hpz : p + 4 ≤ MEMORY_BYTES) (ha : a % 4 = 0) (haz : a + 4 ≤ MEMORY_BYTES) :
    w32 (s.setWord32 (W p) v) a = if a = p then v.toNat else w32 s a := by
  have hm := mem24
  unfold w32 MachineState.getWord32 MachineState.setWord32
  simp only [byteOffset_eq, bv_ofNat_toNat_of_lt (show a < 2 ^ 64 by omega),
    bv_ofNat_toNat_of_lt (show p < 2 ^ 64 by omega)]
  by_cases h : alignToDword (W a) = alignToDword (W p)
  · rw [h, MachineState.getMem_setMem_eq, extract_replace _ _ _ _ (by omega) (by omega)]
    have e := congrArg BitVec.toNat h
    rw [align_toNat (by omega), align_toNat (by omega)] at e
    by_cases hap : a = p
    · subst hap; simp
    · rw [if_neg (by omega), if_neg hap]
  · rw [MachineState.getMem_setMem_ne h]
    have : a ≠ p := fun e => h (by rw [e])
    rw [if_neg this]

theorem key_setWord32 (s : MachineState) {p : Nat} (v : BitVec 32) (hp : p < 2 ^ 64) (k : Word)
    (hk : k.toNat ≠ p - p % 8) : (s.setWord32 (W p) v).getMem k = s.getMem k := by
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro e
  apply hk
  rw [e, align_toNat hp]

/-- A halfword read through the word32 view. -/
theorem half_w32 (s : MachineState) {h : Nat} (hh : h % 2 = 0) (hz : h + 2 ≤ MEMORY_BYTES) :
    (s.getHalfword (W h)).toNat = w32 s (h - h % 4) / 2 ^ (16 * (h % 4 / 2)) % 2 ^ 16 := by
  have hm := mem24
  rw [w32_def s (by omega) (by omega)]
  unfold MachineState.getHalfword extractHalfword
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]
  have e1 : alignToDword (W h) = W (h - h % 4 - (h - h % 4) % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [align_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [e1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize (s.getMem (W (h - h % 4 - (h - h % 4) % 8))).toNat = x
  have hx : h % 8 / 2 = 2 * ((h - h % 4) % 8 / 4) + h % 4 / 2 := by omega
  rw [hx, show (2 * ((h - h % 4) % 8 / 4) + h % 4 / 2) * 16 =
      32 * ((h - h % 4) % 8 / 4) + 16 * (h % 4 / 2) by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize x / 2 ^ (32 * ((h - h % 4) % 8 / 4)) = y
  rcases (by omega : h % 4 / 2 = 0 ∨ h % 4 / 2 = 1) with e | e <;> rw [e]
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 16 ∣ 2 ^ 32 by decide)]
  · rw [show (2 : Nat) ^ 32 = 2 ^ (16 * 1) * 2 ^ 16 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- A dword through the word32 view. -/
theorem dword_w32 (s : MachineState) {q : Nat} (hq : q % 8 = 0) (hz : q + 8 ≤ MEMORY_BYTES) :
    s.getMem (W q) = W (w32 s q + 2 ^ 32 * w32 s (q + 4)) := by
  have hm := mem24
  rw [w32_def s (by omega) (by omega), w32_def s (by omega) (by omega)]
  rw [show q - q % 8 = q by omega, show q + 4 - (q + 4) % 8 = q by omega,
    show q % 8 / 4 = 0 by omega, show (q + 4) % 8 / 4 = 1 by omega]
  apply BitVec.eq_of_toNat_eq
  have hx := (s.getMem (W q)).isLt
  generalize (s.getMem (W q)).toNat = x at hx
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  have := Nat.mod_add_div x (2 ^ 32)
  have h2 : x / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  omega


/-! ### 4. Single steps -/

theorem step_lhu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LHU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 a) (ha : a % 2 = 0) (hz : a + 2 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  exact Steps.step hf step (Steps.refl _)

theorem step_sw {im : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.SW rs1 rs2 off))) {p v : Nat}
    (addr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 p) (val : s.getReg rs2 = BitVec.ofNat 64 v)
    (ha : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
    have e : (BitVec.ofNat 64 v).truncate 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq
      simp
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc, val, e]
  exact Steps.step hf step (Steps.refl _)

theorem getReg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := rfl

theorem pc_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).pc = s.pc := rfl

/-! ### 5. Cells written -/

/-- `t` is `s` with the cells `cs` written from byte address `base`. -/
structure Wrote (s t : MachineState) (base : Nat) (cs : List Nat) : Prop where
  cells : ∀ g < cs.length, w32 t (base + 4 * g) = cs.getD g 0
  out : ∀ a, a % 4 = 0 → a + 4 ≤ MEMORY_BYTES → (a < base ∨ base + 4 * cs.length ≤ a) → w32 t a = w32 s a
  keys : ∀ k : Word, (k.toNat < base - base % 8 ∨ base + 4 * cs.length ≤ k.toNat) → t.getMem k = s.getMem k

theorem w32_congr {t u : MachineState} (h : ∀ k, u.getMem k = t.getMem k) (a : Nat) : w32 u a = w32 t a := by
  unfold w32 MachineState.getWord32
  rw [h]

theorem Wrote.nil (s : MachineState) (base : Nat) : Wrote s s base [] :=
  ⟨fun g hg => absurd hg (by simp), fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Wrote.congr {s t u : MachineState} {base : Nat} {cs : List Nat} (w : Wrote s t base cs)
    (h : ∀ k, u.getMem k = t.getMem k) : Wrote s u base cs :=
  ⟨fun g hg => (w32_congr h _).trans (w.cells g hg),
   fun a ha hz ho => (w32_congr h _).trans (w.out a ha hz ho),
   fun k hk => (h k).trans (w.keys k hk)⟩

theorem Wrote.one (s : MachineState) {p v : Nat} (hp : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) (hv : v < 2 ^ 32) :
    Wrote s (s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)) p [v] := by
  have hm := mem24
  refine ⟨fun g hg => ?_, fun a ha haz ho => ?_, fun k hk => ?_⟩
  · have : g = 0 := by simpa using hg
    subst this
    rw [Nat.mul_zero, Nat.add_zero, w32_setWord32 s _ hp hz hp hz, if_pos rfl]
    simp; omega
  · rw [w32_setWord32 s _ hp hz ha haz, if_neg (by simp at ho; omega)]
  · exact key_setWord32 s _ (by omega) k (by simp at hk; omega)

theorem Wrote.append {s t u : MachineState} {base : Nat} {cs ds : List Nat}
    (w1 : Wrote s t base cs) (w2 : Wrote t u (base + 4 * cs.length) ds) (hb : base % 4 = 0)
    (hz : base + 4 * (cs.length + ds.length) ≤ MEMORY_BYTES) :
    Wrote s u base (cs ++ ds) := by
  refine ⟨fun g hg => ?_, fun a ha haz ho => ?_, fun k hk => ?_⟩
  · rw [List.length_append] at hg
    by_cases hgc : g < cs.length
    · rw [w2.out _ (by omega) (by omega) (Or.inl (by omega)), w1.cells g hgc, List.getD_append _ _ _ _ hgc]
    · have h2 := w2.cells (g - cs.length) (by omega)
      rw [show base + 4 * cs.length + 4 * (g - cs.length) = base + 4 * g by omega] at h2
      rw [h2, List.getD_append_right _ _ _ _ (by omega)]
  · rw [List.length_append] at ho
    rw [w2.out a ha haz (by omega), w1.out a ha haz (by omega)]
  · rw [List.length_append] at hk
    rw [w2.keys k (by omega), w1.keys k (by omega)]

/-! ### 6. Arithmetic of the cell block -/

theorem and15 (x : Word) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem qNext_lt (m q e : Nat) : qNext m q e < 16 := Nat.mod_lt _ (by decide)

theorem mNext_lt {M q : Nat} (hM : M < 2 ^ 31) (hq : q < 16) : mNext M q < 2 ^ 31 := by
  unfold mNext
  apply Nat.or_lt_two_pow hM
  have : 2 ^ q ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  calc 32768 * 2 ^ q ≤ 32768 * 2 ^ 15 := Nat.mul_le_mul_left _ this
    _ < 2 ^ 31 := by decide

theorem cellVal_lt (q M : Nat) : cellVal q M < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-! ### 7. One cell and the cell loop -/

structure CellRegs (s : MachineState) (m e q M n ptr : Nat) : Prop where
  x5 : s.getReg .x5 = W e
  x28 : s.getReg .x28 = W q
  x6 : s.getReg .x6 = W M
  x7 : s.getReg .x7 = W n
  x10 : s.getReg .x10 = W ptr
  x13 : s.getReg .x13 = W m
  x30 : s.getReg .x30 = W 32768
  x31 : s.getReg .x31 = W 72

theorem cell_loop {im : Image} {pc : Word} (hc : CodeAt im pc tabCode) {m : Nat} (hm1 : 1 ≤ m) (hm : m < 16) :
    ∀ n e q M ptr (s : MachineState), 1 ≤ n → s.pc = pc + W 36 → CellRegs s m e q M n ptr →
      e < 2 ^ 16 → q < 16 → M < 2 ^ 31 → ptr % 4 = 0 → ptr + 4 * n ≤ MEMORY_BYTES →
      ∃ t, Steps im s (14 * n) (20 * n) t ∧ t.pc = pc + W 92 ∧ Wrote s t ptr (cellsFrom m n e q M) ∧
        t.getReg .x10 = W (ptr + 4 * n) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t := by
  have hmem := mem24
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro e q M ptr s _ hpc r he hq hM hp hz
    -- cell block A (10 instructions)
    have hcA : CodeAt im (pc + W 36) cellACode := CodeAt.sub hc 9 10 (by decide)
    let u1 := cellABlock.res.st.toState s (cellABlock.res.pc.eval s + ((pc + W 36) - 0x1000#64))
    have hrA : Steps im s 10 16 u1 := symRun_reloc cellABlock (by decide) hcA s hpc trivial
    have hu1_pc : u1.pc = pc + W 76 := by
      simp only [u1, SymState.toState_pc, cellABlock.res, E.eval]
      exact bv_reloc_off pc _ _ _ rfl
    have hu1_pres : RegsPreserved [.x5, .x6, .x28, .x29] s u1 := SymState.regsPreserved rfl s _
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hm0 : W m ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    have hqv : (rv64_remu (W q) (W m) + 1#64 + (W e &&& 15#64)) &&& 15#64 = W (qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : q % m < m := Nat.mod_lt _ (by omega)
      have h2 : e % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [and15, BitVec.toNat_add, BitVec.toNat_add, rv64_remu_toNat _ _ hm0, and15]
      simp only [bv_ofNat_toNat_of_lt (show q < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show m < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 from (qNext_lt m q e).trans (by decide)),
        show (1#64 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : q % m + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q % m + 1 + e % 16 < 2 ^ 64)]
      rfl
    have hq' := qNext_lt m q e
    have hshl : (W 32768 <<< ((W (qNext m q e)).toNat % 64)) = W (32768 * 2 ^ qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 32768 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (by omega : qNext m q e < 64), Nat.shiftLeft_eq]
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hMn := mNext_lt hM hq'
    have hor : W M ||| W (32768 * 2 ^ qNext m q e) = W (mNext M (qNext m q e)) := by
      apply BitVec.eq_of_toNat_eq
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have hu1_x28 : u1.getReg .x28 = W (qNext m q e) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5]
      exact hqv
    have hu1_x6 : u1.getReg .x6 = W (mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30]
      rw [hqv, hshl, hor]
    have hu1_x5 : u1.getReg .x5 = W (e / 16) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval, r.x5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e / 16 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
      rfl
    have hu1_x29 : u1.getReg .x29 = W (qNext m q e * 72 + mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30, r.x31]
      rw [hqv, hshl, hor, ← BitVec.ofNat_mul, bv_ofNat_add]
    -- store
    have hu1_x10 : u1.getReg .x10 = W ptr := (hu1_pres .x10 (by decide)).trans r.x10
    have hfS : fetch im u1 = some (.base (.SW .x10 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 19 0x01d52023#32 rfl u1 (by rw [hu1_pc])]; rfl
    let v := qNext m q e * 72 + mNext M (qNext m q e)
    have hrS := step_sw hfS (p := ptr) (v := v) (by rw [hu1_x10]; exact BitVec.add_zero _) hu1_x29 hp (by omega)
    let u2 := (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)).setPC (u1.pc + 4)
    have hu2_pc : u2.pc = pc + W 80 := by
      show u1.pc + 4 = _; rw [hu1_pc, BitVec.add_assoc]; rfl
    have hw1 : Wrote s u2 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] := by
      have h := Wrote.one u1 hp (by omega) (show v % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide))
      have e2 : BitVec.ofNat 32 (v % 2 ^ 32) = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [e2] at h
      have h' : Wrote s (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)) ptr [v % 2 ^ 32] :=
        ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
          fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
      exact h'.congr (fun _ => MachineState.getMem_setPC)
    -- cell block B (3 instructions, loop branch)
    have hcB : CodeAt im (pc + W 80) cellBCode := CodeAt.sub hc 20 3 (by decide)
    let u3 := cellBBlock.res.st.toState u2 (cellBBlock.res.pc.eval u2 + ((pc + W 80) - 0x1000#64))
    have hrB : Steps im u2 3 3 u3 := symRun_reloc cellBBlock (by decide) hcB u2 hu2_pc trivial
    have hu3_pres : RegsPreserved [.x7, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have hu2_reg : ∀ r, u2.getReg r = u1.getReg r := fun _ => rfl
    have hu3_x7 : u3.getReg .x7 = W n := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      exact bv_add_neg_one (by omega)
    have hu3_x10 : u3.getReg .x10 = W (ptr + 4) := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg, hu1_x10]
      exact bv_ofNat_add _ _
    have hu3_pc : u3.pc = if n = 0 then pc + W 92 else pc + W 36 := by
      simp only [u3, SymState.toState_pc, cellBBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      rw [bv_add_neg_one (show n + 1 < 2 ^ 64 by omega)]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
      · rw [if_neg hn]
        have : (W n != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        simp only [this, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
    have hpres3 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s u3 := fun r hr =>
      (hu3_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h]))).trans
        ((hu2_reg r).trans (hu1_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> simp [h]))))
    have hw3 : Wrote s u3 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] :=
      hw1.congr hu3_mem
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl] at hu3_pc
      refine ⟨u3, ?_, hu3_pc, ?_, hu3_x10, hpres3⟩
      · exact Steps.of_eq ((hrA.trans hrS).trans hrB) (by omega) (by omega)
      · simpa [cellsFrom] using hw3
    · rw [if_neg hn] at hu3_pc
      have r3 : CellRegs u3 m (e / 16) (qNext m q e) (mNext M (qNext m q e)) n (ptr + 4) :=
        ⟨(hu3_pres .x5 (by decide)).trans hu1_x5, (hu3_pres .x28 (by decide)).trans hu1_x28,
         (hu3_pres .x6 (by decide)).trans hu1_x6, hu3_x7, hu3_x10,
         (hu3_pres .x13 (by decide)).trans ((hu1_pres .x13 (by decide)).trans r.x13),
         (hu3_pres .x30 (by decide)).trans ((hu1_pres .x30 (by decide)).trans r.x30),
         (hu3_pres .x31 (by decide)).trans ((hu1_pres .x31 (by decide)).trans r.x31)⟩
      obtain ⟨t, hrt, htpc, hwt, ht10, htpres⟩ :=
        ih (e / 16) _ _ (ptr + 4) u3 (by omega) hu3_pc r3 (by omega) hq' hMn (by omega) (by omega)
      refine ⟨t, Steps.of_eq (((hrA.trans hrS).trans hrB).trans hrt) (by omega) (by omega), htpc, ?_,
        by rw [ht10]; congr 1; omega, ?_⟩
      · have := hw3.append (by simpa using hwt) hp (by simp [cellsFrom_length]; omega)
        simpa [cellsFrom] using this
      · exact hpres3.trans htpres (fun _ h => h) (fun _ h => h)


/-! ### 8. One row and the row loop -/

structure RowRegs (s : MachineState) (m w dp ptr k : Nat) : Prop where
  x2 : s.getReg .x2 = W dp
  x10 : s.getReg .x10 = W ptr
  x12 : s.getReg .x12 = W (w - 1)
  x13 : s.getReg .x13 = W m
  x14 : s.getReg .x14 = W k
  x30 : s.getReg .x30 = W 32768
  x31 : s.getReg .x31 = W 72

theorem bne_W (n : Nat) (hn : n < 2 ^ 64) : (W n != 0#64) = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have : W n ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt hn] at this; simp at this; omega
    simp [this, h]

theorem not_mem_of {r : Reg} {xs ys : List Reg} (hr : r ∉ ys) (h : ∀ x ∈ xs, x ∈ ys) : r ∉ xs :=
  fun hx => hr (h r hx)

theorem row_run {im : Image} {pc : Word} (hc : CodeAt im pc tabCode) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) {dp ptr k e : Nat} (s : MachineState) (hpc : s.pc = pc + W 4) (r : RowRegs s m w dp ptr k)
    (hk : 1 ≤ k) (hk9 : k ≤ 9) (hd2 : dp % 2 = 0) (hdz : dp + 2 ≤ MEMORY_BYTES)
    (he : (s.getHalfword (W dp)).toNat = e) (hp : ptr % 4 = 0) (hz : ptr + 4 * w ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (10 + 14 * (w - 1)) (10 + 20 * (w - 1)) t ∧
      t.pc = (if k = 1 then pc + W 100 else pc + W 4) ∧ Wrote s t ptr (rowCells m w e) ∧
      RowRegs t m w (dp + 2) (ptr + 4 * w) (k - 1) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  -- lhu t0, 0(sp)
  have hfL : fetch im s = some (.base (.LHU .x5 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 1 0x00015283#32 rfl s (by rw [hpc])]; rfl
  have hrL := step_lhu hfL (a := dp) (by rw [r.x2]; exact BitVec.add_zero _) hd2 hdz
  let u1 := (s.setReg .x5 ((s.getHalfword (BitVec.ofNat 64 dp)).zeroExtend 64)).setPC (s.pc + 4)
  have hu1_pc : u1.pc = pc + W 8 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hu1_x5 : u1.getReg .x5 = W e := by
    simp only [u1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, he, bv_ofNat_toNat_of_lt (by have := (s.getHalfword (W dp)).isLt; omega)]
    have := (s.getHalfword (W dp)).isLt
    omega
  have hu1_reg : ∀ x, x ≠ .x5 → u1.getReg x = s.getReg x := fun x hx => by
    simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s _ _ _ (Ne.symm hx)
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  -- addi sp, sp, 2
  have hcS : CodeAt im (pc + W 8) spCode := CodeAt.sub hc 2 1 (by decide)
  let u2 := spBlock.res.st.toState u1 (spBlock.res.pc.eval u1 + ((pc + W 8) - 0x1000#64))
  have hrS : Steps im u1 1 1 u2 := symRun_reloc spBlock (by decide) hcS u1 hu1_pc trivial
  have hu2_pc : u2.pc = pc + W 12 := by
    simp only [u2, SymState.toState_pc, spBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu2_pres : RegsPreserved [.x2] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_x2 : u2.getReg .x2 = W (dp + 2) := by
    simp only [u2, SymState.toState_getReg, spBlock.res, RegFile.get, E.eval, BinOp.eval,
      hu1_reg .x2 (by decide), r.x2]
    exact bv_ofNat_add _ _
  -- sw zero, 0(a0)
  have hu2_x10 : u2.getReg .x10 = W ptr :=
    (hu2_pres .x10 (by decide)).trans ((hu1_reg .x10 (by decide)).trans r.x10)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 3 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := ptr) (v := 0) (by rw [hu2_x10]; exact BitVec.add_zero _) rfl hp (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 16 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote s u3 ptr [0] := by
    have h := Wrote.one u2 hp (by omega) (show 0 < 2 ^ 32 by decide)
    have hm2 : ∀ k, u2.getMem k = s.getMem k := fun k => (hu2_mem k).trans (hu1_mem k)
    have h' : Wrote s (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)) ptr [0] :=
      ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hm2 a), fun k hk => (h.keys k hk).trans (hm2 k)⟩
    exact h'.congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  -- row block A (5 instructions)
  have hcA : CodeAt im (pc + W 16) rowACode := CodeAt.sub hc 4 5 (by decide)
  let u4 := rowABlock.res.st.toState u3 (rowABlock.res.pc.eval u3 + ((pc + W 16) - 0x1000#64))
  have hrA : Steps im u3 5 5 u4 := symRun_reloc rowABlock (by decide) hcA u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 36 := by
    simp only [u4, SymState.toState_pc, rowABlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x6, .x7, .x10, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  -- registers before the cell loop
  have hs_u3 : ∀ x, x ≠ .x2 → x ≠ .x5 → u3.getReg x = s.getReg x := fun x h2 h5 =>
    (hu3_reg x).trans ((hu2_pres x (by simp [h2])).trans (hu1_reg x h5))
  have hu4_x10 : u4.getReg .x10 = W (ptr + 4) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, hu2_x10]
    exact bv_ofNat_add _ _
  have hu4_x7 : u4.getReg .x7 = W (w - 1) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
    rw [hs_u3 .x12 (by decide) (by decide), r.x12]
  have hu4_x6 : u4.getReg .x6 = W 13760 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_x28 : u4.getReg .x28 = W 0 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → u4.getReg x = s.getReg x :=
    fun x h2 h5 h6 h7 h10 h28 => (hu4_pres x (by simp [h6, h7, h10, h28])).trans (hs_u3 x h2 h5)
  have hu4_x5 : u4.getReg .x5 = W e :=
    (hu4_pres .x5 (by decide)).trans ((hu3_reg .x5).trans ((hu2_pres .x5 (by decide)).trans hu1_x5))
  have hcr : CellRegs u4 m e 0 13760 (w - 1) (ptr + 4) :=
    ⟨hu4_x5, hu4_x28, hu4_x6, hu4_x7, hu4_x10,
     (hu4_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x13,
     (hu4_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x30,
     (hu4_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x31⟩
  have he16 : e < 2 ^ 16 := by rw [← he]; exact (s.getHalfword (W dp)).isLt
  obtain ⟨u5, hrC, hu5_pc, hw5, hu5_x10, hu5_pres⟩ :=
    cell_loop hc hm1 hm (w - 1) e 0 13760 (ptr + 4) u4 (by omega) hu4_pc hcr he16 (by decide) (by decide)
      (by omega) (by omega)
  -- tail block (2 instructions, row loop branch)
  have hcT : CodeAt im (pc + W 92) tailCode := CodeAt.sub hc 23 2 (by decide)
  let u6 := tailBlock.res.st.toState u5 (tailBlock.res.pc.eval u5 + ((pc + W 92) - 0x1000#64))
  have hrT : Steps im u5 2 2 u6 := symRun_reloc tailBlock (by decide) hcT u5 hu5_pc trivial
  have hu6_pres : RegsPreserved [.x14] u5 u6 := SymState.regsPreserved rfl u5 _
  have hu6_mem : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have hu5_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → x ≠ .x29 →
      u5.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h28 h29 =>
    (hu5_pres x (by simp [h5, h6, h7, h10, h28, h29])).trans (hu4_keep x h2 h5 h6 h7 h10 h28)
  have hu5_x14 : u5.getReg .x14 = W k :=
    (hu5_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x14
  have hu6_x14 : u6.getReg .x14 = W (k - 1) := by
    simp only [u6, SymState.toState_getReg, tailBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_x14]
    rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel]
    exact bv_add_neg_one (by omega)
  have hu6_pc : u6.pc = if k = 1 then pc + W 100 else pc + W 4 := by
    simp only [u6, SymState.toState_pc, tailBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu5_x14]
    rw [show W k = W ((k - 1) + 1) by congr 1; omega, bv_add_neg_one (by omega), bne_W _ (by omega)]
    by_cases hk1 : k - 1 = 0
    · rw [if_pos (show k = 1 by omega), if_neg (show ¬ (decide (k - 1 ≠ 0) = true) by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg (show ¬ k = 1 by omega), if_pos (show decide (k - 1 ≠ 0) = true by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
  have hu6_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x14 → x ≠ .x28 → x ≠ .x29 →
      u6.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h14 h28 h29 =>
    (hu6_pres x (by simp [h14])).trans (hu5_keep x h2 h5 h6 h7 h10 h28 h29)
  refine ⟨u6, Steps.of_eq (((((hrL.trans hrS).trans hrZ).trans hrA).trans hrC).trans hrT) (by omega) (by omega),
    hu6_pc, ?_, ⟨?_, ?_, ?_, ?_, hu6_x14, ?_, ?_⟩, ?_⟩
  · have hw4 : Wrote s u4 ptr [0] := hw3.congr hu4_mem
    have h := hw4.append (by simpa using hw5) hp (by simp [cellsFrom_length]; omega)
    have h' := h.congr hu6_mem
    simpa [rowCells] using h'
  · rw [hu6_pres .x2 (by decide), hu5_pres .x2 (by decide), hu4_pres .x2 (by decide), hu3_reg, hu2_x2]
  · rw [hu6_pres .x10 (by decide), hu5_x10]; congr 1; omega
  · exact (hu6_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x12
  · exact (hu6_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x13
  · exact (hu6_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x30
  · exact (hu6_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x31
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h2, h5, h6, h7, h10, h14, h28, h29⟩ := hx
    exact hu6_keep x h2 h5 h6 h7 h10 h14 h28 h29


theorem rows_run {im : Image} {pc : Word} (hc : CodeAt im pc tabCode) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) : ∀ (ds : List Nat) (s : MachineState) (dp ptr : Nat),
      1 ≤ ds.length → ds.length ≤ 9 → s.pc = pc + W 4 → RowRegs s m w dp ptr ds.length →
      dp % 2 = 0 → dp + 2 * ds.length ≤ MEMORY_BYTES →
      (∀ i < ds.length, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) →
      ptr % 4 = 0 → ptr + 4 * w * ds.length ≤ MEMORY_BYTES → ptr + 4 * w * (ds.length - 1) ≤ dp - dp % 4 →
      ∃ t, Steps im s (ds.length * (10 + 14 * (w - 1))) (ds.length * (10 + 20 * (w - 1))) t ∧
        t.pc = pc + W 100 ∧ Wrote s t ptr (ds.flatMap (rowCells m w)) ∧
        RowRegs t m w (dp + 2 * ds.length) (ptr + 4 * w * ds.length) 0 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp at h
  | cons e rest ih =>
    intro s dp ptr _ hlen hpc r hd2 hdz hdesc hp hz hsep
    simp only [List.length_cons] at hlen hdz hz hsep r hdesc ⊢
    obtain ⟨u, hru, hupc, hwu, ru, hupres⟩ :=
      row_run hc hm1 hm hw s hpc r (by omega) hlen hd2 (by omega)
        (by simpa using hdesc 0 (by omega)) hp (by nlinarith)
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.length_nil, Nat.zero_add, if_pos] at hupc ru ⊢
      refine ⟨u, Steps.of_eq hru (by omega) (by omega), by simpa using hupc, by simpa using hwu,
        by simpa using ru, hupres⟩
    · have hl : 1 ≤ rest.length := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons _ _ => simp
      rw [if_neg (by omega)] at hupc
      have hdesc' : ∀ i < rest.length, (u.getHalfword (W (dp + 2 + 2 * i))).toNat = rest.getD i 0 := by
        intro i hi
        have h := hdesc (i + 1) (by omega)
        rw [show dp + 2 * (i + 1) = dp + 2 + 2 * i by omega, List.getD_cons_succ] at h
        rw [← h, half_w32 u (by omega) (by omega), half_w32 s (by omega) (by omega)]
        have hw4 : 4 * w ≤ 4 * w * rest.length := Nat.le_mul_of_pos_right _ (by omega)
        have hl1 : 4 * w * (rest.length + 1 - 1) = 4 * w * rest.length := by rw [Nat.add_sub_cancel]
        rw [hwu.out _ (by omega) (by omega) (Or.inr (by
          rw [rowCells_length m w e (by omega)]
          have : dp - dp % 4 ≤ dp + 2 + 2 * i - (dp + 2 + 2 * i) % 4 := by omega
          omega))]
      have ru' : RowRegs u m w (dp + 2) (ptr + 4 * w) rest.length := by
        simpa using ru
      have hsep' : ptr + 4 * w + 4 * w * (rest.length - 1) ≤ dp + 2 - (dp + 2) % 4 := by
        have e1 : 4 * w * (rest.length + 1 - 1) = 4 * w + 4 * w * (rest.length - 1) := by
          rw [show rest.length + 1 - 1 = (rest.length - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; ring
        have : dp - dp % 4 ≤ dp + 2 - (dp + 2) % 4 := by omega
        omega
      obtain ⟨t, hrt, htpc, hwt, rt, htpres⟩ :=
        ih u (dp + 2) (ptr + 4 * w) hl (by omega) hupc ru' (by omega) (by omega) hdesc' (by omega)
          (by nlinarith) hsep'
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by ring) (by ring), htpc, ?_, ?_, ?_⟩
      · have h := hwu.append (by rw [rowCells_length m w e (by omega)]; exact hwt) hp
          (by rw [rowCells_length m w e (by omega), List.length_flatMap]
              simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul]
              nlinarith)
        simpa using h
      · have e1 : dp + 2 + 2 * rest.length = dp + 2 * (rest.length + 1) := by ring
        have e2 : ptr + 4 * w + 4 * w * rest.length = ptr + 4 * w * (rest.length + 1) := by ring
        rw [← e1, ← e2]; exact rt
      · exact hupres.trans htpres (fun _ h => h) (fun _ h => h)

def tabSteps (w : Nat) : Nat := 1 + 9 * (10 + 14 * (w - 1)) + 3
def tabCycles (w : Nat) : Nat := 1 + 9 * (10 + 20 * (w - 1)) + 3

/-- The generator routine: one padded table from `base`, descriptors from `dp`. -/
theorem tab_run {im : Image} {pc : Word} (hc : CodeAt im pc tabCode) {m w base dp : Nat} {ds : List Nat}
    (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) (hds : ds.length = 9)
    (hb : base % 4 = 0) (hz : base + 4 * (9 * w + 1) ≤ MEMORY_BYTES) (hdp : dp % 2 = 0)
    (hdz : dp + 18 ≤ MEMORY_BYTES) (hsep : base + 32 * w ≤ dp - dp % 4)
    (s : MachineState) (hpc : s.pc = pc)
    (hx2 : s.getReg .x2 = W dp) (hx10 : s.getReg .x10 = W base) (hx12 : s.getReg .x12 = W (w - 1))
    (hx13 : s.getReg .x13 = W m) (hx30 : s.getReg .x30 = W 32768) (hx31 : s.getReg .x31 = W 72)
    (hdesc : ∀ i < 9, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) :
    ∃ t, Steps im s (tabSteps w) (tabCycles w) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Wrote s t base (tabCells m w ds) ∧ t.getReg .x10 = W (base + 4 * (9 * w + 1)) ∧
      t.getReg .x2 = W (dp + 18) ∧ RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  -- addi a4, zero, 9
  have hcP : CodeAt im (pc + W 0) proCode := CodeAt.sub hc 0 1 (by decide)
  let u1 := proBlock.res.st.toState s (proBlock.res.pc.eval s + ((pc + W 0) - 0x1000#64))
  have hrP : Steps im s 1 1 u1 := symRun_reloc proBlock (by decide) hcP s (by rw [hpc]; exact (BitVec.add_zero pc).symm) trivial
  have hu1_pc : u1.pc = pc + W 4 := by
    simp only [u1, SymState.toState_pc, proBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu1_pres : RegsPreserved [.x14] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x14 : u1.getReg .x14 = W 9 := by
    simp only [u1, SymState.toState_getReg, proBlock.res, RegFile.get, E.eval]
  have r1 : RowRegs u1 m w dp base ds.length := by
    rw [hds]
    exact ⟨(hu1_pres .x2 (by decide)).trans hx2, (hu1_pres .x10 (by decide)).trans hx10,
      (hu1_pres .x12 (by decide)).trans hx12, (hu1_pres .x13 (by decide)).trans hx13, hu1_x14,
      (hu1_pres .x30 (by decide)).trans hx30, (hu1_pres .x31 (by decide)).trans hx31⟩
  have hdesc1 : ∀ i < ds.length, (u1.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0 := by
    intro i hi
    rw [hds] at hi
    unfold MachineState.getHalfword
    rw [hu1_mem]
    exact hdesc i hi
  obtain ⟨u2, hrR, hu2_pc, hw2, r2, hu2_pres⟩ :=
    rows_run hc hm1 hm hw ds u1 dp base (by omega) (by omega) hu1_pc r1 (by omega) (by omega) hdesc1 hb
      (by rw [hds]; nlinarith) (by rw [hds]; omega)
  rw [hds] at r2
  -- sw zero, 0(a0) (the pad cell)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 25 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := base + 4 * w * 9) (v := 0) (by rw [r2.x10]; exact BitVec.add_zero _) rfl
    (by omega) (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 (base + 4 * w * 9)) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 104 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote u2 u3 (base + 4 * w * 9) [0] :=
    (Wrote.one u2 (by omega) (by omega) (show 0 < 2 ^ 32 by decide)).congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  -- addi a0, a0, 4
  have hcF : CodeAt im (pc + W 104) finCode := CodeAt.sub hc 26 1 (by decide)
  let u4 := finBlock.res.st.toState u3 (finBlock.res.pc.eval u3 + ((pc + W 104) - 0x1000#64))
  have hrF : Steps im u3 1 1 u4 := symRun_reloc finBlock (by decide) hcF u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 108 := by
    simp only [u4, SymState.toState_pc, finBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hu4_x10 : u4.getReg .x10 = W (base + 4 * (9 * w + 1)) := by
    simp only [u4, SymState.toState_getReg, finBlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, r2.x10]
    rw [bv_ofNat_add]; congr 1; ring
  -- jalr zero, ra, 0
  have hfJ : fetch im u4 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 27 0x00008067#32 rfl u4 (by rw [hu4_pc])]; rfl
  have hrJ := BootNtt.Steps.of_jalr_reg hfJ
  have hu4_x1 : u4.getReg .x1 = s.getReg .x1 :=
    (hu4_pres .x1 (by decide)).trans ((hu3_reg .x1).trans ((hu2_pres .x1 (by decide)).trans
      (hu1_pres .x1 (by decide))))
  refine ⟨u4.setPC (u4.getReg .x1 &&& ~~~1#64), Steps.of_eq (((((hrP.trans hrR).trans hrZ).trans hrF).trans hrJ))
    (by unfold tabSteps; rw [hds] <;> ring) (by unfold tabCycles; rw [hds] <;> ring), by rw [hu4_x1]; rfl, ?_, ?_, ?_, ?_⟩
  · have hw12 : Wrote s u2 base (ds.flatMap (rowCells m w)) := by
      have h := hw2
      exact ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
        fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
    have hlen : (ds.flatMap (rowCells m w)).length = 9 * w := by
      rw [List.length_flatMap]
      simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul, hds]
    have h := hw12.append (by rw [hlen, show base + 4 * (9 * w) = base + 4 * w * 9 by ring]; exact hw3) hb
      (by rw [hlen]; simp; omega)
    have h' : Wrote s (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) base (ds.flatMap (rowCells m w) ++ [0]) :=
      (h.congr hu4_mem).congr (fun _ => MachineState.getMem_setPC)
    simpa [tabCells] using h'
  · rw [MachineState.getReg_setPC, hu4_x10]
  · rw [MachineState.getReg_setPC, hu4_pres .x2 (by decide), hu3_reg, r2.x2]
  · intro x hx
    rw [MachineState.getReg_setPC, hu4_pres x (not_mem_of hx (by simp)), hu3_reg,
      hu2_pres x hx, hu1_pres x (not_mem_of hx (by simp))]


/-! ### 9. The tables -/

/-- Little-endian dwords from consecutive 32-bit cells. -/
def pairWords : List Nat → List Nat
  | a :: b :: r => (a + 2 ^ 32 * b) :: pairWords r
  | _ => []

theorem pairWords_length : ∀ cs : List Nat, (pairWords cs).length = cs.length / 2
  | [] => rfl
  | [_] => by simp [pairWords]
  | a :: b :: r => by
    rw [pairWords, List.length_cons, pairWords_length r]; simp only [List.length_cons]; omega

theorem pairWords_getD : ∀ (cs : List Nat) (i : Nat), 2 * i + 1 < cs.length →
    (pairWords cs).getD i 0 = cs.getD (2 * i) 0 + 2 ^ 32 * cs.getD (2 * i + 1) 0
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: r, 0, _ => by simp [pairWords]
  | a :: b :: r, i + 1, h => by
    simp only [List.length_cons] at h
    rw [pairWords, List.getD_cons_succ, pairWords_getD r i (by omega),
      show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl, List.getD_cons_succ, List.getD_cons_succ]

theorem wordsLE_drop_take : ∀ (ws : List Nat) (i : Nat), i < ws.length →
    ((wordsLE ws).drop (8 * i)).take 8 = bytesLE (ws.getD i 0) 8
  | [], _, h => by simp at h
  | w :: ws, 0, _ => by
    simp [wordsLE, bytesLE]
  | w :: ws, i + 1, h => by
    simp only [List.length_cons] at h
    have hl : (bytesLE w 8).length = 8 := by simp [bytesLE]
    have e : wordsLE (w :: ws) = bytesLE w 8 ++ wordsLE ws := by simp [wordsLE]
    rw [e, show 8 * (i + 1) = (bytesLE w 8).length + 8 * i by rw [hl]; ring, List.drop_append_length_add,
      List.getD_cons_succ]
    exact wordsLE_drop_take ws i (by omega)
where
  List.drop_append_length_add {α : Type} (l₁ l₂ : List α) (k : Nat) :
      (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
    rw [← List.drop_drop, List.drop_left]

theorem wordsLE_length' (ws : List Nat) : (wordsLE ws).length = 8 * ws.length := by
  rw [Survive.wordsLE_length]; ring

/-- Cells read back as `DataAt` of their dword bytes. -/
theorem dataAt_of_cells {t : MachineState} {base : Nat} {cs : List Nat}
    (hcells : ∀ g < cs.length, w32 t (base + 4 * g) = cs.getD g 0)
    (hb : base % 8 = 0) (hz : base + 4 * cs.length ≤ MEMORY_BYTES) :
    DataAt (wordsLE (pairWords cs)) base t := by
  have hmem := mem24
  intro i hi
  rw [wordsLE_length', pairWords_length] at hi
  rw [wordsLE_drop_take _ _ (by rw [pairWords_length]; omega), WDp.read_word,
    pairWords_getD _ _ (by omega), dword_w32 t (by omega) (by omega),
    show base + 8 * i + 4 = base + 4 * (2 * i + 1) by ring, show base + 8 * i = base + 4 * (2 * i) by ring,
    hcells _ (by omega), hcells _ (by omega)]

def descOdd : List Nat := [0x0, 0x2, 0x4, 0x5, 0xf77, 0x258, 0xe749, 0x2559, 0x4749]
def descEven : List Nat := [0x0, 0x2, 0x3, 0x5, 0xf66, 0x347, 0xe638, 0x1448, 0x2638]

theorem tabCells_length (m w : Nat) (ds : List Nat) (hw : 1 ≤ w) :
    (tabCells m w ds).length = ds.length * w + 1 := by
  rw [tabCells, List.length_append, List.length_flatMap]
  simp only [rowCells_length m w _ hw, List.map_const', List.sum_replicate, smul_eq_mul, List.length_singleton]

theorem tabWords_odd1 : wordsLE (pairWords (tabCells 7 43 descOdd)) = paddedFoldTable (row91 1) := by
  decide +kernel
theorem tabWords_odd3 : wordsLE (pairWords (tabCells 7 43 descOdd)) = paddedFoldTable (row91 3) := by
  decide +kernel
theorem tabWords_even : wordsLE (pairWords (tabCells 6 54 descEven ++ [0])) = paddedFoldTable (row91 0) := by
  decide +kernel

/-- Descriptor halfwords as data bytes. -/
def descBytes (ds : List Nat) : List Byte := ds.flatMap fun d => bytesLE d 2

theorem half_of_dataAt {bs : List Byte} {base : Nat} {s : MachineState} (h : DataAt bs base s)
    (hb : base % 8 = 0) (hz : base + bs.length ≤ MEMORY_BYTES) (i : Nat) (hi : 8 * (i / 4) < bs.length) :
    s.getHalfword (W (base + 2 * i)) = extractHalfword (bytesToWordLE ((bs.drop (8 * (i / 4))).take 8)) (i % 4) := by
  have hmem := mem24
  unfold MachineState.getHalfword
  have e1 : alignToDword (W (base + 2 * i)) = W (base + 8 * (i / 4)) := by
    apply BitVec.eq_of_toNat_eq
    rw [align_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [e1, h (i / 4) hi, byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]
  congr 1; omega


theorem Wrote.half {s t : MachineState} {base : Nat} {cs : List Nat} (w : Wrote s t base cs) {h : Nat}
    (hh : h % 2 = 0) (hz : h + 2 ≤ MEMORY_BYTES) (ho : h - h % 4 < base ∨ base + 4 * cs.length ≤ h - h % 4) :
    t.getHalfword (W h) = s.getHalfword (W h) := by
  have hm := mem24
  apply BitVec.eq_of_toNat_eq
  rw [half_w32 t hh hz, half_w32 s hh hz, w.out _ (by omega) (by omega) ho]

/-! ### 10. Sign: two tables at `0xfcd1c0`, descriptors at the data base `0xffbc20` -/

def sgGlueCode : List (BitVec 32) := [
  0x00fcd537#32, 0x1c050513#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x014000ef#32,
  0x03500613#32, 0x00600693#32, 0x008000ef#32, 0xb05ff06f#32]

/-- Appended to the sign image at `0xc0b8`; ends with `j 0xbbe4` (the A1 boot code). -/
def sgGenCode : List (BitVec 32) := sgGlueCode ++ tabCode

theorem sgGenCode_length : sgGenCode.length = 39 := rfl

/-- Sign data prefix: 18 descriptor halfwords and 12 zero bytes. -/
def sgDesc : List Byte := descBytes (descOdd ++ descEven) ++ List.replicate 12 0

theorem sgDesc_length : sgDesc.length = 48 := rfl

theorem sgDesc_halves : ∀ i < 18,
    (extractHalfword (bytesToWordLE ((sgDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      (descOdd ++ descEven).getD i 0 := by decide

abbrev sgG1Code : List (BitVec 32) := (sgGenCode.drop 0).take 6
abbrev sgG2Code : List (BitVec 32) := (sgGenCode.drop 7).take 2
shrincs_block sgG1Block := symRun {} sgG1Code 0x1000#64 6
shrincs_block sgG2Block := symRun {} sgG2Code 0x1000#64 2

theorem sg_gen_run {im : Image} (hc : CodeAt im 0xc0b8#64 sgGenCode) (s : MachineState)
    (hpc : s.pc = 0xc0b8#64) (hx2 : s.getReg .x2 = W 0xffbc20) (hD : DataAt sgDesc 0xffbc20 s) :
    ∃ t, Steps im s 12169 17299 t ∧ t.pc = 0xbbe4#64 ∧
      Wrote s t 0xfcd1c0 (tabCells 7 43 descOdd ++ tabCells 6 54 descEven) := by
  have hmem := mem24
  have hcT : CodeAt im 0xc0e4#64 tabCode := CodeAt.sub hc 11 28 (by decide)
  -- glue 1: a0, t5, t6, a2, a3
  have hc1 : CodeAt im (0xc0b8#64 + W 0) sgG1Code := CodeAt.sub hc 0 6 (by decide)
  let u1 := sgG1Block.res.st.toState s (sgG1Block.res.pc.eval s + ((0xc0b8#64 + W 0) - 0x1000#64))
  have hr1 : Steps im s 6 6 u1 := symRun_reloc sgG1Block (by decide) hc1 s (by rw [hpc]; rfl) trivial
  have hu1_pc : u1.pc = 0xc0d0#64 := by simp only [u1, SymState.toState_pc, sgG1Block.res, E.eval]; rfl
  have hu1_pres : RegsPreserved [.x10, .x12, .x13, .x30, .x31] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_10 : u1.getReg .x10 = W 0xfcd1c0 := by simp only [u1, SymState.toState_getReg, sgG1Block.res, RegFile.get, E.eval]
  have hu1_12 : u1.getReg .x12 = W 42 := by simp only [u1, SymState.toState_getReg, sgG1Block.res, RegFile.get, E.eval]
  have hu1_13 : u1.getReg .x13 = W 7 := by simp only [u1, SymState.toState_getReg, sgG1Block.res, RegFile.get, E.eval]
  have hu1_30 : u1.getReg .x30 = W 32768 := by simp only [u1, SymState.toState_getReg, sgG1Block.res, RegFile.get, E.eval]
  have hu1_31 : u1.getReg .x31 = W 72 := by simp only [u1, SymState.toState_getReg, sgG1Block.res, RegFile.get, E.eval]
  -- jal ra, tab
  have hf1 : fetch im u1 = some (.base (.JAL .x1 20#21)) := by
    rw [CodeAt.fetch_at hc 6 0x014000ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 20#21)
  have hu2_pc : u2.pc = 0xc0e4#64 := by show u1.pc + signExtend21 20#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0xc0d4#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_x2 : u2.getReg .x2 = W 0xffbc20 := (hu2_reg .x2 (by decide)).trans ((hu1_pres .x2 (by decide)).trans hx2)
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xffbc20 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xffbc20 + 2 * i)) = s.getHalfword (W (0xffbc20 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [show u2.getMem _ = u1.getMem _ from rfl, hu1_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [sgDesc_length]; decide) i (by rw [sgDesc_length]; omega),
      sgDesc_halves i (by omega), List.getD_append _ _ _ _ (by simp [descOdd]; omega)]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    tab_run hcT (m := 7) (w := 43) (base := 0xfcd1c0) (dp := 0xffbc20) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc hu2_x2
      ((hu2_reg .x10 (by decide)).trans hu1_10) ((hu2_reg .x12 (by decide)).trans hu1_12)
      ((hu2_reg .x13 (by decide)).trans hu1_13) ((hu2_reg .x30 (by decide)).trans hu1_30)
      ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc = 0xc0d4#64 := by rw [hu3_pc, hu2_ra]; rfl
  -- glue 2: a2, a3
  have hc2 : CodeAt im (0xc0b8#64 + W 28) sgG2Code := CodeAt.sub hc 7 2 (by decide)
  let u4 := sgG2Block.res.st.toState u3 (sgG2Block.res.pc.eval u3 + ((0xc0b8#64 + W 28) - 0x1000#64))
  have hr4 : Steps im u3 2 2 u4 := symRun_reloc sgG2Block (by decide) hc2 u3 (by rw [hu3_pc']; rfl) trivial
  have hu4_pc : u4.pc = 0xc0dc#64 := by simp only [u4, SymState.toState_pc, sgG2Block.res, E.eval]; rfl
  have hu4_pres : RegsPreserved [.x12, .x13] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hu4_12 : u4.getReg .x12 = W 53 := by simp only [u4, SymState.toState_getReg, sgG2Block.res, RegFile.get, E.eval]
  have hu4_13 : u4.getReg .x13 = W 6 := by simp only [u4, SymState.toState_getReg, sgG2Block.res, RegFile.get, E.eval]
  have hf2 : fetch im u4 = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at hc 9 0x008000ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 8#21)
  have hu5_pc : u5.pc = 0xc0e4#64 := by show u4.pc + signExtend21 8#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0xc0e0#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hk : ∀ x, x ≠ .x1 → x ≠ .x12 → x ≠ .x13 → x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 →
      x ≠ .x14 → x ≠ .x28 → x ≠ .x29 → u5.getReg x = u1.getReg x := by
    intro x h1 h12 h13 h2 h5 h6 h7 h10 h14 h28 h29
    rw [hu5_reg x h1, hu4_pres x (by simp [h12, h13]), hu3_pres x (by simp [h2, h5, h6, h7, h10, h14, h28, h29]),
      hu2_reg x h1]
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xffbc32 + 2 * i))).toNat = descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xffbc32 + 2 * i)) = u3.getHalfword (W (0xffbc32 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [show u5.getMem _ = u4.getMem _ from rfl, hu4_mem]
    have e1 : u3.getHalfword (W (0xffbc32 + 2 * i)) = u2.getHalfword (W (0xffbc32 + 2 * i)) :=
      hw3.half (by omega) (by omega) (Or.inr (by rw [tabCells_length _ _ _ (by decide)]; simp [descOdd]; omega))
    have e2 : u2.getHalfword (W (0xffbc32 + 2 * i)) = s.getHalfword (W (0xffbc20 + 2 * (9 + i))) := by
      rw [show 0xffbc20 + 2 * (9 + i) = 0xffbc32 + 2 * i by omega]
      unfold MachineState.getHalfword; rw [show u2.getMem _ = u1.getMem _ from rfl, hu1_mem]
    rw [e0, e1, e2, half_of_dataAt hD (by decide) (by rw [sgDesc_length]; decide) (9 + i)
      (by rw [sgDesc_length]; omega), sgDesc_halves (9 + i) (by omega),
      List.getD_append_right _ _ _ _ (by simp [descOdd])]
    simp [descOdd]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, -, -⟩ :=
    tab_run hcT (m := 6) (w := 54) (base := 0xfcd7d0) (dp := 0xffbc32) (ds := descEven) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      (by rw [hu5_reg .x2 (by decide), hu4_pres .x2 (by decide), hu3_2])
      (by rw [hu5_reg .x10 (by decide), hu4_pres .x10 (by decide), hu3_10])
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hk .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hu1_30)
      ((hk .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hu1_31) hdescE
  have hu6_pc' : u6.pc = 0xc0e0#64 := by rw [hu6_pc, hu5_ra]; rfl
  -- j 0xbbe4
  have hf3 : fetch im u6 = some (.base (.JAL .x0 0x1ffb04#21)) := by
    rw [CodeAt.fetch_at hc 10 0xb05ff06f#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hj3 := Steps.of_j hf3
  refine ⟨_, Steps.of_eq ((((((hr1.trans hj1).trans hr3).trans hr4).trans hj2).trans hr6).trans hj3)
    (by unfold tabSteps; norm_num) (by unfold tabCycles; norm_num), by show u6.pc + _ = _; rw [hu6_pc']; rfl, ?_⟩
  have hw1 : Wrote s u3 0xfcd1c0 (tabCells 7 43 descOdd) :=
    ⟨hw3.cells, fun a ha hz ho => (hw3.out a ha hz ho).trans (w32_congr hu1_mem a),
      fun k hk => (hw3.keys k hk).trans (hu1_mem k)⟩
  have hw2 : Wrote u3 u6 (0xfcd1c0 + 4 * (tabCells 7 43 descOdd).length) (tabCells 6 54 descEven) := by
    rw [tabCells_length _ _ _ (by decide)]
    exact ⟨hw6.cells, fun a ha hz ho => (hw6.out a ha hz ho).trans (w32_congr hu4_mem a),
      fun k hk => (hw6.keys k hk).trans (hu4_mem k)⟩
  exact (hw1.append hw2 (by decide) (by rw [tabCells_length _ _ _ (by decide), tabCells_length _ _ _ (by decide)]; decide)).congr
    (fun _ => MachineState.getMem_setPC)


/-! ### 11. Keygen: move the book down, then one table at `0xfff9f0` -/

def kgGlueCode : List (BitVec 32) := [
  0xd7010513#32, 0xa1010393#32, 0x00013283#32, 0x0053b023#32, 0x00810113#32, 0x00838393#32, 0xfea398e3#32,
  0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x008000ef#32, 0xc31ff06f#32]

/-- Appended to the keygen image at `0x36d8`; ends with `j 0x3338` (the A1 boot code). -/
def kgGenCode : List (BitVec 32) := kgGlueCode ++ tabCode

theorem kgGenCode_length : kgGenCode.length = 41 := rfl

/-- Keygen data suffix: 9 descriptor halfwords and 14 zero bytes. -/
def kgDesc : List Byte := descBytes descOdd ++ List.replicate 14 0

theorem kgDesc_length : kgDesc.length = 32 := rfl

theorem kgDesc_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((kgDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat = descOdd.getD i 0 := by
  decide

abbrev kgG1Code : List (BitVec 32) := (kgGenCode.drop 0).take 2
abbrev kgCopyCode : List (BitVec 32) := (kgGenCode.drop 2).take 5
abbrev kgG2Code : List (BitVec 32) := (kgGenCode.drop 7).take 4
shrincs_block kgG1Block := symRun {} kgG1Code 0x1000#64 2
shrincs_block kgCopyBlock := symRun {} kgCopyCode 0x1000#64 5
shrincs_block kgG2Block := symRun {} kgG2Code 0x1000#64 4

theorem copy_loop_run {im : Image} {loopPc : Word} (hcode : CodeAt im loopPc kgCopyCode)
    (src0 dst0 count : Nat) (hs8 : src0 % 8 = 0) (hd8 : dst0 % 8 = 0)
    (hshi : src0 + 8 * count ≤ MEMORY_BYTES) (hdlo : dst0 + 8 * count ≤ src0) :
    ∀ (rem i : Nat) (s : MachineState), 1 ≤ rem → i + rem = count → s.pc = loopPc →
      s.getReg .x2 = W (src0 + 8 * i) → s.getReg .x7 = W (dst0 + 8 * i) → s.getReg .x10 = W (dst0 + 8 * count) →
      ∃ t, Steps im s (5 * rem) (5 * rem) t ∧ t.pc = loopPc + W 20 ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (dst0 + 8 * j)) = s.getMem (W (src0 + 8 * j))) ∧
        (∀ k : Word, (k.toNat < dst0 + 8 * i ∨ dst0 + 8 * count ≤ k.toNat) → t.getMem k = s.getMem k) ∧
        t.getReg .x2 = W (src0 + 8 * count) ∧ RegsPreserved [.x2, .x5, .x7] s t := by
  have hmem := mem24
  intro rem
  induction rem with
  | zero => intro i s h1; omega
  | succ rem' ih =>
    intro i s _ hsum hp h2 h7 h10
    have hoblig : kgCopyBlock.res.obligs s := by
      simp only [Result.obligs, kgCopyBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, h2, h7]
      have ha1 : accessValid (W (src0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      have ha2 : accessValid (W (dst0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      simp [ha1, ha2]
    let u := kgCopyBlock.res.st.toState s (kgCopyBlock.res.pc.eval s + (loopPc - 0x1000#64))
    have hrun : Steps im s 5 5 u := symRun_reloc kgCopyBlock (by decide) hcode s hp hoblig
    have hu_dst : u.getMem (W (dst0 + 8 * i)) = s.getMem (W (src0 + 8 * i)) := by
      simp only [u, SymState.toState_getMem, kgCopyBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, h2, h7, if_pos rfl, if_true]
    have hu_out : ∀ k : Word, k ≠ W (dst0 + 8 * i) → u.getMem k = s.getMem k := by
      intro k hk
      simp only [u, SymState.toState_getMem, kgCopyBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, h7, if_neg hk]
    have hu_pres : RegsPreserved [.x2, .x5, .x7] s u := SymState.regsPreserved rfl s _
    have hu2 : u.getReg .x2 = W (src0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, kgCopyBlock.res, RegFile.get, E.eval, BinOp.eval, h2]
      rw [bv_ofNat_add, show src0 + 8 * i + 8 = src0 + 8 * (i + 1) by ring]
    have hu7 : u.getReg .x7 = W (dst0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, kgCopyBlock.res, RegFile.get, E.eval, BinOp.eval, h7]
      rw [bv_ofNat_add, show dst0 + 8 * i + 8 = dst0 + 8 * (i + 1) by ring]
    have hev : kgCopyBlock.res.pc.eval s =
        if (W (dst0 + 8 * (i + 1)) != W (dst0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 5 := by
      simp only [kgCopyBlock.res, E.eval, CmpOp.eval, BinOp.eval, h7, h10]
      rw [bv_ofNat_add, show dst0 + 8 * i + 8 = dst0 + 8 * (i + 1) by ring]; rfl
    have hkey : ∀ k : Word, (k.toNat < dst0 + 8 * i ∨ dst0 + 8 * (i + 1) ≤ k.toNat) → k ≠ W (dst0 + 8 * i) := by
      intro k hk e; rw [e, bv_ofNat_toNat_of_lt (by omega)] at hk; omega
    cases rem' with
    | zero =>
      have hupc : u.pc = loopPc + W 20 := by
        dsimp only [u]
        rw [SymState.toState_pc, hev, show i + 1 = count by omega, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq loopPc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, ?_, ?_, by rw [hu2, show i + 1 = count by omega], hu_pres⟩
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_dst
      · intro k hk; exact hu_out k (hkey k (by omega))
    | succ rem'' =>
      have hne : (W (dst0 + 8 * (i + 1)) != W (dst0 + 8 * count)) = true := by
        rw [bne_iff_ne]
        intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hupc : u.pc = loopPc := by
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne]
        simp only [↓reduceIte]
        exact (bv_reloc_eq loopPc _ _ rfl).trans (BitVec.add_zero _)
      obtain ⟨t, hrt, htpc, htdst, htout, ht2, htpres⟩ :=
        ih (i + 1) u (by omega) (by omega) hupc hu2 hu7 ((hu_pres .x10 (by decide)).trans h10)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc, ?_, ?_, ht2,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h)⟩
      · intro j hj1 hj2
        by_cases hji : j = i
        · subst hji
          rw [htout _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hu_dst]
        · have hs : u.getMem (W (src0 + 8 * j)) = s.getMem (W (src0 + 8 * j)) :=
            hu_out _ (hkey _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
          rw [htdst j (by omega) hj2, hs]
      · intro k hk
        rw [htout k (by omega), hu_out k (hkey k (by omega))]

theorem dataAt_drop {xs ys : List Byte} {base : Nat} {s : MachineState} (h : DataAt (xs ++ ys) base s)
    (hx : xs.length % 8 = 0) : DataAt ys (base + xs.length) s := by
  intro i hi
  have := h (xs.length / 8 + i) (by rw [List.length_append]; omega)
  rw [show base + 8 * (xs.length / 8 + i) = base + xs.length + 8 * i by omega,
    show 8 * (xs.length / 8 + i) = xs.length + 8 * i by omega, ← List.drop_drop, List.drop_left] at this
  exact this

theorem kg_gen_run {im : Image} (hc : CodeAt im 0x36d8#64 kgGenCode) (s : MachineState)
    (hpc : s.pc = 0x36d8#64) (hx2 : s.getReg .x2 = W 0xfffc80) (hD : DataAt kgDesc 0xffffe0 s) :
    ∃ t, Steps im s 5934 8202 t ∧ t.pc = 0x3338#64 ∧
      (∀ j < 108, t.getMem (W (0xfff690 + 8 * j)) = s.getMem (W (0xfffc80 + 8 * j))) ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 t ∧
      (∀ k : Word, k.toNat < 0xfff690 → t.getMem k = s.getMem k) := by
  have hmem := mem24
  have hcT : CodeAt im 0x370c#64 tabCode := CodeAt.sub hc 13 28 (by decide)
  -- a0 = table, t2 = book destination
  have hc1 : CodeAt im (0x36d8#64 + W 0) kgG1Code := CodeAt.sub hc 0 2 (by decide)
  let u1 := kgG1Block.res.st.toState s (kgG1Block.res.pc.eval s + ((0x36d8#64 + W 0) - 0x1000#64))
  have hr1 : Steps im s 2 2 u1 := symRun_reloc kgG1Block (by decide) hc1 s (by rw [hpc]; rfl) trivial
  have hu1_pc : u1.pc = 0x36e0#64 := by simp only [u1, SymState.toState_pc, kgG1Block.res, E.eval]; rfl
  have hu1_pres : RegsPreserved [.x7, .x10] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_10 : u1.getReg .x10 = W (0xfff690 + 8 * 108) := by
    simp only [u1, SymState.toState_getReg, kgG1Block.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  have hu1_7 : u1.getReg .x7 = W (0xfff690 + 8 * 0) := by
    simp only [u1, SymState.toState_getReg, kgG1Block.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  have hu1_2 : u1.getReg .x2 = W (0xfffc80 + 8 * 0) := (hu1_pres .x2 (by decide)).trans hx2
  -- copy loop
  have hcC : CodeAt im 0x36e0#64 kgCopyCode := CodeAt.sub hc 2 5 (by decide)
  obtain ⟨u2, hr2, hu2_pc, hu2_dst, hu2_out, hu2_2, hu2_pres⟩ :=
    copy_loop_run hcC 0xfffc80 0xfff690 108 (by decide) (by decide) (by decide) (by decide) 108 0 u1
      (by decide) rfl hu1_pc hu1_2 hu1_7 hu1_10
  -- t5, t6, a2, a3
  have hc3 : CodeAt im (0x36d8#64 + W 28) kgG2Code := CodeAt.sub hc 7 4 (by decide)
  let u3 := kgG2Block.res.st.toState u2 (kgG2Block.res.pc.eval u2 + ((0x36d8#64 + W 28) - 0x1000#64))
  have hr3 : Steps im u2 4 4 u3 := symRun_reloc kgG2Block (by decide) hc3 u2 (by rw [hu2_pc]; rfl) trivial
  have hu3_pc : u3.pc = 0x3704#64 := by simp only [u3, SymState.toState_pc, kgG2Block.res, E.eval]; rfl
  have hu3_pres : RegsPreserved [.x12, .x13, .x30, .x31] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3_12 : u3.getReg .x12 = W 42 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_13 : u3.getReg .x13 = W 7 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_30 : u3.getReg .x30 = W 32768 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_31 : u3.getReg .x31 = W 72 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  -- jal ra, tab
  have hf1 : fetch im u3 = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at hc 11 0x008000ef#32 rfl u3 (by rw [hu3_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 8#21)
  have hu4_pc : u4.pc = 0x370c#64 := by show u3.pc + signExtend21 8#21 = _; rw [hu3_pc]; rfl
  have hu4_reg : ∀ x, x ≠ .x1 → u4.getReg x = u3.getReg x := fun x hx => by
    simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu4_ra : u4.getReg .x1 = 0x3708#64 := by
    simp only [u4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu3_pc]; rfl
  have hu4_mem : ∀ a, u4.getMem a = u2.getMem a := fun a => hu3_mem a
  have hdesc : ∀ i < 9, (u4.getHalfword (W (0xffffe0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u4.getHalfword (W (0xffffe0 + 2 * i)) = s.getHalfword (W (0xffffe0 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu4_mem, hu2_out _ (Or.inr (by rw [align_toNat (by omega)]; omega)), hu1_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [kgDesc_length]; decide) i (by rw [kgDesc_length]; omega),
      kgDesc_halves i hi]
  obtain ⟨u5, hr5, hu5_pc, hw5, -, -, -⟩ :=
    tab_run hcT (m := 7) (w := 43) (base := 0xfff9f0) (dp := 0xffffe0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u4 hu4_pc
      (by rw [hu4_reg .x2 (by decide), hu3_pres .x2 (by decide), hu2_2])
      (by rw [hu4_reg .x10 (by decide), hu3_pres .x10 (by decide), hu2_pres .x10 (by decide), hu1_10])
      ((hu4_reg .x12 (by decide)).trans hu3_12) ((hu4_reg .x13 (by decide)).trans hu3_13)
      ((hu4_reg .x30 (by decide)).trans hu3_30) ((hu4_reg .x31 (by decide)).trans hu3_31) hdesc
  have hu5_pc' : u5.pc = 0x3708#64 := by rw [hu5_pc, hu4_ra]; rfl
  -- j 0x3338
  have hf2 : fetch im u5 = some (.base (.JAL .x0 0x1ffc30#21)) := by
    rw [CodeAt.fetch_at hc 12 0xc31ff06f#32 rfl u5 (by rw [hu5_pc']; rfl)]; rfl
  have hj2 := Steps.of_j hf2
  have hmem5 : ∀ k : Word, k.toNat < 0xfff9f0 → u5.getMem k = u2.getMem k := fun k hk =>
    (hw5.keys k (Or.inl (by omega))).trans (hu4_mem k)
  refine ⟨_, Steps.of_eq ((((((hr1.trans hr2).trans hr3).trans hj1).trans hr5).trans hj2))
    (by unfold tabSteps; norm_num) (by unfold tabCycles; norm_num), by show u5.pc + _ = _; rw [hu5_pc']; rfl,
    ?_, ?_, ?_⟩
  · intro j hj
    rw [MachineState.getMem_setPC, hmem5 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      hu2_dst j (by omega) hj, hu1_mem]
  · intro i hi
    rw [MachineState.getMem_setPC, ← tabWords_odd3]
    rw [← tabWords_odd3] at hi
    exact dataAt_of_cells (t := u5) hw5.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    rw [MachineState.getMem_setPC, hmem5 k (by omega), hu2_out k (Or.inl (by omega)), hu1_mem]

end ShrincsGolfCandidate.S2769.Machine.FoldGen
