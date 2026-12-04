/-
M.Dig.DECODE (MLIB). The layer-digest decoder DECODE (CONTRACTS.md 5, leaves; 29 instructions, link t6;
sign and verify): `DECODE_i` of SPEC 5.3 on the node NB[8..23], against `Spec.LayerCodec`
(`AcceptWords`, `wordDigit`). Code (offsets from the entry):

    +0  lhu t1, 4(a0) (l)   +4 lhu t2, 6(a0) (w)   +8 lhu t3, 20(a0) (split)   +12 ld t4, NB+8 (lo)
    +16 li a1, 0            +20 li a2, 0
    +24 lo: beq a1, t3, +52 ; remu a3, t4, t2 ; divu t4, t4, t2 ; sb a3, XD(a1) ; add a2, a2, a3 ;
            addi a1, a1, 1 ; j lo
    +52 bne t4, zero, no    +56 ld t4, NB+16 (hi)
    +60 hi: (the same loop, bound t1)
    +88 bne t4, zero, no    +92 lhu t3, 8(a0) (V)   +96 bne a2, t3, no
    +100 li a0, 0 ; j ret   +108 no: li a0, 1       +112 ret: jalr zero, 0(t6)

Contract (`contract`, for any layer `L` whose entry is at `a0`; `contract_layer` for the data table's
entry `i`): a0 = 0 iff `AcceptWords L lo hi` (`lo`, `hi` the two doublewords of NB+8); on acceptance
XD[c] = `wordDigit L lo hi c` for every chain `c < l`; nothing written outside XD; registers preserved
except a0..a3, t1..t4. Steps and cycles are EXACT but data-dependent (`steps`, `cycles`): reject after the
low loop `10 + 7 s` / `10 + 13 s`, reject after the high loop `13 + 7 l` / `13 + 13 l`, reject at the
digit sum `15 + 7 l` / `15 + 13 l`, accept `16 + 7 l` / `16 + 13 l` (7 steps and 13 cycles per digit:
`remu` and `divu` cost 4 cycles each).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Bytes
import ShrincsGolfCandidate.BigRung.Image.Data
import ShrincsGolfCandidate.BigRung.Spec.LayerCodec

namespace ShrincsGolfCandidate.BigRung.M.Dig.DECODE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region XD)
open ShrincsGolfCandidate.BigRung.M.Lib

/-! ### Block specifications -/

/-- One digit loop (low or high word), relative to its head `h`, bound register `R`. -/
structure Loop (image : Image) (h : Word) (R : Reg) : Prop where
  head : ∀ s : MachineState, s.pc = h → fetch image s = some (.base (.BEQ .x11 R 0x1c))
  div : ∀ s : MachineState, s.pc = h + 4 → ∃ t, Steps image s 2 8 t ∧ t.pc = h + 12 ∧
    t.getReg .x13 = rv64_remu (s.getReg .x29) (s.getReg .x7) ∧
    t.getReg .x29 = rv64_divu (s.getReg .x29) (s.getReg .x7) ∧
    (∀ r, r ≠ .x13 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  store : ∀ s : MachineState, s.pc = h + 12 → fetch image s = some (.base (.SB .x11 .x13 0x548))
  next : ∀ s : MachineState, s.pc = h + 16 → ∃ t, Steps image s 3 3 t ∧ t.pc = h ∧
    t.getReg .x12 = s.getReg .x12 + s.getReg .x13 ∧ t.getReg .x11 = s.getReg .x11 + 1 ∧
    (∀ r, r ≠ .x11 → r ≠ .x12 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-- The obligations of the first block. -/
def InitObl (s : MachineState) : Prop :=
  Oblig.all s [.valid ⟨some (.reg .x10), 20⟩ 2, .valid ⟨some (.reg .x10), 6⟩ 2, .align8 (.reg .x10),
    .valid ⟨some (.reg .x10), 4⟩ 2]

/-- The path equations of one instance of DECODE (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  init : ∀ s : MachineState, s.pc = entry → InitObl s → ∃ t, Steps image s 6 6 t ∧ t.pc = entry + 24 ∧
    t.getReg .x6 = Rv.hw (s.getMem (s.getReg .x10)) 2 ∧ t.getReg .x7 = Rv.hw (s.getMem (s.getReg .x10)) 3 ∧
    t.getReg .x28 = Rv.hw (s.getMem (s.getReg .x10 + 16)) 2 ∧ t.getReg .x29 = s.getMem 0xc8 ∧
    t.getReg .x11 = 0 ∧ t.getReg .x12 = 0 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  lo : Loop image (entry + 24) .x28
  loEnd : ∀ s : MachineState, s.pc = entry + 52 → fetch image s = some (.base (.BNE .x29 .x0 0x38))
  hiLoad : ∀ s : MachineState, s.pc = entry + 56 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 60 ∧
    t.getReg .x29 = s.getMem 0xd0 ∧ (∀ r, r ≠ .x29 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  hi : Loop image (entry + 60) .x6
  hiEnd : ∀ s : MachineState, s.pc = entry + 88 → fetch image s = some (.base (.BNE .x29 .x0 0x14))
  sumLoad : ∀ s : MachineState, s.pc = entry + 92 →
    Oblig.all s [.align8 (.reg .x10), .valid ⟨some (.reg .x10), 8⟩ 2] →
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 96 ∧ t.getReg .x28 = Rv.hw (s.getMem (s.getReg .x10 + 8)) 0 ∧
    (∀ r, r ≠ .x28 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  sumTest : ∀ s : MachineState, s.pc = entry + 96 → fetch image s = some (.base (.BNE .x12 .x28 0xc))
  yes : ∀ s : MachineState, s.pc = entry + 100 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 112 ∧
    t.getReg .x10 = 0 ∧ (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  no : ∀ s : MachineState, s.pc = entry + 108 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 112 ∧
    t.getReg .x10 = 1 ∧ (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 112 → fetch image s = some (.base (.JALR .x0 .x31 0))

/-! ### Arithmetic of the machine words -/

theorem remu_toNat (a b : Word) (hb : b ≠ 0) : (rv64_remu a b).toNat = a.toNat % b.toNat := by
  unfold rv64_remu
  have : (b == 0#64) = false := by simpa using hb
  simp [this, BitVec.toNat_umod]

theorem divu_toNat (a b : Word) (hb : b ≠ 0) : (rv64_divu a b).toNat = a.toNat / b.toNat := by
  unfold rv64_divu
  have : (b == 0#64) = false := by simpa using hb
  simp [this, BitVec.toNat_udiv]

theorem getByte_congr {u v : MachineState} (h : ∀ a, u.getMem a = v.getMem a) (x : Word) :
    u.getByte x = v.getByte x := by
  simp only [MachineState.getByte, h]

theorem truncate_ofNat (x : Word) (d : ℕ) (h : x.toNat = d) : x.truncate 8 = BitVec.ofNat 8 d := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, h]

theorem pc_add (e a b c : Word) (h : a + b = c) : e + a + b = e + c := by
  rw [BitVec.add_assoc, h]

theorem toNat_add_small (a : Word) (n : ℕ) (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h]

/-- The byte address of digit `c` in XD. -/
def xdAddr (c : ℕ) : Word := BitVec.ofNat 64 (1352 + c)

/-- Digit `j` of `X` in base `w`. -/
def digit (w X j : ℕ) : ℕ := X / w ^ j % w

/-- The sum of the first `n` digits. -/
def digitSum (w X n : ℕ) : ℕ := ∑ j ∈ Finset.range n, digit w X j

theorem digit_lt (w X j : ℕ) (hw : 0 < w) : digit w X j < w := Nat.mod_lt _ hw

theorem digitSum_le (w X n : ℕ) (hw : 0 < w) : digitSum w X n ≤ n * w := by
  unfold digitSum
  calc ∑ j ∈ Finset.range n, digit w X j ≤ ∑ _j ∈ Finset.range n, w :=
        Finset.sum_le_sum fun j _ => (digit_lt w X j hw).le
    _ = n * w := by simp

/-! ### One digit loop -/

section Loop
variable {image : Image} {h : Word} {R : Reg} (L : Loop image h R) (H : Hash)

/-- The loop head after `i` digits, from the entry values `c0` (index), `X` (word), `S0` (sum). -/
structure Inv (s₀ : MachineState) (c0 X S0 : ℕ) (i : ℕ) (t : MachineState) : Prop where
  pc : t.pc = h
  idx : t.getReg .x11 = BitVec.ofNat 64 (c0 + i)
  word : t.getReg .x29 = BitVec.ofNat 64 (X / (s₀.getReg .x7).toNat ^ i)
  sum : t.getReg .x12 = BitVec.ofNat 64 (S0 + digitSum (s₀.getReg .x7).toNat X i)
  regs : ∀ r, r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x29 → t.getReg r = s₀.getReg r
  bytes : ∀ j < i, t.getByte (xdAddr (c0 + j)) = BitVec.ofNat 8 (digit (s₀.getReg .x7).toNat X j)
  frameB : ∀ a : Word, (a.toNat < 1352 + c0 ∨ 1352 + c0 + i ≤ a.toNat) → t.getByte a = s₀.getByte a
  frameW : ∀ a : Word, ¬ XD.contains a → t.getMem a = s₀.getMem a

theorem xdAddr_toNat (c : ℕ) (hc : c < 32) : (xdAddr c).toNat = 1352 + c := by
  rw [xdAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem align_xd (c : ℕ) (hc : c < 32) : XD.contains (alignToDword (xdAddr c)) := by
  rw [align_eq, xdAddr_toNat c hc]
  simp only [Region.contains, XD, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- One iteration: head with `i` digits done, index below the bound, to the head with `i + 1`. -/
theorem iteration (L : Loop image h R) (H : Hash) (s₀ : MachineState) (c0 X S0 : ℕ) (i : ℕ)
    (t : MachineState) (hI : Inv (h := h) s₀ c0 X S0 i t) (hw : 0 < (s₀.getReg .x7).toNat)
    (hb : c0 + i < 32) (hX : X < 2 ^ 64) (hS : S0 + 32 * 2 ^ 32 < 2 ^ 64)
    (hw32 : (s₀.getReg .x7).toNat < 2 ^ 32) (hn : t.getReg .x11 ≠ t.getReg R) :
    ∃ u, Reaches H image t u 7 13 [] ∧ Inv (h := h) s₀ c0 X S0 (i + 1) u := by
  set w := (s₀.getReg .x7).toNat with hwdef
  have hbr := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (L.head t hI.pc)
    (show classify (.base (.BEQ .x11 R 0x1c)) = some (.branch .eq .x11 R 28) from rfl) rfl
  have hfall : (if CmpOp.eq.eval (t.getReg .x11) (t.getReg R) then t.pc + 28 else t.pc + 4) = h + 4 := by
    rw [if_neg (by simpa [CmpOp.eval] using hn), hI.pc]
  rw [hfall] at hbr
  obtain ⟨t₂, hst₂, hpc₂, h13, h29, hreg₂, hmem₂⟩ := L.div (t.setPC (h + 4)) rfl
  have hx7 : t.getReg .x7 = s₀.getReg .x7 := hI.regs .x7 (by decide) (by decide) (by decide) (by decide)
  have hw0 : s₀.getReg .x7 ≠ 0 := fun e => by rw [hwdef, e] at hw; simp at hw
  have hx11 : t₂.getReg .x11 = BitVec.ofNat 64 (c0 + i) := by
    rw [hreg₂ .x11 (by decide) (by decide)]; exact hI.idx
  have haddr : (t₂.getReg .x11 + signExtend12 0x548) = xdAddr (c0 + i) := by
    rw [hx11, show signExtend12 (0x548 : BitVec 12) = BitVec.ofNat 64 1352 from rfl, xdAddr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hv : accessValid (t₂.getReg .x11 + signExtend12 0x548) 1 = true := by
    rw [haddr]
    simp only [accessValid, rangeValid, MEMORY_BYTES, xdAddr_toNat _ hb]
    simp; omega
  have hsb := Steps.sb (L.store t₂ hpc₂) hv
  rw [haddr, hpc₂, show h + 12 + 4 = h + 16 from pc_add h 12 4 16 rfl] at hsb
  set t₃ := (t₂.setByte (xdAddr (c0 + i)) ((t₂.getReg .x13).truncate 8)).setPC (h + 16) with ht₃
  obtain ⟨u, hst₄, hpc₄, h12, h11, hreg₄, hmem₄⟩ := L.next t₃ rfl
  refine ⟨u, (((Reaches.of_steps hbr).trans (Reaches.of_steps hst₂)).trans
    ((Reaches.of_steps hsb).trans (Reaches.of_steps hst₄))).of_eq rfl rfl rfl, ?_⟩
  have hXi : X / w ^ i < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hX
  have hword : (t.getReg .x29).toNat = X / w ^ i := by
    rw [hI.word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXi]
  have hdig : (t₂.getReg .x13).toNat = digit w X i := by
    rw [h13, show (t.setPC (h + 4)).getReg .x29 = t.getReg .x29 from rfl,
      show (t.setPC (h + 4)).getReg .x7 = t.getReg .x7 from rfl, hx7, remu_toNat _ _ hw0, hword, digit]
  have hdlt : digit w X i < w := digit_lt w X i hw
  have hsumle := digitSum_le w X i hw
  have hreg₃ : ∀ r, t₃.getReg r = t₂.getReg r := fun r => by
    rw [ht₃, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]
  have hmem₃ : ∀ a, t₃.getMem a = (t₂.setByte (xdAddr (c0 + i)) ((t₂.getReg .x13).truncate 8)).getMem a :=
    fun a => rfl
  have hbyte : ∀ a, u.getByte a = if (xdAddr (c0 + i)).toNat = a.toNat then
      BitVec.ofNat 8 (digit w X i) else t.getByte a := by
    intro a
    rw [getByte_congr hmem₄, getByte_congr hmem₃, getByte_setByte, truncate_ofNat _ _ hdig,
      getByte_congr hmem₂]
    rfl
  constructor
  · exact hpc₄
  · rw [h11, hreg₃, hx11]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl]
    omega
  · rw [hreg₄ .x29 (by decide) (by decide), hreg₃, h29,
      show (t.setPC (h + 4)).getReg .x29 = t.getReg .x29 from rfl,
      show (t.setPC (h + 4)).getReg .x7 = t.getReg .x7 from rfl, hx7]
    apply BitVec.eq_of_toNat_eq
    rw [divu_toNat _ _ hw0, hword, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hX),
      Nat.div_div_eq_div_mul, pow_succ]
  · rw [h12, hreg₃, hreg₃, hreg₂ .x12 (by decide) (by decide),
      show (t.setPC (h + 4)).getReg .x12 = t.getReg .x12 from rfl, hI.sum]
    apply BitVec.eq_of_toNat_eq
    have hw' : w < 2 ^ 32 := hw32
    have : i * w ≤ 31 * 2 ^ 32 := Nat.mul_le_mul (by omega) hw'.le
    rw [← hwdef]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hdig]
    have e : digitSum w X (i + 1) = digitSum w X i + digit w X i := by
      simp [digitSum, Finset.sum_range_succ]
    rw [e]
    have hd' : digit w X i < 2 ^ 32 := lt_trans hdlt hw'
    have h1 : S0 + digitSum w X i < 2 ^ 64 := by omega
    have h3 : S0 + (digitSum w X i + digit w X i) < 2 ^ 64 := by omega
    have h4 : S0 + digitSum w X i + digit w X i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3]
    omega
  · intro r h11' h12' h13' h29'
    rw [hreg₄ r h11' h12', hreg₃, hreg₂ r h13' h29']
    exact hI.regs r h11' h12' h13' h29'
  · intro j hj
    rw [hbyte]
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl]
    · rw [if_neg (by rw [xdAddr_toNat _ hb, xdAddr_toNat _ (by omega)]; omega)]
      exact hI.bytes j (by omega)
  · intro a ha
    rw [hbyte, if_neg (by rw [xdAddr_toNat _ hb]; omega)]
    exact hI.frameB a (by omega)
  · intro a ha
    rw [hmem₄, hmem₃, getMem_setByte _ _ _ _ (fun e => ha (by rw [e]; exact align_xd _ hb)), hmem₂]
    exact hI.frameW a ha

/-- **A whole digit loop**: from the head with no digit done, `n = bound - c0` iterations and the exit
branch: `7 n + 1` steps, `13 n + 1` cycles, at `h + 28` with the invariant for `n` digits. -/
theorem run (L : Loop image h R) (H : Hash) (s₀ t₀ : MachineState) (c0 X S0 bound : ℕ)
    (hI : Inv (h := h) s₀ c0 X S0 0 t₀) (hRv : s₀.getReg R = BitVec.ofNat 64 bound)
    (hR : R ≠ .x11 ∧ R ≠ .x12 ∧ R ≠ .x13 ∧ R ≠ .x29) (hcb : c0 ≤ bound) (hb32 : bound ≤ 32)
    (hw : 0 < (s₀.getReg .x7).toNat) (hX : X < 2 ^ 64) (hS : S0 + 32 * 2 ^ 32 < 2 ^ 64)
    (hw32 : (s₀.getReg .x7).toNat < 2 ^ 32) :
    ∃ v, Reaches H image t₀ (v.setPC (h + 28)) (7 * (bound - c0) + 1) (13 * (bound - c0) + 1) [] ∧
      Inv (h := h) s₀ c0 X S0 (bound - c0) v := by
  have hRt : ∀ t, Inv (h := h) s₀ c0 X S0 0 t → True := fun _ _ => trivial
  obtain ⟨v, k, c, qs, rv, ⟨i, hi, hIv, hk, hc, hq⟩, hdone⟩ :=
    Reaches.loop (H := H) (image := image)
      (fun t k c qs => ∃ i, i ≤ bound - c0 ∧ Inv (h := h) s₀ c0 X S0 i t ∧ k = 7 * i ∧ c = 13 * i ∧ qs = [])
      (fun t => t.getReg .x11 = t.getReg R) (fun t => bound - (t.getReg .x11).toNat)
      ⟨0, Nat.zero_le _, hI, rfl, rfl, rfl⟩
      (by
        intro t k c qs _ ⟨i, hi, hIt, hk, hc, hq⟩ hnd
        have hRt : t.getReg R = BitVec.ofNat 64 bound := by
          rw [hIt.regs R hR.1 hR.2.1 hR.2.2.1 hR.2.2.2, hRv]
        have hne : c0 + i ≠ bound := fun e => hnd (by rw [hIt.idx, hRt, e])
        obtain ⟨u, ru, hIu⟩ := iteration L H s₀ c0 X S0 i t hIt hw (by omega) hX hS hw32 hnd
        refine ⟨u, 7, 13, [], ru, ⟨i + 1, by omega, hIu, by omega, by omega, by simp [hq]⟩, ?_⟩
        rw [hIu.idx, hIt.idx, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega)
  have hRv' : v.getReg R = BitVec.ofNat 64 bound := by
    rw [hIv.regs R hR.1 hR.2.1 hR.2.2.1 hR.2.2.2, hRv]
  have hib : i = bound - c0 := by
    have := hdone
    rw [hIv.idx, hRv'] at this
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  subst hib
  have hbr := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (L.head v hIv.pc)
    (show classify (.base (.BEQ .x11 R 0x1c)) = some (.branch .eq .x11 R 28) from rfl) rfl
  have hexit : (if CmpOp.eq.eval (v.getReg .x11) (v.getReg R) then v.pc + 28 else v.pc + 4) = h + 28 := by
    rw [if_pos (by simpa [CmpOp.eval] using hdone), hIv.pc]
  rw [hexit] at hbr
  refine ⟨v, (rv.trans (Reaches.of_steps hbr)).of_eq (by omega) (by omega) (by simp [hq]), hIv⟩

end Loop

/-! ### The contract -/

open Spec (Layer AcceptWords wordDigit)

/-- The two words of the node at NB+8. -/
def lo (s : MachineState) : ℕ := (s.getMem 0xc8).toNat
def hi (s : MachineState) : ℕ := (s.getMem 0xd0).toNat

/-- The layer's numbers fit the code (all layers of the frozen set do: `layerOk`). -/
structure LayerOk (L : Layer) : Prop where
  radix_pos : 0 < L.radix
  radix_lt : L.radix < 2 ^ 32
  split_le : L.split ≤ L.chains
  chains_le : L.chains ≤ 32
  sum_lt : L.digitSum < 2 ^ 64

instance (L : Layer) (x y : ℕ) : Decidable (AcceptWords L x y) := by
  unfold AcceptWords; infer_instance

/-- Preconditions: `a0` points at a layer entry for `L` (fields l, w, V, split at +16, +24, +32, +80),
outside XD; even return address. -/
structure Pre (L : Layer) (s : MachineState) : Prop where
  ok : LayerOk L
  chains : Rv.hw (s.getMem (s.getReg .x10)) 2 = BitVec.ofNat 64 L.chains
  radix : Rv.hw (s.getMem (s.getReg .x10)) 3 = BitVec.ofNat 64 L.radix
  digitSum : Rv.hw (s.getMem (s.getReg .x10 + 8)) 0 = BitVec.ofNat 64 L.digitSum
  split : Rv.hw (s.getMem (s.getReg .x10 + 16)) 2 = BitVec.ofNat 64 L.split
  a0_align : (s.getReg .x10).toNat % 8 = 0
  a0_lo : 1384 ≤ (s.getReg .x10).toNat
  a0_hi : (s.getReg .x10).toNat + 88 ≤ MEMORY_BYTES
  link : (s.getReg .x31).toNat % 2 = 0

/-- What DECODE leaves. -/
structure Post (L : Layer) (s t : MachineState) : Prop where
  result : t.getReg .x10 = if AcceptWords L (lo s) (hi s) then 0 else 1
  digits : AcceptWords L (lo s) (hi s) →
    ∀ c < L.chains, t.getByte (xdAddr c) = BitVec.ofNat 8 (wordDigit L (lo s) (hi s) c)
  frame : ∀ a, ¬ XD.contains a → t.getMem a = s.getMem a
  regs : RegsPreserved s t [.x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29]

/-- Exact steps, by outcome. -/
def steps (L : Layer) (s : MachineState) : ℕ :=
  if ¬ lo s < L.radix ^ L.split then 10 + 7 * L.split
  else if ¬ hi s < L.radix ^ (L.chains - L.split) then 13 + 7 * L.chains
  else if ∑ c ∈ Finset.range L.chains, wordDigit L (lo s) (hi s) c ≠ L.digitSum then 15 + 7 * L.chains
  else 16 + 7 * L.chains

/-- Exact cycles, by outcome. -/
def cycles (L : Layer) (s : MachineState) : ℕ :=
  if ¬ lo s < L.radix ^ L.split then 10 + 13 * L.split
  else if ¬ hi s < L.radix ^ (L.chains - L.split) then 13 + 13 * L.chains
  else if ∑ c ∈ Finset.range L.chains, wordDigit L (lo s) (hi s) c ≠ L.digitSum then 15 + 13 * L.chains
  else 16 + 13 * L.chains

theorem sum_wordDigit (L : Layer) (h : L.split ≤ L.chains) (x y : ℕ) :
    ∑ c ∈ Finset.range L.chains, wordDigit L x y c =
      digitSum L.radix x L.split + digitSum L.radix y (L.chains - L.split) := by
  rw [show L.chains = L.split + (L.chains - L.split) by omega, Finset.sum_range_add,
    show L.split + (L.chains - L.split) - L.split = L.chains - L.split by omega]
  congr 1
  · apply Finset.sum_congr rfl; intro c hc
    simp only [Finset.mem_range] at hc
    simp [wordDigit, hc, digit]
  · apply Finset.sum_congr rfl; intro c _
    simp [wordDigit, digit]

theorem ofNat_eq_zero_iff (n : ℕ) (h : n < 2 ^ 64) : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  · rintro rfl; rfl

theorem ofNat_inj (m n : ℕ) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 m = BitVec.ofNat 64 n ↔ m = n := by
  constructor
  · intro e; have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this
  · rintro rfl; rfl

/-- A conditional branch `bne x, y, off` at `pc`. -/
theorem bne_steps {image : Image} {s : MachineState} {x y : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BNE x y off))) :
    Steps image s 1 1 (s.setPC (if s.getReg x ≠ s.getReg y then s.pc + signExtend13 off else s.pc + 4)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch hf
    (show classify (.base (.BNE x y off)) = some (.branch .ne x y (signExtend13 off)) from rfl) rfl
  convert h using 3
  simp [CmpOp.eval]

section Contract
variable {image : Image} (B : Blocks image) (H : Hash)

/-- The rejecting tail `li a0, 1; ret`. -/
theorem tail_no (u : MachineState) (hu : u.pc = B.entry + 108) :
    ∃ v, Reaches H image u v 2 2 [] ∧ v.pc = u.getReg .x31 &&& ~~~1#64 ∧ v.getReg .x10 = 1 ∧
      (∀ r, r ≠ .x10 → v.getReg r = u.getReg r) ∧ ∀ a, v.getMem a = u.getMem a := by
  obtain ⟨v, hst, hpc, h10, hreg, hmem⟩ := B.no u hu
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret v hpc))
  refine ⟨_, ((Reaches.of_steps hst).trans r₂).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_⟩
  · show (v.getReg .x31 &&& ~~~1#64) = _; rw [hreg .x31 (by decide)]
  · show v.getReg .x10 = 1; exact h10
  · intro r hr; show v.getReg r = _; exact hreg r hr
  · intro a; show v.getMem a = _; exact hmem a

/-- The accepting tail `li a0, 0; j ret; ret`. -/
theorem tail_yes (u : MachineState) (hu : u.pc = B.entry + 100) :
    ∃ v, Reaches H image u v 3 3 [] ∧ v.pc = u.getReg .x31 &&& ~~~1#64 ∧ v.getReg .x10 = 0 ∧
      (∀ r, r ≠ .x10 → v.getReg r = u.getReg r) ∧ ∀ a, v.getMem a = u.getMem a := by
  obtain ⟨v, hst, hpc, h10, hreg, hmem⟩ := B.yes u hu
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret v hpc))
  refine ⟨_, ((Reaches.of_steps hst).trans r₂).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_⟩
  · show (v.getReg .x31 &&& ~~~1#64) = _; rw [hreg .x31 (by decide)]
  · show v.getReg .x10 = 0; exact h10
  · intro r hr; show v.getReg r = _; exact hreg r hr
  · intro a; show v.getMem a = _; exact hmem a

/-- The clobbered registers. -/
def clob : List Reg := [.x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29]

theorem mem_clob {r : Reg} (h : r ∉ clob) :
    r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
  simp only [clob, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- **DECODE** for the layer `L` whose entry is at `a0`. -/
theorem contract (L : Layer) :
    Routine H image B.entry .x31 (Pre L) (steps L) (cycles L) (fun _ => []) (Post L) := by
  intro s hpc hp
  have hok := hp.ok
  have ha := hp.a0_hi; have hal := hp.a0_align; have hlo' := hp.a0_lo
  simp only [MEMORY_BYTES] at ha
  have hval : ∀ k : ℕ, k ≤ 80 → k % 8 = 0 →
      accessValid (s.getReg .x10 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk hk8
    simp only [accessValid, rangeValid, MEMORY_BYTES, toNat_add_small (s.getReg .x10) k (by omega)]
    simp; omega
  have hval2 : ∀ k : ℕ, k ≤ 80 → k % 2 = 0 →
      accessValid (s.getReg .x10 + BitVec.ofNat 64 k) 2 = true := by
    intro k hk hk2
    simp only [accessValid, rangeValid, MEMORY_BYTES, toNat_add_small (s.getReg .x10) k (by omega)]
    simp; omega
  obtain ⟨s₁, hst₁, hpc₁, h6, h7, h28, h29, h11, h12, hreg₁, hmem₁⟩ :=
    B.init s hpc ⟨hval2 20 (by omega) rfl, hval2 6 (by omega) rfl, hal, hval2 4 (by omega) rfl⟩
  have hw : (s₁.getReg .x7).toNat = L.radix := by
    rw [h7, hp.radix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hok.radix_lt; omega)]
  have hwpos : 0 < (s₁.getReg .x7).toNat := by rw [hw]; exact hok.radix_pos
  have hw32 : (s₁.getReg .x7).toNat < 2 ^ 32 := by rw [hw]; exact hok.radix_lt
  have hlo_lt : lo s < 2 ^ 64 := (s.getMem 0xc8).isLt
  have hhi_lt : hi s < 2 ^ 64 := (s.getMem 0xd0).isLt
  have hsplit32 : L.split ≤ 32 := le_trans hok.split_le hok.chains_le
  -- the low loop
  have hI₁ : Inv (h := B.entry + 24) s₁ 0 (lo s) 0 0 s₁ :=
    { pc := hpc₁, idx := by rw [h11]; rfl
      word := by rw [h29, pow_zero, Nat.div_one, lo, BitVec.ofNat_toNat]; rfl
      sum := by rw [h12]; rfl
      regs := fun _ _ _ _ _ => rfl
      bytes := fun j hj => absurd hj (Nat.not_lt_zero _)
      frameB := fun _ _ => rfl
      frameW := fun _ _ => rfl }
  obtain ⟨v₁, r₁, hv₁⟩ := run B.lo H s₁ s₁ 0 (lo s) 0 L.split hI₁ (by rw [h28, hp.split]) (by decide)
    (Nat.zero_le _) hsplit32 hwpos hlo_lt (by norm_num) hw32
  rw [pc_add _ 24 28 52 rfl, Nat.sub_zero] at r₁
  rw [Nat.sub_zero] at hv₁
  have r₀ := Reaches.of_steps (H := H) hst₁
  -- summaries of `v₁`
  have hv₁reg : ∀ r, r ∉ clob → v₁.getReg r = s.getReg r := fun r hr => by
    obtain ⟨a6, a7, -, a11, a12, a13, a28, a29⟩ := mem_clob hr
    rw [hv₁.regs r a11 a12 a13 a29, hreg₁ r a6 a7 a11 a12 a28 a29]
  have hv₁mem : ∀ a, ¬ XD.contains a → v₁.getMem a = s.getMem a := fun a ha => by
    rw [hv₁.frameW a ha, hmem₁]
  have hx29₁ : v₁.getReg .x29 = BitVec.ofNat 64 (lo s / L.radix ^ L.split) := by rw [hv₁.word, hw]
  have hbr₁ := bne_steps (B.loEnd (v₁.setPC (B.entry + 52)) rfl)
  have hzero : ∀ t : MachineState, t.getReg .x0 = 0 := fun _ => rfl
  by_cases hlo : lo s < L.radix ^ L.split
  case neg =>
    -- reject after the low loop
    have hne : (v₁.setPC (B.entry + 52)).getReg .x29 ≠ (v₁.setPC (B.entry + 52)).getReg .x0 := by
      rw [hzero, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hx29₁]
      intro e
      rw [ofNat_eq_zero_iff _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlo_lt),
        Nat.div_eq_zero_iff_lt (Nat.pow_pos hok.radix_pos)] at e
      exact hlo e
    rw [if_pos hne, show (v₁.setPC (B.entry + 52)).pc = B.entry + 52 from rfl,
      pc_add _ 52 (signExtend13 0x38) 108 rfl] at hbr₁
    obtain ⟨v, rv, hvpc, hv10, hvreg, hvmem⟩ := tail_no B H ((v₁.setPC (B.entry + 52)).setPC (B.entry + 108)) rfl
    have hacc : ¬ AcceptWords L (lo s) (hi s) := fun h => hlo h.1
    refine ⟨v, (((r₀.trans r₁).trans (Reaches.of_steps hbr₁)).trans rv).of_eq ?_ ?_ rfl, ?_, ?_⟩
    · simp only [steps, if_pos hlo]; omega
    · simp only [cycles, if_pos hlo]; omega
    · rw [hvpc]; show (v₁.getReg .x31 &&& ~~~1#64) = _
      rw [hv₁reg .x31 (by simp [clob])]
      exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
    · refine ⟨by rw [hv10, if_neg hacc], fun h => absurd h hacc, fun a ha => ?_, fun r hr => ?_⟩
      · rw [hvmem]; exact hv₁mem a ha
      · rw [hvreg r (mem_clob hr).2.2.1]; exact hv₁reg r hr
  case pos =>
  have heq0 : ¬ ((v₁.setPC (B.entry + 52)).getReg .x29 ≠ (v₁.setPC (B.entry + 52)).getReg .x0) := by
    rw [hzero, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hx29₁, not_not,
      ofNat_eq_zero_iff _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlo_lt),
      Nat.div_eq_zero_iff_lt (Nat.pow_pos hok.radix_pos)]
    exact hlo
  rw [if_neg heq0, show (v₁.setPC (B.entry + 52)).pc = B.entry + 52 from rfl,
    pc_add _ 52 4 56 rfl] at hbr₁
  obtain ⟨s₂, hst₂, hpc₂, h29₂, hreg₂, hmem₂⟩ := B.hiLoad ((v₁.setPC (B.entry + 52)).setPC (B.entry + 56)) rfl
  have r₂ := Reaches.of_steps (H := H) hst₂
  have hs₂reg : ∀ r, r ≠ .x29 → s₂.getReg r = v₁.getReg r := fun r h => by rw [hreg₂ r h]; rfl
  have hs₂mem : ∀ a, s₂.getMem a = v₁.getMem a := fun a => by rw [hmem₂]; rfl
  have hx7₂ : s₂.getReg .x7 = s₁.getReg .x7 := by
    rw [hs₂reg _ (by decide), hv₁.regs .x7 (by decide) (by decide) (by decide) (by decide)]
  have hw₂ : (s₂.getReg .x7).toNat = L.radix := by rw [hx7₂, hw]
  have hS0 : digitSum (s₁.getReg .x7).toNat (lo s) L.split ≤ 32 * 2 ^ 32 := by
    have := digitSum_le (s₁.getReg .x7).toNat (lo s) L.split hwpos
    have := Nat.mul_le_mul hsplit32 hw32.le
    omega
  have hI₂ : Inv (h := B.entry + 60) s₂ L.split (hi s) (digitSum (s₁.getReg .x7).toNat (lo s) L.split) 0 s₂ :=
    { pc := hpc₂
      idx := by rw [hs₂reg _ (by decide), hv₁.idx]; simp
      word := by
        rw [h29₂, show ((v₁.setPC (B.entry + 52)).setPC (B.entry + 56)).getMem 0xd0 = v₁.getMem 0xd0 from rfl,
          hv₁mem _ (by decide), pow_zero, Nat.div_one, hi, BitVec.ofNat_toNat]; rfl
      sum := by rw [hs₂reg _ (by decide), hv₁.sum]; simp [digitSum]
      regs := fun _ _ _ _ _ => rfl
      bytes := fun j hj => absurd hj (Nat.not_lt_zero _)
      frameB := fun _ _ => rfl
      frameW := fun _ _ => rfl }
  have hx6₂ : s₂.getReg .x6 = BitVec.ofNat 64 L.chains := by
    rw [hs₂reg _ (by decide), hv₁.regs .x6 (by decide) (by decide) (by decide) (by decide), h6, hp.chains]
  obtain ⟨v₂, r₃, hv₂⟩ := run B.hi H s₂ s₂ L.split (hi s) _ L.chains hI₂ hx6₂ (by decide) hok.split_le
    hok.chains_le (by rw [hw₂]; exact hok.radix_pos) hhi_lt (by omega) (by rw [hw₂]; exact hok.radix_lt)
  rw [pc_add _ 60 28 88 rfl] at r₃
  have hv₂reg : ∀ r, r ∉ clob → v₂.getReg r = s.getReg r := fun r hr => by
    obtain ⟨-, -, -, a11, a12, a13, -, a29⟩ := mem_clob hr
    rw [hv₂.regs r a11 a12 a13 a29, hs₂reg r a29]; exact hv₁reg r hr
  have hv₂10 : v₂.getReg .x10 = s.getReg .x10 := by
    rw [hv₂.regs .x10 (by decide) (by decide) (by decide) (by decide), hs₂reg _ (by decide),
      hv₁.regs .x10 (by decide) (by decide) (by decide) (by decide),
      hreg₁ .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hv₂mem : ∀ a, ¬ XD.contains a → v₂.getMem a = s.getMem a := fun a ha => by
    rw [hv₂.frameW a ha, hs₂mem]; exact hv₁mem a ha
  have hx29₂ : v₂.getReg .x29 = BitVec.ofNat 64 (hi s / L.radix ^ (L.chains - L.split)) := by
    rw [hv₂.word, hw₂]
  have hbr₂ := bne_steps (B.hiEnd (v₂.setPC (B.entry + 88)) rfl)
  have hfinal : ∀ v : MachineState, v.pc = v₂.getReg .x31 &&& ~~~1#64 →
      v.pc = s.getReg .x31 := fun v h => by
    rw [h, hv₂reg .x31 (by simp [clob])]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  by_cases hhi : hi s < L.radix ^ (L.chains - L.split)
  case neg =>
    have hne : (v₂.setPC (B.entry + 88)).getReg .x29 ≠ (v₂.setPC (B.entry + 88)).getReg .x0 := by
      rw [hzero, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hx29₂]
      intro e
      rw [ofNat_eq_zero_iff _ (lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt),
        Nat.div_eq_zero_iff_lt (Nat.pow_pos hok.radix_pos)] at e
      exact hhi e
    rw [if_pos hne, show (v₂.setPC (B.entry + 88)).pc = B.entry + 88 from rfl,
      pc_add _ 88 (signExtend13 0x14) 108 rfl] at hbr₂
    obtain ⟨v, rv, hvpc, hv10, hvreg, hvmem⟩ :=
      tail_no B H ((v₂.setPC (B.entry + 88)).setPC (B.entry + 108)) rfl
    have hacc : ¬ AcceptWords L (lo s) (hi s) := fun h => hhi h.2.1
    have hsl := hok.split_le
    refine ⟨v, (((((r₀.trans r₁).trans (Reaches.of_steps hbr₁)).trans r₂).trans r₃).trans
      ((Reaches.of_steps hbr₂).trans rv)).of_eq ?_ ?_ rfl, hfinal v hvpc, ?_⟩
    · simp only [steps, if_neg (not_not.mpr hlo), if_pos hhi]; omega
    · simp only [cycles, if_neg (not_not.mpr hlo), if_pos hhi]; omega
    · refine ⟨by rw [hv10, if_neg hacc], fun h => absurd h hacc, fun a ha => ?_, fun r hr => ?_⟩
      · rw [hvmem]; exact hv₂mem a ha
      · rw [hvreg r (mem_clob hr).2.2.1]; exact hv₂reg r hr
  case pos =>
  have heq0' : ¬ ((v₂.setPC (B.entry + 88)).getReg .x29 ≠ (v₂.setPC (B.entry + 88)).getReg .x0) := by
    rw [hzero, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hx29₂, not_not,
      ofNat_eq_zero_iff _ (lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt),
      Nat.div_eq_zero_iff_lt (Nat.pow_pos hok.radix_pos)]
    exact hhi
  rw [if_neg heq0', show (v₂.setPC (B.entry + 88)).pc = B.entry + 88 from rfl,
    pc_add _ 88 4 92 rfl] at hbr₂
  have hv32 : Oblig.all ((v₂.setPC (B.entry + 88)).setPC (B.entry + 92))
      [.align8 (.reg .x10), .valid ⟨some (.reg .x10), 8⟩ 2] := by
    show (((v₂.setPC (B.entry + 88)).setPC (B.entry + 92)).getReg .x10).toNat % 8 = 0 ∧
      accessValid (((v₂.setPC (B.entry + 88)).setPC (B.entry + 92)).getReg .x10 + 8) 2 = true
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hv₂10]
    exact ⟨hal, hval2 8 (by omega) rfl⟩
  obtain ⟨s₃, hst₃, hpc₃, h28₃, hreg₃, hmem₃⟩ :=
    B.sumLoad ((v₂.setPC (B.entry + 88)).setPC (B.entry + 92)) rfl hv32
  have r₄ := Reaches.of_steps (H := H) hst₃
  have hx28₃ : s₃.getReg .x28 = BitVec.ofNat 64 L.digitSum := by
    rw [h28₃, show Rv.hw (((v₂.setPC (B.entry + 88)).setPC (B.entry + 92)).getMem
      (((v₂.setPC (B.entry + 88)).setPC (B.entry + 92)).getReg .x10 + 8)) 0 = Rv.hw (v₂.getMem (v₂.getReg .x10 + 8)) 0
      from rfl, hv₂10, hv₂mem _ ?_, hp.digitSum]
    intro hc
    have e := toNat_add_small (s.getReg .x10) 8 (by omega)
    simp only [Region.contains, XD] at hc
    rw [show (s.getReg .x10 + 8) = s.getReg .x10 + BitVec.ofNat 64 8 from rfl, e] at hc
    omega
  have hsumv : ∑ c ∈ Finset.range L.chains, wordDigit L (lo s) (hi s) c =
      digitSum (s₁.getReg .x7).toNat (lo s) L.split + digitSum (s₂.getReg .x7).toNat (hi s) (L.chains - L.split) := by
    rw [hw, hw₂]; exact sum_wordDigit L hok.split_le _ _
  have hx12₃ : s₃.getReg .x12 = BitVec.ofNat 64 (∑ c ∈ Finset.range L.chains, wordDigit L (lo s) (hi s) c) := by
    rw [hreg₃ _ (by decide), show ((v₂.setPC (B.entry + 88)).setPC (B.entry + 92)).getReg .x12 = v₂.getReg .x12
      from rfl, hv₂.sum, hsumv]
  have hsum_lt : ∑ c ∈ Finset.range L.chains, wordDigit L (lo s) (hi s) c < 2 ^ 64 := by
    rw [hsumv]
    have := digitSum_le (s₂.getReg .x7).toNat (hi s) (L.chains - L.split) (by rw [hw₂]; exact hok.radix_pos)
    have := Nat.mul_le_mul (show L.chains - L.split ≤ 32 by have := hok.chains_le; omega)
      (show (s₂.getReg .x7).toNat ≤ 2 ^ 32 by rw [hw₂]; exact hok.radix_lt.le)
    omega
  have hbr₃ := bne_steps (B.sumTest s₃ hpc₃)
  have hs₃reg : ∀ r, r ∉ clob → s₃.getReg r = s.getReg r := fun r hr => by
    rw [hreg₃ r (mem_clob hr).2.2.2.2.2.2.1]; exact hv₂reg r hr
  have hs₃mem : ∀ a, ¬ XD.contains a → s₃.getMem a = s.getMem a := fun a ha => by
    rw [hmem₃]; exact hv₂mem a ha
  have hsl := hok.split_le
  by_cases hsum : ∑ c ∈ Finset.range L.chains, wordDigit L (lo s) (hi s) c = L.digitSum
  case neg =>
    have hne : s₃.getReg .x12 ≠ s₃.getReg .x28 := by
      rw [hx12₃, hx28₃, Ne, ofNat_inj _ _ hsum_lt hok.sum_lt]; exact hsum
    rw [if_pos hne, hpc₃, pc_add _ 96 (signExtend13 0xc) 108 rfl] at hbr₃
    obtain ⟨v, rv, hvpc, hv10, hvreg, hvmem⟩ := tail_no B H (s₃.setPC (B.entry + 108)) rfl
    have hacc : ¬ AcceptWords L (lo s) (hi s) := fun h => hsum h.2.2
    refine ⟨v, (((((((r₀.trans r₁).trans (Reaches.of_steps hbr₁)).trans r₂).trans r₃).trans
      (Reaches.of_steps hbr₂)).trans r₄).trans ((Reaches.of_steps hbr₃).trans rv)).of_eq ?_ ?_ rfl, ?_, ?_⟩
    · simp only [steps, if_neg (not_not.mpr hlo), if_neg (not_not.mpr hhi), if_pos hsum]; omega
    · simp only [cycles, if_neg (not_not.mpr hlo), if_neg (not_not.mpr hhi), if_pos hsum]; omega
    · rw [hvpc]; show (s₃.getReg .x31 &&& ~~~1#64) = _
      rw [hs₃reg .x31 (by simp [clob])]
      exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
    · refine ⟨by rw [hv10, if_neg hacc], fun h => absurd h hacc, fun a ha => ?_, fun r hr => ?_⟩
      · rw [hvmem]; exact hs₃mem a ha
      · rw [hvreg r (mem_clob hr).2.2.1]; exact hs₃reg r hr
  case pos =>
  have heq : ¬ (s₃.getReg .x12 ≠ s₃.getReg .x28) := by rw [hx12₃, hx28₃, hsum]; simp
  rw [if_neg heq, hpc₃, pc_add _ 96 4 100 rfl] at hbr₃
  obtain ⟨v, rv, hvpc, hv10, hvreg, hvmem⟩ := tail_yes B H (s₃.setPC (B.entry + 100)) rfl
  have hacc : AcceptWords L (lo s) (hi s) := ⟨hlo, hhi, hsum⟩
  refine ⟨v, (((((((r₀.trans r₁).trans (Reaches.of_steps hbr₁)).trans r₂).trans r₃).trans
    (Reaches.of_steps hbr₂)).trans r₄).trans ((Reaches.of_steps hbr₃).trans rv)).of_eq ?_ ?_ rfl, ?_, ?_⟩
  · simp only [steps, if_neg (not_not.mpr hlo), if_neg (not_not.mpr hhi), hsum, ne_eq, not_true_eq_false,
      if_false]; omega
  · simp only [cycles, if_neg (not_not.mpr hlo), if_neg (not_not.mpr hhi), hsum, ne_eq, not_true_eq_false,
      if_false]; omega
  · rw [hvpc]; show (s₃.getReg .x31 &&& ~~~1#64) = _
    rw [hs₃reg .x31 (by simp [clob])]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · refine ⟨by rw [hv10, if_pos hacc], fun _ c hc => ?_, fun a ha => ?_, fun r hr => ?_⟩
    · have hmv : ∀ a, v.getMem a = v₂.getMem a := fun a => by
        rw [hvmem]; show s₃.getMem a = _; rw [hmem₃]; rfl
      rw [getByte_congr hmv]
      by_cases hcs : c < L.split
      · rw [hv₂.frameB _ (Or.inl (by rw [xdAddr_toNat _ (by omega)]; omega)), getByte_congr hs₂mem]
        have := hv₁.bytes c hcs
        rw [Nat.zero_add, hw] at this
        rw [this]
        simp [wordDigit, hcs, digit]
      · have := hv₂.bytes (c - L.split) (by omega)
        rw [show L.split + (c - L.split) = c by omega, hw₂] at this
        rw [this]
        simp [wordDigit, hcs, digit]
    · rw [hvmem]; exact hs₃mem a ha
    · rw [hvreg r (mem_clob hr).2.2.1]; exact hs₃reg r hr

end Contract

/-! ### Instantiation for the layer entries of the data table -/

open Spec (LAYERS layer)

theorem layerOk (i : Fin LAYERS) : LayerOk (layer i) := by
  have h : ∀ i : Fin LAYERS, 0 < (layer i).radix ∧ (layer i).radix < 2 ^ 32 ∧
      (layer i).split ≤ (layer i).chains ∧ (layer i).chains ≤ 32 ∧ (layer i).digitSum < 2 ^ 64 := by decide
  obtain ⟨a, b, c, d, e⟩ := h i
  exact ⟨a, b, c, d, e⟩

/-- DECODE's precondition for layer `i`: `a0` = the address of entry `i` of the loaded data table. -/
structure PreLayer (i : Fin LAYERS) (s : MachineState) : Prop where
  a0 : s.getReg .x10 = BitVec.ofNat 64 (Rv.DATA.base + Image.entryOffset i)
  loaded : Image.Loaded s
  link : (s.getReg .x31).toNat % 2 = 0

theorem entry_field (i : Fin LAYERS) (s : MachineState) (h : PreLayer i s) (k : ℕ) (hk : k < 11) :
    Rv.hw (s.getMem (s.getReg .x10 + BitVec.ofNat 64 (8 * (k / 4)))) (k % 4) =
      BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have hi : (i : ℕ) < 4 := i.isLt
  have e : BitVec.ofNat 64 (Rv.DATA.base + Image.entryOffset i) + BitVec.ofNat 64 (8 * (k / 4)) =
      BitVec.ofNat 64 (Rv.DATA.base + 8 * (3 * i + k / 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show Rv.DATA.base = 16776576 from rfl,
      Image.entryOffset]
    omega
  rw [h.a0, e, h.loaded _ (by omega), Rv.hw, Image.data_entries i ⟨k, hk⟩]
  exact Image.hw_ofNat16 _ (Image.fields_lt i ⟨k, hk⟩)

theorem pre_of_layer (i : Fin LAYERS) (s : MachineState) (h : PreLayer i s) : Pre (layer i) s := by
  have hi : (i : ℕ) < 4 := i.isLt
  have f := entry_field i s h
  have hD : Rv.DATA.base = 16776576 := rfl
  have hbase : (s.getReg .x10).toNat = Rv.DATA.base + 24 * i := by
    rw [h.a0, BitVec.toNat_ofNat, Image.entryOffset, hD, Nat.mod_eq_of_lt (by omega)]
  refine ⟨layerOk i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.link⟩
  · have := f 2 (by omega); simpa [Image.LayerEntry.fields, Image.layerEntry] using this
  · have := f 3 (by omega); simpa [Image.LayerEntry.fields, Image.layerEntry] using this
  · exact f 4 (by omega)
  · exact f 10 (by omega)
  · rw [hbase, hD]; omega
  · rw [hbase, hD]; omega
  · rw [hbase, hD]; simp only [MEMORY_BYTES]; omega

/-- **DECODE for layer `i`** of the data table. -/
theorem contract_layer {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) :
    Routine H image B.entry .x31 (PreLayer i) (steps (layer i)) (cycles (layer i)) (fun _ => [])
      (Post (layer i)) :=
  (contract B H (layer i)).mono (pre_of_layer i) (fun _ _ _ h => h)

end ShrincsGolfCandidate.BigRung.M.Dig.DECODE

#print axioms ShrincsGolfCandidate.BigRung.M.Dig.DECODE.contract
#print axioms ShrincsGolfCandidate.BigRung.M.Dig.DECODE.contract_layer
