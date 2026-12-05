import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

/-!
# `S = 2,888 B` (`Wave 9B Tier 1B`) signature codec kernels (`SigMem.lean`)

RV64IM specs of the split mixed-radix codec kernels, tied to `Security.WaveD.FracCodec`:
1. `LimbsAt` / `LimbsAtN`: `UInt32` limbs of `SMALL` (`1,184` bits = `37 × 32`, with limb `37 = 0`)
   at `LIMBS = 0x4800` (`getWord32` view), plus `u16` (`sh`/`lhu`) helpers for `ADDR_CARRY_SQ = 0x49c0`
   (`5 × u16`).
2. `divModLimbs_spec` (`divmod_limbs`, verify, `18` insns): variable limb count `a1 = n` (`1 ≤ n ≤ 64`);
   `LIMBS[0..n-1] ← (divModLimbs32 D ls).1`, `a0 ← rem` (`9*n + 9` steps, `15*n + 9` cycles; preserves `a1`).
3. `checkZeroLimbs_spec` (`check_zero_limbs`, verify, `11` insns): `a0 = 0` iff `LIMBS[lo..lo+count-1] == 0`
   (`5*count + 6` steps/cycles, read-only).
4. `unpack665Stage_spec` (`unpack_66_5_stage`, verify, `21` insns): `n_chunks` iterations of `divmod_limbs(66^5, n_limbs)`
   + 5-digit base-66 byte split to `s1` (`n_chunks * (9*n_limbs + 46) + 8` steps, `n_chunks * (15*n_limbs + 76) + 8` cycles).
5. `mulAddLimbs_spec` (`muladd_limbs`, sign, `10` insns): `LIMBS ← (mulAddLimbs32 D ls c).1`, `a1 ← carry`.
6. `getBits_spec` (`get_bits`, verify, `13` insns): `n ≤ 64`-bit window of `SIG = 80`.
7. `putBits_spec` (`put_bits`, sign, `18` insns): OR an `n`-bit value into `WBUF = 0x5000`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false

theorem rv64_divu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem rv64_remu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

/-! ### 1. Word32 memory lemmas, limb array, and `u16` (`ADDR_CARRY_SQ`) helpers -/

theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a = v := by
  simp only [MachineState.getWord32, MachineState.setWord32, MachineState.getMem_setMem_eq]
  exact extractWord32_replaceWord32_eq _ _ _ (by have := byteOffset_lt_8 a; omega)

theorem getWord32_setWord32_ne (s : MachineState) (a a' : Word) (v : BitVec 32)
    (ha : a.toNat % 4 = 0) (ha' : a'.toNat % 4 = 0) (hne : a' ≠ a) :
    (s.setWord32 a v).getWord32 a' = s.getWord32 a' := by
  simp only [MachineState.getWord32, MachineState.setWord32]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a / 4 ≠ byteOffset a' / 4 := by
      intro hdiv
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      have hb1 : byteOffset a % 4 = 0 := by rw [byteOffset_eq]; omega
      have hb2 : byteOffset a' % 4 = 0 := by rw [byteOffset_eq]; omega
      rw [hal] at h2; omega
    exact extractWord32_replaceWord32_ne _ _ _ _
      (by have := byteOffset_lt_8 a; omega) (by have := byteOffset_lt_8 a'; omega) hbo
  · rw [MachineState.getMem_setMem_ne hal]

theorem getMem_setWord32_ne (s : MachineState) (a : Word) (v : BitVec 32) (wa : Word)
    (hne : wa ≠ alignToDword a) : (s.setWord32 a v).getMem wa = s.getMem wa := by
  simp [MachineState.setWord32, MachineState.getMem_setMem_ne hne]

/-- Address of limb `i` (`LIMBS = 0x4800`). -/
def limbA (i : Nat) : Word := BitVec.ofNat 64 (0x4800 + 4 * i)

def N_LIMBS : Nat := 38

/-- The first `n` `SMALL` limbs `ls` are in memory at `LIMBS = 0x4800`. -/
def LimbsAtN (s : MachineState) (n : Nat) (ls : List Nat) : Prop :=
  ∀ i < n, (s.getWord32 (limbA i)).toNat = ls.getD i 0

/-- The `38` `SMALL` limbs `ls` are in memory. -/
def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ∀ i < N_LIMBS, (s.getWord32 (limbA i)).toNat = ls.getD i 0

theorem LimbsAt_iff_LimbsAtN (s : MachineState) (ls : List Nat) :
    LimbsAt s ls ↔ LimbsAtN s N_LIMBS ls := Iff.rfl

theorem limbA_toNat {i : Nat} (hi : i < 64) : (limbA i).toNat = 0x4800 + 4 * i := by
  unfold limbA; exact bv_ofNat_toNat_of_lt (by omega)

theorem limbA_ne {i j : Nat} (hi : i < 64) (hj : j < 64) (h : i ≠ j) : limbA i ≠ limbA j := by
  intro heq; have := congrArg BitVec.toNat heq; rw [limbA_toNat hi, limbA_toNat hj] at this; omega

theorem limbA_valid {i : Nat} (hi : i < 64) : accessValid (limbA i) 4 = true :=
  accessValid_of_nat _ 4 (by rw [limbA_toNat hi]; unfold MEMORY_BYTES; omega) (by rw [limbA_toNat hi]; omega)

theorem limbA_align {i : Nat} (hi : i < 64) : (limbA i).toNat % 4 = 0 := by rw [limbA_toNat hi]; omega

theorem limbA_frame {i : Nat} (hi : i < 64) (wa : Word) (h : wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) :
    wa ≠ alignToDword (limbA i) := by
  intro heq; have := congrArg BitVec.toNat heq
  rw [alignToDword_toNat, limbA_toNat hi] at this; omega

theorem LimbsAtN.of_getMem {s t : MachineState} {n : Nat} {ls : List Nat}
    (hn : n ≤ 64) (h : LimbsAtN s n ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4900 → t.getMem a = s.getMem a) :
    LimbsAtN t n ls := by
  intro i hi
  have ha : (alignToDword (limbA i)).toNat = (0x4800 + 4 * i) - (0x4800 + 4 * i) % 8 := by
    rw [alignToDword_toNat, limbA_toNat (by omega)]
  have hget : t.getWord32 (limbA i) = s.getWord32 (limbA i) := by
    unfold MachineState.getWord32; rw [hm (alignToDword (limbA i)) (by omega) (by omega)]
  rw [hget]; exact h i hi

theorem LimbsAtN.take {s : MachineState} {m n : Nat} {ls : List Nat}
    (hnm : n ≤ m) (h : LimbsAtN s m ls) : LimbsAtN s n (ls.take n) := by
  intro i hi
  rw [h i (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem getD_drop_cons {ls : List Nat} {k : Nat} (hk : k < ls.length) :
    ls.drop k = ls.getD k 0 :: ls.drop (k + 1) := by
  have h1 : ls.getD k 0 = ls[k] := by simp [List.getD_eq_getElem?_getD, hk]
  rw [h1]; exact List.drop_eq_getElem_cons hk

theorem limbsOK_drop {ls : List Nat} (h : FracCodec.LimbsOK ls) (k : Nat) : FracCodec.LimbsOK (ls.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem limbsOK_take {ls : List Nat} (h : FracCodec.LimbsOK ls) (n : Nat) : FracCodec.LimbsOK (ls.take n) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem limbsOK_getD {ls : List Nat} (h : FracCodec.LimbsOK ls) (k : Nat) : ls.getD k 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : ls[k]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hk)

theorem ofLimbs_append (xs ys : List Nat) :
    FracCodec.ofLimbs (xs ++ ys) = FracCodec.ofLimbs xs + 2 ^ (32 * xs.length) * FracCodec.ofLimbs ys := by
  induction xs with
  | nil => simp [FracCodec.ofLimbs]
  | cons x xs ih =>
    simp only [List.cons_append, FracCodec.ofLimbs, ih, List.length_cons]
    have hpow : 2 ^ (32 * (xs.length + 1)) = 2 ^ 32 * 2 ^ (32 * xs.length) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring

theorem ofLimbs_eq_zero_of_all_zero : ∀ (xs : List Nat),
    (∀ i < xs.length, xs.getD i 0 = 0) → FracCodec.ofLimbs xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x = 0 := by simpa using h 0 (by simp)
    have hxs : FracCodec.ofLimbs xs = 0 :=
      ofLimbs_eq_zero_of_all_zero xs fun i hi => by simpa using h (i + 1) (by simp; omega)
    simp [FracCodec.ofLimbs, hx, hxs]

theorem ofLimbs_eq_zero_iff (xs : List Nat) :
    FracCodec.ofLimbs xs = 0 ↔ ∀ i < xs.length, xs.getD i 0 = 0 := by
  constructor
  · intro hz i hi
    induction xs generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      simp only [FracCodec.ofLimbs] at hz
      have hx : x = 0 := by omega
      have hxs : FracCodec.ofLimbs xs = 0 := by omega
      cases i with
      | zero => simpa using hx
      | succ j => simpa using ih hxs j (by simp at hi; omega)
  · exact ofLimbs_eq_zero_of_all_zero xs

theorem ofLimbs_eq_take_of_zero {ls : List Nat} {n : Nat}
    (hzero : ∀ i, n ≤ i → i < ls.length → ls.getD i 0 = 0) :
    FracCodec.ofLimbs (ls.take n) = FracCodec.ofLimbs ls := by
  conv_rhs => rw [← List.take_append_drop n ls]
  rw [ofLimbs_append]
  have hdrop0 : FracCodec.ofLimbs (ls.drop n) = 0 := by
    apply ofLimbs_eq_zero_of_all_zero
    intro j hj
    rw [List.length_drop] at hj
    have hget : (ls.drop n).getD j 0 = ls.getD (n + j) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hget]
    exact hzero (n + j) (by omega) (by omega)
  rw [hdrop0, Nat.mul_zero, Nat.add_zero]

theorem ofLimbs_ge_of_ne_zero : ∀ (ls : List Nat) (i : Nat),
    i < ls.length → ls.getD i 0 ≠ 0 → 2 ^ (32 * i) ≤ FracCodec.ofLimbs ls
  | [], _, hi, _ => by simp at hi
  | x :: xs, 0, _, hne => by
    have hx : x ≠ 0 := by simpa using hne
    simp only [FracCodec.ofLimbs, Nat.mul_zero, pow_zero]; omega
  | x :: xs, i + 1, hi, hne => by
    have hih := ofLimbs_ge_of_ne_zero xs i (by simp at hi; omega) (by simpa using hne)
    simp only [FracCodec.ofLimbs]
    have hpow : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    calc 2 ^ 32 * 2 ^ (32 * i) ≤ 2 ^ 32 * FracCodec.ofLimbs xs := Nat.mul_le_mul_left _ hih
      _ ≤ x + 2 ^ 32 * FracCodec.ofLimbs xs := Nat.le_add_left _ _

/-! ### `u16` (`sh`/`lhu`) helpers for `ADDR_CARRY_SQ = 0x49c0` (`5 × u16`) -/

/-- Address of `ADDR_CARRY_SQ[k]` (`0x49c0 + 2 * k`, `k ∈ 0..4`). -/
def carrySqA (k : Nat) : Word := BitVec.ofNat 64 (0x49c0 + 2 * k)

theorem carrySqA_toNat {k : Nat} (hk : k < 8) : (carrySqA k).toNat = 0x49c0 + 2 * k := by
  unfold carrySqA; exact bv_ofNat_toNat_of_lt (by omega)

theorem carrySqA_ne {i j : Nat} (hi : i < 8) (hj : j < 8) (h : i ≠ j) : carrySqA i ≠ carrySqA j := by
  intro heq; have := congrArg BitVec.toNat heq; rw [carrySqA_toNat hi, carrySqA_toNat hj] at this; omega

theorem carrySqA_align {k : Nat} (hk : k < 8) : (carrySqA k).toNat % 2 = 0 := by
  rw [carrySqA_toNat hk]; omega

theorem carrySqA_valid {k : Nat} (hk : k < 8) : accessValid (carrySqA k) 2 = true :=
  accessValid_of_nat _ 2 (by rw [carrySqA_toNat hk]; unfold MEMORY_BYTES; omega) (by rw [carrySqA_toNat hk]; omega)

theorem carrySqA_frame {k : Nat} (hk : k < 8) (wa : Word) (h : wa.toNat < 0x49c0 ∨ 0x49d0 ≤ wa.toNat) :
    wa ≠ alignToDword (carrySqA k) := by
  intro heq; have := congrArg BitVec.toNat heq
  rw [alignToDword_toNat, carrySqA_toNat hk] at this; omega

theorem trunc16_ofNat_toNat {n : Nat} (hn : n < 2 ^ 16) : ((BitVec.ofNat 64 n).truncate 16).toNat = n := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt hn

theorem zeroExtend64_ofNat16 {n : Nat} (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 (BitVec.ofNat 16 n)).toNat = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem zeroExtend64_getHalfword_eq {s : MachineState} {a : Word} {n : Nat}
    (hn : n < 2 ^ 16) (h : (s.getHalfword a).toNat = n) :
    (s.getHalfword a).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 (s.getHalfword a)).toNat = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]

/-! ### 2. `divmod_limbs` (`18` insns, verify, variable `a1 = n_limbs`) -/

def dmCodeLit : List (BitVec 32) := [0xfff58393#32, 0x00239393#32, 0x000052b7#32, 0x80028293#32,
  0x007282b3#32, 0x00000313#32, 0x00058393#32, 0x0002ee03#32, 0x02031313#32, 0x006e6e33#32,
  0x02ae5eb3#32, 0x02ae7333#32, 0x01d2a023#32, 0xffc28293#32, 0xfff38393#32, 0xfe0390e3#32,
  0x00030513#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem divModLimbsCode_eq : divModLimbsCode = dmCodeLit := rfl

private def dmBlkInit : List (BitVec 32) := (dmCodeLit.drop 0).take 7
private def dmBlkArith : List (BitVec 32) := (dmCodeLit.drop 8).take 4
private def dmBlkNext : List (BitVec 32) := (dmCodeLit.drop 13).take 3
private def dmBlkFin : List (BitVec 32) := (dmCodeLit.drop 16).take 1
shrincs_block dmSymInit := symRun {} dmBlkInit 0x1000#64 10
shrincs_block dmSymArith := symRun {} dmBlkArith 0x1000#64 6
shrincs_block dmSymNext := symRun {} dmBlkNext 0x1000#64 6
shrincs_block dmSymFin := symRun {} dmBlkFin 0x1000#64 4
private theorem dmIndepInit : allPcIndep dmBlkInit = true := rfl
private theorem dmIndepArith : allPcIndep dmBlkArith = true := rfl
private theorem dmIndepNext : allPcIndep dmBlkNext = true := rfl
private theorem dmIndepFin : allPcIndep dmBlkFin = true := rfl

/-- Registers clobbered by `divmod_limbs` (`t0..t4`, `a0`). Note `a1` (`.x11`) is preserved! -/
def divModLimbsClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]
private theorem dmPresInit : regFilePreserved [.x5, .x6, .x7] dmSymInit.res.st.regs = true := rfl
private theorem dmPresArith : regFilePreserved [.x6, .x28, .x29] dmSymArith.res.st.regs = true := rfl
private theorem dmPresNext : regFilePreserved [.x5, .x7] dmSymNext.res.st.regs = true := rfl
private theorem dmPresFin : regFilePreserved [.x10] dmSymFin.res.st.regs = true := rfl
private theorem dmMemInit : dmSymInit.res.st.mem = [] := rfl
private theorem dmMemArith : dmSymArith.res.st.mem = [] := rfl
private theorem dmMemNext : dmSymNext.res.st.mem = [] := rfl
private theorem dmMemFin : dmSymFin.res.st.mem = [] := rfl

private theorem decode_lwu_x28_x5 : decodeInstruction 0x0002ee03#32 = some (.base (.LWU .x28 .x5 0#12)) := rfl
private theorem decode_sw_x5_x29 : decodeInstruction 0x01d2a023#32 = some (.base (.SW .x5 .x29 0#12)) := rfl

/-- Loop invariant of `dml_loop` (`base + 28`) with `k` limbs left out of `n`. -/
def DmInv (D n : Nat) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k - 4) ∧
  u.getReg .x6 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D (ls.drop k)).2 ∧
  u.getReg .x7 = BitVec.ofNat 64 k ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = ls.getD i 0) ∧
  (∀ i, k ≤ i → i < n →
    (u.getWord32 (limbA i)).toNat = (FracCodec.divModLimbs32 D (ls.drop k)).1.getD (i - k) 0)

private theorem dm_iter {image : Image} {base : Word} (hcode : CodeAt image base dmCodeLit)
    (D n : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (hn : n ≤ 64)
    (ls : List Nat) (hlen : ls.length = n)
    (hok : FracCodec.LimbsOK ls) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (u : MachineState) (hpc : u.pc = base + 28#64) (hinv : DmInv D n ls k u) :
    ∃ w : MachineState, Steps image u 9 15 w ∧
      w.pc = (if k - 1 = 0 then base + 64#64 else base + 28#64) ∧
      DmInv D n ls (k - 1) w ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] u w ∧
      (∀ i, n ≤ i → i < 64 → w.getWord32 (limbA i) = u.getWord32 (limbA i)) ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  obtain ⟨h5, h6, h7, h10, hlow, hhigh⟩ := hinv
  set rest := ls.drop k with hrest
  set l := ls.getD (k - 1) 0 with hl
  have hdrop : ls.drop (k - 1) = l :: rest := by
    rw [hrest, show k = (k - 1) + 1 by omega]; exact getD_drop_cons (by omega)
  set r := (FracCodec.divModLimbs32 D rest).2 with hr
  have hrD : r < D := (FracCodec.divModLimbs32_ok hD0 hD (limbsOK_drop hok k)).2
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨hcur, hq⟩ := FracCodec.divStep_noOverflow hrD hD hl32
  have haddr : BitVec.ofNat 64 (0x4800 + 4 * k - 4) = limbA (k - 1) := by
    unfold limbA; congr 1; omega
  -- lwu t3, 0(t0) at idx 7 (+28)
  have hlwu_code : dmCodeLit[7]? = some 0x0002ee03#32 := rfl
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 7 _ hlwu_code u (by rw [hpc]), decode_lwu_x28_x5]
  have hse0 : signExtend12 0#12 = 0#64 := rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [h5, hse0, BitVec.add_zero, haddr]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x28 ((u.getWord32 (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 l := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h5, hse0, BitVec.add_zero, haddr]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, hlow (k - 1) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr1 : RegsPreserved [.x28] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1pc : u1.pc = base + 32#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  -- slli, or, divu, remu at idx 8..11 (+32..+44)
  have hsubA : CodeAt image (base + 32#64) dmBlkArith := CodeAt.sub hcode 8 4 (by decide)
  have hst2 := symRun_reloc dmSymArith dmIndepArith hsubA u1 hu1pc trivial
  set u2 := dmSymArith.res.st.toState u1 (dmSymArith.res.pc.eval u1 + (base + 32#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x6, .x28, .x29] u1 u2 := SymState.regsPreserved dmPresArith u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil dmMemArith u1 _
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 r := by rw [hr1 .x6 (by decide), h6]
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 D := by rw [hr1 .x10 (by decide), h10]
  have hcurbv : BitVec.ofNat 64 l ||| (BitVec.ofNat 64 r <<< 32) = BitVec.ofNat 64 (r * 2 ^ 32 + l) := by
    rw [bv_or_shift_eq_add (a := l) (b := r) (k := 32) hl32 (by norm_num) (lt_of_le_of_lt (Nat.le_add_right _ _) hcur)]
    rw [Nat.add_comm l]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 ((r * 2 ^ 32 + l) / D) := by
    simp only [hu2, SymState.toState_getReg, dmSymArith.res, RegFile.get, E.eval, BinOp.eval, hu1_28, hu1_6,
      hu1_10, hsh32, hcurbv]
    exact rv64_divu_ofNat' _ _ hcur hD0 (by omega)
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 ((r * 2 ^ 32 + l) % D) := by
    simp only [hu2, SymState.toState_getReg, dmSymArith.res, RegFile.get, E.eval, BinOp.eval, hu1_28, hu1_6,
      hu1_10, hsh32, hcurbv]
    exact rv64_remu_ofNat' _ _ hcur hD0 (by omega)
  have hu2pc : u2.pc = base + 48#64 := by
    simp only [hu2, SymState.toState_pc, dmSymArith.res, E.eval]; exact bv_reloc_pc base 32#64 16#64
  -- sw t4, 0(t0) at idx 12 (+48)
  have hsw_code : dmCodeLit[12]? = some 0x01d2a023#32 := rfl
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode 12 _ hsw_code u2 (by rw [hu2pc]), decode_sw_x5_x29]
  have hu2_5 : u2.getReg .x5 = limbA (k - 1) := by
    rw [hr2 .x5 (by decide), hr1 .x5 (by decide), h5, haddr]
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hu2_5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x29).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hr3 : RegsPreserved [] u2 u3 := fun r _ => by
    rw [hu3, MachineState.getReg_setPC]; rfl
  have hu3pc : u3.pc = base + 52#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hu3_word : ∀ i < 64, (u3.getWord32 (limbA i)).toNat =
      if i = k - 1 then ((u2.getReg .x29).truncate 32).toNat else (u.getWord32 (limbA i)).toNat := by
    intro i hi
    rw [hu3]; change ((u2.setWord32 (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x29).truncate 32)).getWord32 (limbA i)).toNat = _
    rw [hu2_5, hse0, BitVec.add_zero]
    by_cases hik : i = k - 1
    · rw [if_pos hik, hik, getWord32_setWord32_eq]
    · rw [if_neg hik, getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align hi) (limbA_ne hi (by omega) hik)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  have hq32 : ((BitVec.ofNat 64 ((r * 2 ^ 32 + l) / D)).truncate 32).toNat = (r * 2 ^ 32 + l) / D := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt hq
  -- addi t0, -4; addi t2, -1; bne t2, zero, dml_loop at idx 13..15 (+52..+60)
  have hsubN : CodeAt image (base + 52#64) dmBlkNext := CodeAt.sub hcode 13 3 (by decide)
  have hst4 := symRun_reloc dmSymNext dmIndepNext hsubN u3 hu3pc trivial
  set w := dmSymNext.res.st.toState u3 (dmSymNext.res.pc.eval u3 + (base + 52#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5, .x7] u3 w := SymState.regsPreserved dmPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil dmMemNext u3 _
  have hu3_5 : u3.getReg .x5 = limbA (k - 1) := by rw [hr3 .x5 (by simp), hu2_5]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 k := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]
  have hk1bv : BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
    rw [show k = (k - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega)]; simp
  have hw7 : w.getReg .x7 = BitVec.ofNat 64 (k - 1) := by
    simp only [hw, SymState.toState_getReg, dmSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_7, hk1bv]
  have hw5 : w.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * (k - 1) - 4) := by
    simp only [hw, SymState.toState_getReg, dmSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, limbA_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  have hwpc : w.pc = (if k - 1 = 0 then base + 64#64 else base + 28#64) := by
    simp only [hw, SymState.toState_pc, dmSymNext.res, E.eval, CmpOp.eval, BinOp.eval, hu3_7, hk1bv]
    by_cases h0 : k - 1 = 0
    · rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_pos rfl]
      exact bv_reloc_pc base 52#64 12#64
    · have hne : BitVec.ofNat 64 (k - 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 52#64 0xffffffffffffffe8#64
  have hstAll : Steps image u 9 15 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
  have hregs : RegsPreserved [.x5, .x6, .x7, .x28, .x29] u w :=
    ((hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)).trans hr4 (fun _ h => h) (by decide)
  refine ⟨w, hstAll, hwpc, ⟨hw5, ?_, hw7, ?_, ?_, ?_⟩, hregs, ?_, ?_⟩
  · rw [hr4 .x6 (by decide), hr3 .x6 (by simp), hu2_6, hdrop]; rfl
  · rw [hr4 .x10 (by decide), hr3 .x10 (by simp), hr2 .x10 (by decide), hu1_10]
  · intro i hi
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by omega), if_neg (by omega)]
    exact hlow i (by omega)
  · intro i hi1 hi2
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by omega), hdrop]
    by_cases hik : i = k - 1
    · rw [if_pos hik, hu2_29, hq32, hik, Nat.sub_self]; rfl
    · rw [if_neg hik, hhigh i (by omega) hi2]
      simp only [FracCodec.divModLimbs32]
      rw [show i - (k - 1) = (i - k) + 1 by omega]; rfl
  · intro i hi1 hi2
    apply BitVec.eq_of_toNat_eq
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i hi2, if_neg (by omega)]
  · intro wa hwa
    rw [hm4, hu3, MachineState.getMem_setPC, hu2_5, hse0, BitVec.add_zero,
      getMem_setWord32_ne _ _ _ _ (limbA_frame (by omega) wa hwa), hm2]
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem dm_loop {image : Image} {base : Word} (hcode : CodeAt image base dmCodeLit)
    (D n : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (hn : n ≤ 64)
    (ls : List Nat) (hlen : ls.length = n) (hok : FracCodec.LimbsOK ls) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ u : MachineState, u.pc = base + 28#64 → DmInv D n ls k u →
      ∃ w : MachineState, Steps image u (9 * k) (15 * k) w ∧ w.pc = base + 64#64 ∧ DmInv D n ls 0 w ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29] u w ∧
        (∀ i, n ≤ i → i < 64 → w.getWord32 (limbA i) = u.getWord32 (limbA i)) ∧
        (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk u hpc hinv
    obtain ⟨w1, hst1, hpc1, hinv1, hr1, hw1, hm1⟩ :=
      dm_iter hcode D n hD0 hD hn ls hlen hok (k + 1) (by omega) hk u hpc hinv
    simp only [Nat.add_sub_cancel] at hpc1 hinv1
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨w1, hst1, by simpa using hpc1, hinv1, hr1, hw1, hm1⟩
    · rw [if_neg hk0] at hpc1
      obtain ⟨w2, hst2, hpc2, hinv2, hr2, hw2, hm2⟩ := ih (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, hinv2,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h),
        fun i hi1 hi2 => (hw2 i hi1 hi2).trans (hw1 i hi1 hi2),
        fun wa hwa => (hm2 wa hwa).trans (hm1 wa hwa)⟩

/-- **`divmod_limbs` spec** (variable limb count `a1 = n`, `1 ≤ n ≤ 64`):
    divides `LIMBS[0..n-1]` by `a0 = D` (`0 < D ≤ 2^32`) in place, returning remainder in `a0`
    and preserving `a1` (`9*n + 9` steps, `15*n + 9` cycles). -/
theorem divModLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base divModLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D n : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ls : List Nat) (hlen : ls.length = n)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAtN s n ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState, Steps image s (9 * n + 9) (15 * n + 9) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAtN t n (FracCodec.divModLimbs32 D ls).1 ∧
      t.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved divModLimbsClob s t ∧
      (∀ i, n ≤ i → i < 64 → t.getWord32 (limbA i) = s.getWord32 (limbA i)) ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  rw [divModLimbsCode_eq] at hcode
  have hsub0 : CodeAt image base dmBlkInit := by
    have := CodeAt.sub hcode 0 7 (by decide); simpa [dmBlkInit] using this
  have hst0 := symRun_reloc dmSymInit dmIndepInit hsub0 s hpc trivial
  set u := dmSymInit.res.st.toState s (dmSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved dmPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil dmMemInit s _
  have hupc : u.pc = base + 28#64 := by
    simp only [hu, SymState.toState_pc, dmSymInit.res, E.eval]; exact bv_reloc_pc0 base 28#64
  have hdropn : ls.drop n = [] := by rw [List.drop_eq_nil_iff]; omega
  have hsh2 : (2#64 : Word).toNat % 64 = 2 := rfl
  have hinv : DmInv D n ls n u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval, BinOp.eval, ha1, hsh2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      have hn1_sub : (n + (2 ^ 64 - 1)) % 2 ^ 64 = n - 1 := by omega
      rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by norm_num,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by norm_num : 2 ^ 64 - 1 < 2 ^ 64),
          hn1_sub, Nat.shiftLeft_eq]
      omega
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval, hdropn]; rfl
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval, BinOp.eval, ha1]
    · rw [hr0 .x10 (by decide), ha0]
    · intro i hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i hi
    · intro i hi1 hi2; omega
  obtain ⟨w, hstL, hwpc, ⟨_, hw6, _, _, _, hwhigh⟩, hrL, hwL, hmL⟩ :=
    dm_loop hcode D n hD0 hD hn ls hlen hok n hn1 le_rfl u hupc hinv
  have hsubF : CodeAt image (base + 64#64) dmBlkFin := CodeAt.sub hcode 16 1 (by decide)
  have hstF := symRun_reloc dmSymFin dmIndepFin hsubF w hwpc trivial
  set w2 := dmSymFin.res.st.toState w (dmSymFin.res.pc.eval w + (base + 64#64 - 0x1000#64)) with hw2
  have hrF : RegsPreserved [.x10] w w2 := SymState.regsPreserved dmPresFin w _
  have hw2pc : w2.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hw2, SymState.toState_pc, dmSymFin.res, E.eval]; exact bv_reloc_pc base 64#64 4#64
  have hret := Steps.of_ret hcode 17 rfl w2 hw2pc
  have hregs : RegsPreserved divModLimbsClob s w2 :=
    ((hr0.trans hrL (by decide) (by decide)).trans hrF (fun _ h => h) (by decide))
  refine ⟨_, Steps.of_eq (((hst0.trans hstL).trans hstF).trans hret) (by change 7 + 9 * n + 1 + 1 = 9 * n + 9; ring) (by change 7 + 15 * n + 1 + 1 = 15 * n + 9; ring), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w2.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro i hi
    have : (w2.setPC (w2.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC, hw2, SymState.memEq_of_nil dmMemFin w _]
    rw [this, hwhigh i (Nat.zero_le _) hi]; simp
  · rw [MachineState.getReg_setPC]
    simp only [hw2, SymState.toState_getReg, dmSymFin.res, RegFile.get, E.eval, hw6]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro i hi1 hi2
    have h1 : (w2.setPC (w2.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC, hw2, SymState.memEq_of_nil dmMemFin w _]
    have h2 : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
    rw [h1, hwL i hi1 hi2, h2]
  · intro wa hwa
    rw [MachineState.getMem_setPC, hw2, SymState.memEq_of_nil dmMemFin w _, hmL wa hwa, hm0]

/-! ### 2b. `check_zero_limbs` (`11` insns, verify) -/

def czlCodeLit : List (BitVec 32) := [0x00251293#32, 0x00005337#32, 0x80030313#32, 0x006282b3#32,
  0x00000513#32, 0x0002e383#32, 0x00756533#32, 0x00428293#32, 0xfff58593#32, 0xfe0598e3#32,
  0x00008067#32]

set_option maxRecDepth 100000 in
theorem checkZeroLimbsCode_eq : checkZeroLimbsCode = czlCodeLit := rfl

private def czlBlkInit : List (BitVec 32) := (czlCodeLit.drop 0).take 5
private def czlBlkNext : List (BitVec 32) := (czlCodeLit.drop 6).take 4
shrincs_block czlSymInit := symRun {} czlBlkInit 0x1000#64 8
shrincs_block czlSymNext := symRun {} czlBlkNext 0x1000#64 6
private theorem czlIndepInit : allPcIndep czlBlkInit = true := rfl
private theorem czlIndepNext : allPcIndep czlBlkNext = true := rfl

/-- Registers clobbered by `check_zero_limbs` (`t0..t2`, `a0`, `a1`). -/
def checkZeroLimbsClob : List Reg := [.x5, .x6, .x7, .x10, .x11]
private theorem czlPresInit : regFilePreserved [.x5, .x6, .x10] czlSymInit.res.st.regs = true := rfl
private theorem czlPresNext : regFilePreserved [.x5, .x10, .x11] czlSymNext.res.st.regs = true := rfl
private theorem czlMemInit : czlSymInit.res.st.mem = [] := rfl
private theorem czlMemNext : czlSymNext.res.st.mem = [] := rfl

private theorem decode_lwu_x7_x5 : decodeInstruction 0x0002e383#32 = some (.base (.LWU .x7 .x5 0#12)) := rfl

private theorem bv_or_eq_zero_iff (a b : Word) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i
      have hi := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simp [hi.1]
    · apply BitVec.eq_of_getLsbD_eq; intro i
      have hi := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simp [hi.2]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem zeroExtend32_eq_zero_iff (x : BitVec 32) : x.zeroExtend 64 = 0#64 ↔ x = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    change (BitVec.setWidth 64 x).toNat = 0 at this
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))] at this
    exact this
  · rintro rfl; rfl

/-- Loop invariant of `czl_loop` (`base + 20`) starting at index `idx` with `rem` limbs left. -/
def CzlInv (s0 : MachineState) (lo idx rem : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = limbA idx ∧
  u.getReg .x11 = BitVec.ofNat 64 rem ∧
  (u.getReg .x10 = 0#64 ↔ ∀ i, lo ≤ i → i < idx → s0.getWord32 (limbA i) = 0#32) ∧
  (∀ a, u.getMem a = s0.getMem a)

private theorem czl_iter {image : Image} {base : Word} (hcode : CodeAt image base czlCodeLit)
    (s0 : MachineState) (lo idx rem : Nat) (hlo : lo ≤ idx) (hrem1 : 1 ≤ rem) (hb : idx + rem ≤ 64)
    (u : MachineState) (hpc : u.pc = base + 20#64) (hinv : CzlInv s0 lo idx rem u) :
    ∃ w : MachineState, Steps image u 5 5 w ∧
      w.pc = (if rem - 1 = 0 then base + 40#64 else base + 20#64) ∧
      CzlInv s0 lo (idx + 1) (rem - 1) w ∧
      RegsPreserved [.x5, .x7, .x10, .x11] u w := by
  obtain ⟨h5, h11, h10, hmem⟩ := hinv
  have hlwu_code : czlCodeLit[5]? = some 0x0002e383#32 := rfl
  have hf1 : fetch image u = some (.base (.LWU .x7 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 5 _ hlwu_code u (by rw [hpc]), decode_lwu_x7_x5]
  have hse0 : signExtend12 0#12 = 0#64 := rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [h5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x7 ((u.getWord32 (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hr1 : RegsPreserved [.x7] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1 : ∀ a, u1.getMem a = s0.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem]
  have hu1_7 : u1.getReg .x7 = (s0.getWord32 (limbA idx)).zeroExtend 64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h5, hse0, BitVec.add_zero]
    unfold MachineState.getWord32; rw [hmem]
  have hu1_5 : u1.getReg .x5 = limbA idx := by rw [hr1 .x5 (by decide), h5]
  have hu1_10 : u1.getReg .x10 = u.getReg .x10 := hr1 .x10 (by decide)
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 rem := by rw [hr1 .x11 (by decide), h11]
  have hu1pc : u1.pc = base + 24#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hsubN : CodeAt image (base + 24#64) czlBlkNext := CodeAt.sub hcode 6 4 (by decide)
  have hst2 := symRun_reloc czlSymNext czlIndepNext hsubN u1 hu1pc trivial
  set w := czlSymNext.res.st.toState u1 (czlSymNext.res.pc.eval u1 + (base + 24#64 - 0x1000#64)) with hw
  have hr2 : RegsPreserved [.x5, .x10, .x11] u1 w := SymState.regsPreserved czlPresNext u1 _
  have hm2 : ∀ a, w.getMem a = s0.getMem a := fun a => (SymState.memEq_of_nil czlMemNext u1 _ a).trans (hm1 a)
  have hrem1bv : BitVec.ofNat 64 rem + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem - 1) := by
    rw [show rem = (rem - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega)]; simp
  have hw5 : w.getReg .x5 = limbA (idx + 1) := by
    simp only [hw, SymState.toState_getReg, czlSymNext.res, RegFile.get, E.eval, BinOp.eval, hu1_5]
    unfold limbA; rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 1
  have hw11 : w.getReg .x11 = BitVec.ofNat 64 (rem - 1) := by
    simp only [hw, SymState.toState_getReg, czlSymNext.res, RegFile.get, E.eval, BinOp.eval, hu1_11, hrem1bv]
  have hw10 : w.getReg .x10 = u.getReg .x10 ||| (s0.getWord32 (limbA idx)).zeroExtend 64 := by
    simp only [hw, SymState.toState_getReg, czlSymNext.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hu1_7]
  have hw10_iff : w.getReg .x10 = 0#64 ↔ ∀ i, lo ≤ i → i < idx + 1 → s0.getWord32 (limbA i) = 0#32 := by
    rw [hw10, bv_or_eq_zero_iff, h10, zeroExtend32_eq_zero_iff]
    constructor
    · rintro ⟨hprev, hcur⟩ i hi1 hi2
      by_cases hi : i < idx
      · exact hprev i hi1 hi
      · rw [show i = idx by omega]; exact hcur
    · intro hall
      exact ⟨fun i hi1 hi2 => hall i hi1 (by omega), hall idx hlo (by omega)⟩
  have hwpc : w.pc = (if rem - 1 = 0 then base + 40#64 else base + 20#64) := by
    simp only [hw, SymState.toState_pc, czlSymNext.res, E.eval, CmpOp.eval, BinOp.eval, hu1_11, hrem1bv]
    by_cases h0 : rem - 1 = 0
    · rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_pos rfl]
      exact bv_reloc_pc base 24#64 16#64
    · have hne : BitVec.ofNat 64 (rem - 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 24#64 0xfffffffffffffffc#64
  refine ⟨w, Steps.of_eq (hst1.trans hst2) rfl rfl, hwpc, ⟨hw5, hw11, hw10_iff, hm2⟩,
    hr1.trans hr2 (by decide) (by decide)⟩

private theorem czl_loop {image : Image} {base : Word} (hcode : CodeAt image base czlCodeLit)
    (s0 : MachineState) (lo : Nat) :
    ∀ rem idx, lo ≤ idx → 1 ≤ rem → idx + rem ≤ 64 →
      ∀ u : MachineState, u.pc = base + 20#64 → CzlInv s0 lo idx rem u →
        ∃ w : MachineState, Steps image u (5 * rem) (5 * rem) w ∧ w.pc = base + 40#64 ∧
          CzlInv s0 lo (idx + rem) 0 w ∧ RegsPreserved [.x5, .x7, .x10, .x11] u w := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro idx hlo _ hb u hpc hinv
    obtain ⟨w1, hst1, hpc1, hinv1, hr1⟩ := czl_iter hcode s0 lo idx (rem + 1) hlo (by omega) hb u hpc hinv
    simp only [Nat.add_sub_cancel] at hpc1 hinv1
    by_cases h0 : rem = 0
    · subst h0
      exact ⟨w1, Steps.of_eq hst1 (by omega) (by omega), by simpa using hpc1, by simpa using hinv1, hr1⟩
    · rw [if_neg h0] at hpc1
      obtain ⟨w2, hst2, hpc2, hinv2, hr2⟩ := ih (idx + 1) (by omega) (by omega) (by omega) w1 hpc1 hinv1
      rw [show idx + 1 + rem = idx + (rem + 1) by omega] at hinv2
      exact ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, hinv2,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

/-- **`check_zero_limbs` spec**: returns `a0 = 0` iff `LIMBS[lo..lo+count-1]` are all zero
    (`5 * count + 6` steps/cycles, read-only). -/
theorem checkZeroLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base checkZeroLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (lo count : Nat) (hc1 : 1 ≤ count) (hb : lo + count ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 lo) (ha1 : s.getReg .x11 = BitVec.ofNat 64 count) :
    ∃ t : MachineState, Steps image s (5 * count + 6) (5 * count + 6) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (t.getReg .x10 = 0#64 ↔ ∀ i, lo ≤ i → i < lo + count → s.getWord32 (limbA i) = 0#32) ∧
      RegsPreserved checkZeroLimbsClob s t ∧
      (∀ wa : Word, t.getMem wa = s.getMem wa) := by
  rw [checkZeroLimbsCode_eq] at hcode
  have hsub0 : CodeAt image base czlBlkInit := by
    have := CodeAt.sub hcode 0 5 (by decide); simpa [czlBlkInit] using this
  have hst0 := symRun_reloc czlSymInit czlIndepInit hsub0 s hpc trivial
  set u := czlSymInit.res.st.toState s (czlSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x6, .x10] s u := SymState.regsPreserved czlPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil czlMemInit s _
  have hupc : u.pc = base + 20#64 := by
    simp only [hu, SymState.toState_pc, czlSymInit.res, E.eval]; exact bv_reloc_pc0 base 20#64
  have hsh2 : (2#64 : Word).toNat % 64 = 2 := rfl
  have hinv : CzlInv s lo lo count u := by
    refine ⟨?_, ?_, ?_, hm0⟩
    · simp only [hu, SymState.toState_getReg, czlSymInit.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, limbA_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64)]; omega
    · rw [hr0 .x11 (by decide), ha1]
    · simp only [hu, SymState.toState_getReg, czlSymInit.res, RegFile.get, E.eval]
      exact ⟨fun _ _ h1 h2 => by omega, fun _ => trivial⟩
  obtain ⟨w, hstL, hwpc, ⟨_, _, hw10, hwm⟩, hrL⟩ := czl_loop hcode s lo count lo le_rfl hc1 hb u hupc hinv
  have hret := Steps.of_ret hcode 10 rfl w (by simpa using hwpc)
  have hregs : RegsPreserved checkZeroLimbsClob s w := hr0.trans hrL (by decide) (by decide)
  refine ⟨_, Steps.of_eq ((hst0.trans hstL).trans hret) (by change 5 + 5 * count + 1 = 5 * count + 6; ring) (by change 5 + 5 * count + 1 = 5 * count + 6; ring), ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hw10
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro wa; rw [MachineState.getMem_setPC]; exact hwm wa

/-! ### 2c. `unpack_66_5_stage` (`21` insns, verify) -/

def u66CodeLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x01213423#32, 0x00050913#32,
  0x4aa51537#32, 0x42050513#32, 0xf75ff0ef#32, 0x04200293#32, 0x00500393#32, 0x02557333#32,
  0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32,
  0xfc0918e3#32, 0x00013083#32, 0x00813903#32, 0x01010113#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem unpack665StageCode_eq : unpack665StageCode = u66CodeLit := rfl

private def u66BlkPro : List (BitVec 32) := (u66CodeLit.drop 0).take 4
private def u66BlkDivArg : List (BitVec 32) := (u66CodeLit.drop 4).take 2
private def u66BlkSpInit : List (BitVec 32) := (u66CodeLit.drop 7).take 2
private def u66BlkSpRem : List (BitVec 32) := (u66CodeLit.drop 9).take 1
private def u66BlkSpNext : List (BitVec 32) := (u66CodeLit.drop 11).take 4
private def u66BlkChNext : List (BitVec 32) := (u66CodeLit.drop 15).take 2
private def u66BlkEpi : List (BitVec 32) := (u66CodeLit.drop 17).take 3

shrincs_block u66SymPro := symRun {} u66BlkPro 0x1000#64 6
shrincs_block u66SymDivArg := symRun {} u66BlkDivArg 0x1000#64 4
shrincs_block u66SymSpInit := symRun {} u66BlkSpInit 0x1000#64 4
shrincs_block u66SymSpRem := symRun {} u66BlkSpRem 0x1000#64 4
shrincs_block u66SymSpNext := symRun {} u66BlkSpNext 0x1000#64 6
shrincs_block u66SymChNext := symRun {} u66BlkChNext 0x1000#64 4
shrincs_block u66SymEpi := symRun {} u66BlkEpi 0x1000#64 6

private theorem u66IndepPro : allPcIndep u66BlkPro = true := rfl
private theorem u66IndepDivArg : allPcIndep u66BlkDivArg = true := rfl
private theorem u66IndepSpInit : allPcIndep u66BlkSpInit = true := rfl
private theorem u66IndepSpRem : allPcIndep u66BlkSpRem = true := rfl
private theorem u66IndepSpNext : allPcIndep u66BlkSpNext = true := rfl
private theorem u66IndepChNext : allPcIndep u66BlkChNext = true := rfl
private theorem u66IndepEpi : allPcIndep u66BlkEpi = true := rfl

/-- Registers clobbered by `unpack_66_5_stage` (`t0..t4`, `s1`, `a0`). Note `ra`, `sp`, `s2`, `a1` are preserved! -/
def unpack665StageClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x28, .x29]
private theorem u66PresPro : regFilePreserved [.x2, .x18] u66SymPro.res.st.regs = true := rfl
private theorem u66PresDivArg : regFilePreserved [.x10] u66SymDivArg.res.st.regs = true := rfl
private theorem u66PresSpInit : regFilePreserved [.x5, .x7] u66SymSpInit.res.st.regs = true := rfl
private theorem u66PresSpRem : regFilePreserved [.x6] u66SymSpRem.res.st.regs = true := rfl
private theorem u66PresSpNext : regFilePreserved [.x7, .x9, .x10] u66SymSpNext.res.st.regs = true := rfl
private theorem u66PresChNext : regFilePreserved [.x18] u66SymChNext.res.st.regs = true := rfl
private theorem u66PresEpi : regFilePreserved [.x1, .x2, .x18] u66SymEpi.res.st.regs = true := rfl
private theorem u66MemDivArg : u66SymDivArg.res.st.mem = [] := rfl
private theorem u66MemSpInit : u66SymSpInit.res.st.mem = [] := rfl
private theorem u66MemSpRem : u66SymSpRem.res.st.mem = [] := rfl
private theorem u66MemSpNext : u66SymSpNext.res.st.mem = [] := rfl
private theorem u66MemChNext : u66SymChNext.res.st.mem = [] := rfl
private theorem u66MemEpi : u66SymEpi.res.st.mem = [] := rfl

private theorem decode_sb_x9_x6 : decodeInstruction 0x00648023#32 = some (.base (.SB .x9 .x6 0#12)) := rfl
private theorem getByte_setPC' (s : MachineState) (pc a : Word) : (s.setPC pc).getByte a = s.getByte a := rfl
private theorem decode_jal_u66_dm :
    decodeInstruction 0xf75ff0ef#32 = some (.base (.JAL .x1 0x1fff74#21)) := rfl

private theorem u66_sp_iter (ptr : Nat) (hptr_lo : 0x4900 ≤ ptr) (hptr_hi : ptr + 5 ≤ 0x49c0)
    (rem : Nat) (hrem : rem < 66 ^ 5) (m : Nat) (hm : m < 5)
    (u : MachineState) (hpc : u.pc = AutoLayout.VR_PC_unpack_66_5_stage + 36#64)
    (hx5 : u.getReg .x5 = 66#64)
    (hx7 : u.getReg .x7 = BitVec.ofNat 64 (5 - m))
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (ptr + m))
    (hx10 : u.getReg .x10 = BitVec.ofNat 64 (rem / 66 ^ m)) :
    ∃ w : MachineState, Steps verifyImage u 6 12 w ∧
      w.pc = (if m + 1 = 5 then AutoLayout.VR_PC_unpack_66_5_stage + 60#64
              else AutoLayout.VR_PC_unpack_66_5_stage + 36#64) ∧
      w.getReg .x5 = 66#64 ∧
      w.getReg .x7 = BitVec.ofNat 64 (5 - (m + 1)) ∧
      w.getReg .x9 = BitVec.ofNat 64 (ptr + (m + 1)) ∧
      w.getReg .x10 = BitVec.ofNat 64 (rem / 66 ^ (m + 1)) ∧
      (w.getByte (BitVec.ofNat 64 (ptr + m))).toNat = (rem / 66 ^ m) % 66 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (ptr + m) → w.getByte a = u.getByte a) ∧
      (∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa) ∧
      RegsPreserved [.x6, .x7, .x9, .x10] u w := by
  have hcode : CodeAt verifyImage AutoLayout.VR_PC_unpack_66_5_stage u66CodeLit := by
    rw [← unpack665StageCode_eq]; exact codeAt_unpack665Stage_verify
  have hq_lt : rem / 66 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hrem (by decide))
  -- [9] remu t1, a0, t0
  have hsubR : CodeAt verifyImage (AutoLayout.VR_PC_unpack_66_5_stage + 36#64) u66BlkSpRem :=
    CodeAt.sub hcode 9 1 (by decide)
  have hst1 := symRun_reloc u66SymSpRem u66IndepSpRem hsubR u hpc trivial
  set u1 := u66SymSpRem.res.st.toState u (u66SymSpRem.res.pc.eval u + (AutoLayout.VR_PC_unpack_66_5_stage + 36#64 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x6] u u1 := SymState.regsPreserved u66PresSpRem u _
  have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil u66MemSpRem u _
  have hu1pc : u1.pc = AutoLayout.VR_PC_unpack_66_5_stage + 40#64 := by
    simp only [hu1, SymState.toState_pc, u66SymSpRem.res, E.eval]
    exact bv_reloc_pc AutoLayout.VR_PC_unpack_66_5_stage 36#64 4#64
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 ((rem / 66 ^ m) % 66) := by
    simp only [hu1, SymState.toState_getReg, u66SymSpRem.res, RegFile.get, E.eval, BinOp.eval, hx10, hx5]
    exact rv64_remu_ofNat' _ 66 hq_lt (by decide) (by decide)
  have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 (ptr + m) := by rw [hr1 .x9 (by decide), hx9]
  -- [10] sb t1, 0(s1)
  have hsb_code : u66CodeLit[10]? = some 0x00648023#32 := rfl
  have hf2 : fetch verifyImage u1 = some (.base (.SB .x9 .x6 0#12)) := by
    rw [CodeAt.fetch_at hcode 10 _ hsb_code u1 (by rw [hu1pc]), decode_sb_x9_x6]
  have hse0 : signExtend12 0#12 = 0#64 := rfl
  have haddr_nat : (BitVec.ofNat 64 (ptr + m)).toNat = ptr + m := bv_ofNat_toNat_of_lt (by omega)
  have hv2 : accessValid (u1.getReg .x9 + signExtend12 0#12) 1 = true := by
    rw [hu1_9, hse0, BitVec.add_zero]
    exact accessValid_of_nat _ 1 (by rw [haddr_nat]; unfold MEMORY_BYTES; omega) (by omega)
  have hst2 := Steps.of_sb hf2 hv2
  set u2 := (u1.setByte (u1.getReg .x9 + signExtend12 0#12) ((u1.getReg .x6).truncate 8)).setPC (u1.pc + 4#64) with hu2
  have hr2 : RegsPreserved [] u1 u2 := fun r _ => by rw [hu2, MachineState.getReg_setPC]; rfl
  have hu2pc : u2.pc = AutoLayout.VR_PC_unpack_66_5_stage + 44#64 := by
    change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  -- [11..14] divu a0, a0, t0; addi s1, s1, 1; addi t2, t2, -1; bne t2, zero, u66_sp
  have hsubN : CodeAt verifyImage (AutoLayout.VR_PC_unpack_66_5_stage + 44#64) u66BlkSpNext :=
    CodeAt.sub hcode 11 4 (by decide)
  have hst3 := symRun_reloc u66SymSpNext u66IndepSpNext hsubN u2 hu2pc trivial
  set w := u66SymSpNext.res.st.toState u2 (u66SymSpNext.res.pc.eval u2 + (AutoLayout.VR_PC_unpack_66_5_stage + 44#64 - 0x1000#64)) with hw
  have hr3 : RegsPreserved [.x7, .x9, .x10] u2 w := SymState.regsPreserved u66PresSpNext u2 _
  have hm3 : ∀ a, w.getMem a = u2.getMem a := SymState.memEq_of_nil u66MemSpNext u2 _
  have hu2_5 : u2.getReg .x5 = 66#64 := by rw [hr2 .x5 (by simp), hr1 .x5 (by decide), hx5]
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (5 - m) := by rw [hr2 .x7 (by simp), hr1 .x7 (by decide), hx7]
  have hu2_9 : u2.getReg .x9 = BitVec.ofNat 64 (ptr + m) := by rw [hr2 .x9 (by simp), hu1_9]
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 (rem / 66 ^ m) := by rw [hr2 .x10 (by simp), hr1 .x10 (by decide), hx10]
  have hsub7 : BitVec.ofNat 64 (5 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (5 - (m + 1)) := by
    rw [show 5 - m = (5 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hw5 : w.getReg .x5 = 66#64 := by rw [hr3 .x5 (by decide), hu2_5]
  have hw7 : w.getReg .x7 = BitVec.ofNat 64 (5 - (m + 1)) := by
    simp only [hw, SymState.toState_getReg, u66SymSpNext.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hsub7]
  have hw9 : w.getReg .x9 = BitVec.ofNat 64 (ptr + (m + 1)) := by
    simp only [hw, SymState.toState_getReg, u66SymSpNext.res, RegFile.get, E.eval, BinOp.eval, hu2_9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hw10 : w.getReg .x10 = BitVec.ofNat 64 (rem / 66 ^ (m + 1)) := by
    simp only [hw, SymState.toState_getReg, u66SymSpNext.res, RegFile.get, E.eval, BinOp.eval, hu2_10, hu2_5]
    rw [rv64_divu_ofNat' _ 66 hq_lt (by decide) (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
  have hwpc : w.pc = (if m + 1 = 5 then AutoLayout.VR_PC_unpack_66_5_stage + 60#64
                      else AutoLayout.VR_PC_unpack_66_5_stage + 36#64) := by
    simp only [hw, SymState.toState_pc, u66SymSpNext.res, E.eval, CmpOp.eval, BinOp.eval, hu2_7, hsub7]
    by_cases h5 : m + 1 = 5
    · rw [show 5 - (m + 1) = 0 by omega, if_pos h5]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc AutoLayout.VR_PC_unpack_66_5_stage 44#64 16#64
    · have hne : BitVec.ofNat 64 (5 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h5]
      have hback : (0x0ff8#64 : Word) + (AutoLayout.VR_PC_unpack_66_5_stage + 44#64 - 0x1000#64) =
          AutoLayout.VR_PC_unpack_66_5_stage + 36#64 := by decide
      exact hback
  have hbyte_eq : (w.getByte (BitVec.ofNat 64 (ptr + m))).toNat = (rem / 66 ^ m) % 66 := by
    have h1 : w.getByte (BitVec.ofNat 64 (ptr + m)) = u2.getByte (BitVec.ofNat 64 (ptr + m)) := by
      unfold MachineState.getByte; rw [hm3]
    rw [h1, hu2, getByte_setPC', hu1_9, hse0, BitVec.add_zero, getByte_setByte_eq, hu1_6,
        BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hbyte_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (ptr + m) → w.getByte a = u.getByte a := by
    intro a ha
    have h1 : w.getByte a = u2.getByte a := by unfold MachineState.getByte; rw [hm3]
    rw [h1, hu2, getByte_setPC', hu1_9, hse0, BitVec.add_zero, getByte_setByte_ne _ _ _ _ ha]
    unfold MachineState.getByte; rw [hm1]
  have hmem_fr : ∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa := by
    intro wa hwa
    rw [hm3, hu2, MachineState.getMem_setPC, hu1_9, hse0, BitVec.add_zero]
    have hne : wa ≠ alignToDword (BitVec.ofNat 64 (ptr + m)) := by
      intro heq; have := congrArg BitVec.toNat heq; rw [alignToDword_toNat, haddr_nat] at this; omega
    rw [getMem_setByte_ne _ _ _ _ hne, hm1]
  exact ⟨w, Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, hwpc, hw5, hw7, hw9, hw10, hbyte_eq,
    hbyte_ne, hmem_fr, (hr1.trans hr2 (by decide) (by simp)).trans hr3 (fun _ h => h) (by decide)⟩

private theorem u66_sp_loop (ptr : Nat) (hptr_lo : 0x4900 ≤ ptr) (hptr_hi : ptr + 5 ≤ 0x49c0)
    (rem : Nat) (hrem : rem < 66 ^ 5)
    (u : MachineState) (hpc : u.pc = AutoLayout.VR_PC_unpack_66_5_stage + 36#64)
    (hx5 : u.getReg .x5 = 66#64) (hx7 : u.getReg .x7 = 5#64)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 ptr) (hx10 : u.getReg .x10 = BitVec.ofNat 64 rem) :
    ∃ w : MachineState, Steps verifyImage u 30 60 w ∧
      w.pc = AutoLayout.VR_PC_unpack_66_5_stage + 60#64 ∧
      w.getReg .x9 = BitVec.ofNat 64 (ptr + 5) ∧
      (∀ j < 5, (w.getByte (BitVec.ofNat 64 (ptr + j))).toNat = (rem / 66 ^ j) % 66) ∧
      (∀ a : Word, (∀ j < 5, a ≠ BitVec.ofNat 64 (ptr + j)) → w.getByte a = u.getByte a) ∧
      (∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa) ∧
      RegsPreserved [.x6, .x7, .x9, .x10] u w := by
  have go : ∀ k ≤ 5, ∀ u0 : MachineState,
      u0.pc = AutoLayout.VR_PC_unpack_66_5_stage + 36#64 →
      u0.getReg .x5 = 66#64 →
      u0.getReg .x7 = BitVec.ofNat 64 (5 - k) →
      u0.getReg .x9 = BitVec.ofNat 64 (ptr + k) →
      u0.getReg .x10 = BitVec.ofNat 64 (rem / 66 ^ k) →
      (∀ j < k, (u0.getByte (BitVec.ofNat 64 (ptr + j))).toNat = (rem / 66 ^ j) % 66) →
      (∀ a : Word, (∀ j < k, a ≠ BitVec.ofNat 64 (ptr + j)) → u0.getByte a = u.getByte a) →
      (∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → u0.getMem wa = u.getMem wa) →
      RegsPreserved [.x6, .x7, .x9, .x10] u u0 →
      k < 5 →
      ∃ w : MachineState, Steps verifyImage u0 (6 * (5 - k)) (12 * (5 - k)) w ∧
        w.pc = AutoLayout.VR_PC_unpack_66_5_stage + 60#64 ∧
        w.getReg .x9 = BitVec.ofNat 64 (ptr + 5) ∧
        (∀ j < 5, (w.getByte (BitVec.ofNat 64 (ptr + j))).toNat = (rem / 66 ^ j) % 66) ∧
        (∀ a : Word, (∀ j < 5, a ≠ BitVec.ofNat 64 (ptr + j)) → w.getByte a = u.getByte a) ∧
        (∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa) ∧
        RegsPreserved [.x6, .x7, .x9, .x10] u w := by
    have step : ∀ r, ∀ k, k + r = 5 → 1 ≤ r → ∀ u0 : MachineState,
        u0.pc = AutoLayout.VR_PC_unpack_66_5_stage + 36#64 →
        u0.getReg .x5 = 66#64 →
        u0.getReg .x7 = BitVec.ofNat 64 (5 - k) →
        u0.getReg .x9 = BitVec.ofNat 64 (ptr + k) →
        u0.getReg .x10 = BitVec.ofNat 64 (rem / 66 ^ k) →
        (∀ j < k, (u0.getByte (BitVec.ofNat 64 (ptr + j))).toNat = (rem / 66 ^ j) % 66) →
        (∀ a : Word, (∀ j < k, a ≠ BitVec.ofNat 64 (ptr + j)) → u0.getByte a = u.getByte a) →
        (∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → u0.getMem wa = u.getMem wa) →
        RegsPreserved [.x6, .x7, .x9, .x10] u u0 →
        ∃ w : MachineState, Steps verifyImage u0 (6 * r) (12 * r) w ∧
          w.pc = AutoLayout.VR_PC_unpack_66_5_stage + 60#64 ∧
          w.getReg .x9 = BitVec.ofNat 64 (ptr + 5) ∧
          (∀ j < 5, (w.getByte (BitVec.ofNat 64 (ptr + j))).toNat = (rem / 66 ^ j) % 66) ∧
          (∀ a : Word, (∀ j < 5, a ≠ BitVec.ofNat 64 (ptr + j)) → w.getByte a = u.getByte a) ∧
          (∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa) ∧
          RegsPreserved [.x6, .x7, .x9, .x10] u w := by
      intro r
      induction r with
      | zero => intro _ _ h; omega
      | succ r ih =>
        intro k hkr _ u0 hpc0 h5 h7 h9 h10 hbd hne hfr hrg
        obtain ⟨u1, hst1, hpc1, h5', h7', h9', h10', hb1, hne1, hfr1, hrg1⟩ :=
          u66_sp_iter ptr hptr_lo hptr_hi rem hrem k (by omega) u0 hpc0 h5 h7 h9 h10
        have hbd1 : ∀ j < k + 1, (u1.getByte (BitVec.ofNat 64 (ptr + j))).toNat = (rem / 66 ^ j) % 66 := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk; exact hb1
          · rw [hne1 _ (by intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
            exact hbd j (by omega)
        have hne1' : ∀ a : Word, (∀ j < k + 1, a ≠ BitVec.ofNat 64 (ptr + j)) → u1.getByte a = u.getByte a :=
          fun a ha => (hne1 a (ha k (by omega))).trans (hne a fun j hj => ha j (by omega))
        have hfr1' : ∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → u1.getMem wa = u.getMem wa :=
          fun wa hwa => (hfr1 wa hwa).trans (hfr wa hwa)
        have hrg1' : RegsPreserved [.x6, .x7, .x9, .x10] u u1 := hrg.trans hrg1 (fun _ h => h) (fun _ h => h)
        by_cases hr0 : r = 0
        · subst hr0
          have hk4 : k + 1 = 5 := by omega
          rw [if_pos hk4] at hpc1; rw [hk4] at h9' hbd1 hne1'
          exact ⟨u1, Steps.of_eq hst1 (by omega) (by omega), hpc1, h9', hbd1, hne1', hfr1', hrg1'⟩
        · rw [if_neg (by omega)] at hpc1
          obtain ⟨w, hst2, hpc2, h9w, hbdw, hnew, hfrw, hrgw⟩ :=
            ih (k + 1) (by omega) (by omega) u1 hpc1 h5' h7' h9' h10' hbd1 hne1' hfr1' hrg1'
          exact ⟨w, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, h9w, hbdw, hnew, hfrw, hrgw⟩
    intro k hk u0 hpc0 h5 h7 h9 h10 hbd hne hfr hrg hk5
    exact step (5 - k) k (by omega) (by omega) u0 hpc0 h5 h7 h9 h10 hbd hne hfr hrg
  exact go 0 (by omega) u hpc hx5 hx7 (by simpa using hx9) (by simpa using hx10)
    (fun _ hj => by omega) (fun _ _ => rfl) (fun _ _ => rfl) (RegsPreserved.refl _ _) (by omega)

/-- Single chunk iteration of `u66_ch` (`base + 16`). -/
private theorem u66_ch_iter (n_limbs ptr : Nat) (hn1 : 1 ≤ n_limbs) (hn : n_limbs ≤ 64)
    (hptr_lo : 0x4900 ≤ ptr) (hptr_hi : ptr + 5 ≤ 0x49c0)
    (rem_chunks : Nat) (hrc1 : 1 ≤ rem_chunks) (hrc : rem_chunks < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = n_limbs) (hok : FracCodec.LimbsOK ls)
    (u : MachineState) (hpc : u.pc = AutoLayout.VR_PC_unpack_66_5_stage + 16#64)
    (hlimbs : LimbsAtN u n_limbs ls)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 ptr)
    (hx11 : u.getReg .x11 = BitVec.ofNat 64 n_limbs)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 rem_chunks) :
    ∃ w : MachineState, Steps verifyImage u (9 * n_limbs + 46) (15 * n_limbs + 76) w ∧
      w.pc = (if rem_chunks - 1 = 0 then AutoLayout.VR_PC_unpack_66_5_stage + 68#64
              else AutoLayout.VR_PC_unpack_66_5_stage + 16#64) ∧
      LimbsAtN w n_limbs (FracCodec.divModLimbs32 (66 ^ 5) ls).1 ∧
      w.getReg .x9 = BitVec.ofNat 64 (ptr + 5) ∧
      w.getReg .x11 = BitVec.ofNat 64 n_limbs ∧
      w.getReg .x18 = BitVec.ofNat 64 (rem_chunks - 1) ∧
      (∀ j < 5, (w.getByte (BitVec.ofNat 64 (ptr + j))).toNat =
        ((FracCodec.ofLimbs ls % 66 ^ 5) / 66 ^ j) % 66) ∧
      (∀ a : Word, (0x4900 ≤ a.toNat ∧ a.toNat < 0x49c0) →
        (∀ j < 5, a ≠ BitVec.ofNat 64 (ptr + j)) → w.getByte a = u.getByte a) ∧
      (∀ i, n_limbs ≤ i → i < 64 → w.getWord32 (limbA i) = u.getWord32 (limbA i)) ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29] u w := by
  have hcode : CodeAt verifyImage AutoLayout.VR_PC_unpack_66_5_stage u66CodeLit := by
    rw [← unpack665StageCode_eq]; exact codeAt_unpack665Stage_verify
  -- [4..5] lui/addi a0 = 66^5 = 1252332576
  have hsubA : CodeAt verifyImage (AutoLayout.VR_PC_unpack_66_5_stage + 16#64) u66BlkDivArg :=
    CodeAt.sub hcode 4 2 (by decide)
  have hst1 := symRun_reloc u66SymDivArg u66IndepDivArg hsubA u hpc trivial
  set u1 := u66SymDivArg.res.st.toState u (u66SymDivArg.res.pc.eval u + (AutoLayout.VR_PC_unpack_66_5_stage + 16#64 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u u1 := SymState.regsPreserved u66PresDivArg u _
  have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil u66MemDivArg u _
  have hu1pc : u1.pc = AutoLayout.VR_PC_unpack_66_5_stage + 24#64 := by
    simp only [hu1, SymState.toState_pc, u66SymDivArg.res, E.eval]
    exact bv_reloc_pc AutoLayout.VR_PC_unpack_66_5_stage 16#64 8#64
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (66 ^ 5) := by
    simp only [hu1, SymState.toState_getReg, u66SymDivArg.res, RegFile.get, E.eval, BinOp.eval]; decide
  -- [6] jal ra, divmod_limbs
  have hjal_code : u66CodeLit[6]? = some 0xf75ff0ef#32 := rfl
  have hf2 : fetch verifyImage u1 = some (.base (.JAL .x1 0x1fff74#21)) := by
    rw [CodeAt.fetch_at hcode 6 _ hjal_code u1 (by rw [hu1pc]), decode_jal_u66_dm]
  have hst2 := Steps.of_jal_ra hf2
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff74#21) with hu2
  have hr2 : RegsPreserved [.x1] u1 u2 :=
    (setReg_regsPreserved (by decide) u1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hm1]
  have hu2pc : u2.pc = AutoLayout.VR_PC_divmod_limbs := by
    change u1.pc + signExtend21 0x1fff74#21 = _; rw [hu1pc]; decide
  have hu2_ra : u2.getReg .x1 &&& ~~~1#64 = AutoLayout.VR_PC_unpack_66_5_stage + 28#64 := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
  -- divmod_limbs(66^5, n_limbs)
  obtain ⟨u3, hst3, hu3pc, hlimbs3, hu3_10, hr3, hw3, hm3⟩ :=
    divModLimbs_spec codeAt_divModLimbs_verify u2 hu2pc (66 ^ 5) n_limbs (by decide) (by decide) hn1 hn
      ls hlen hok (LimbsAtN.of_getMem hn hlimbs fun a _ _ => hm2 a)
      (by rw [hr2 .x10 (by decide), hu1_10]) (by rw [hr2 .x11 (by decide), hr1 .x11 (by decide), hx11])
  rw [hu2_ra] at hu3pc
  have hspec := FracCodec.divModLimbs32_spec (D := 66 ^ 5) (by decide) ls
  have hrem_eq : (FracCodec.divModLimbs32 (66 ^ 5) ls).2 = FracCodec.ofLimbs ls % 66 ^ 5 := hspec.2
  -- [7..8] addi t0, zero, 66; addi t2, zero, 5
  have hsubI : CodeAt verifyImage (AutoLayout.VR_PC_unpack_66_5_stage + 28#64) u66BlkSpInit :=
    CodeAt.sub hcode 7 2 (by decide)
  have hst4 := symRun_reloc u66SymSpInit u66IndepSpInit hsubI u3 hu3pc trivial
  set u4 := u66SymSpInit.res.st.toState u3 (u66SymSpInit.res.pc.eval u3 + (AutoLayout.VR_PC_unpack_66_5_stage + 28#64 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5, .x7] u3 u4 := SymState.regsPreserved u66PresSpInit u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil u66MemSpInit u3 _
  have hu4pc : u4.pc = AutoLayout.VR_PC_unpack_66_5_stage + 36#64 := by
    simp only [hu4, SymState.toState_pc, u66SymSpInit.res, E.eval]
    exact bv_reloc_pc AutoLayout.VR_PC_unpack_66_5_stage 28#64 8#64
  have hu4_5 : u4.getReg .x5 = 66#64 := by
    simp only [hu4, SymState.toState_getReg, u66SymSpInit.res, RegFile.get, E.eval]
  have hu4_7 : u4.getReg .x7 = 5#64 := by
    simp only [hu4, SymState.toState_getReg, u66SymSpInit.res, RegFile.get, E.eval]
  have hu4_9 : u4.getReg .x9 = BitVec.ofNat 64 ptr := by
    rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hx9]
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (FracCodec.ofLimbs ls % 66 ^ 5) := by
    rw [hr4 .x10 (by decide), hu3_10, hrem_eq]
  -- [9..14] u66_sp loop (5 iterations)
  obtain ⟨u5, hst5, hu5pc, hu5_9, hbd5, hne5, hfr5, hr5⟩ :=
    u66_sp_loop ptr hptr_lo hptr_hi (FracCodec.ofLimbs ls % 66 ^ 5) (Nat.mod_lt _ (by decide))
      u4 hu4pc hu4_5 hu4_7 hu4_9 hu4_10
  -- [15..16] addi s2, s2, -1; bne s2, zero, u66_ch
  have hsubC : CodeAt verifyImage (AutoLayout.VR_PC_unpack_66_5_stage + 60#64) u66BlkChNext :=
    CodeAt.sub hcode 15 2 (by decide)
  have hst6 := symRun_reloc u66SymChNext u66IndepChNext hsubC u5 hu5pc trivial
  set w := u66SymChNext.res.st.toState u5 (u66SymChNext.res.pc.eval u5 + (AutoLayout.VR_PC_unpack_66_5_stage + 60#64 - 0x1000#64)) with hw
  have hr6 : RegsPreserved [.x18] u5 w := SymState.regsPreserved u66PresChNext u5 _
  have hm6 : ∀ a, w.getMem a = u5.getMem a := SymState.memEq_of_nil u66MemChNext u5 _
  have hu5_18 : u5.getReg .x18 = BitVec.ofNat 64 rem_chunks := by
    rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide),
        hr1 .x18 (by decide), hx18]
  have hrc1bv : BitVec.ofNat 64 rem_chunks + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem_chunks - 1) := by
    rw [show rem_chunks = (rem_chunks - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega)]; simp
  have hw18 : w.getReg .x18 = BitVec.ofNat 64 (rem_chunks - 1) := by
    simp only [hw, SymState.toState_getReg, u66SymChNext.res, RegFile.get, E.eval, BinOp.eval, hu5_18, hrc1bv]
  have hwpc : w.pc = (if rem_chunks - 1 = 0 then AutoLayout.VR_PC_unpack_66_5_stage + 68#64
                      else AutoLayout.VR_PC_unpack_66_5_stage + 16#64) := by
    simp only [hw, SymState.toState_pc, u66SymChNext.res, E.eval, CmpOp.eval, BinOp.eval, hu5_18, hrc1bv]
    by_cases h0 : rem_chunks - 1 = 0
    · rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_pos rfl]
      exact bv_reloc_pc AutoLayout.VR_PC_unpack_66_5_stage 60#64 8#64
    · have hne : BitVec.ofNat 64 (rem_chunks - 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      have hback : (0x0fd4#64 : Word) + (AutoLayout.VR_PC_unpack_66_5_stage + 60#64 - 0x1000#64) =
          AutoLayout.VR_PC_unpack_66_5_stage + 16#64 := by decide
      exact hback
  have hregs_all : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29] u w := by
    have hr12 : RegsPreserved [.x1, .x10] u u2 := hr1.trans hr2 (by decide) (by decide)
    have hr13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29] u u3 := hr12.trans hr3 (by decide) (by decide)
    have hr14 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29] u u4 := hr13.trans hr4 (fun _ h => h) (by decide)
    have hr15 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x28, .x29] u u5 := hr14.trans hr5 (by decide) (by decide)
    exact hr15.trans hr6 (by decide) (by decide)
  refine ⟨w, Steps.of_eq (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6) (by change 2 + 1 + (9 * n_limbs + 9) + 2 + 30 + 2 = 9 * n_limbs + 46; ring) (by change 2 + 1 + (15 * n_limbs + 9) + 2 + 60 + 2 = 15 * n_limbs + 76; ring),
    hwpc, ?_, ?_, ?_, hw18, ?_, ?_, ?_, ?_, hregs_all⟩
  · exact LimbsAtN.of_getMem hn hlimbs3 fun a ha1 ha2 => by
      rw [hm6, hfr5 a (Or.inl (by omega)), hm4]
  · rw [hr6 .x9 (by decide), hu5_9]
  · rw [hregs_all .x11 (by decide), hx11]
  · intro j hj
    have : w.getByte (BitVec.ofNat 64 (ptr + j)) = u5.getByte (BitVec.ofNat 64 (ptr + j)) := by
      unfold MachineState.getByte; rw [hm6]
    rw [this]; exact hbd5 j hj
  · intro a ⟨ha1, ha2⟩ hne
    have h1 : w.getByte a = u5.getByte a := by unfold MachineState.getByte; rw [hm6]
    rw [h1, hne5 a hne]
    unfold MachineState.getByte
    have hal : 0x4900 ≤ (alignToDword a).toNat := by rw [alignToDword_toNat]; omega
    rw [hm4, hm3 _ (Or.inr hal), hm2]
  · intro i hi1 hi2
    have h1 : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by
      unfold MachineState.getWord32
      have hal : (alignToDword (limbA i)).toNat < 0x4900 := by
        rw [alignToDword_toNat, limbA_toNat hi2]; omega
      rw [hm6, hfr5 _ (Or.inl hal), hm4]
    have h2 : u2.getWord32 (limbA i) = u.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm2]
    rw [h1, hw3 i hi1 hi2, h2]
  · intro wa hwa
    rw [hm6, hfr5 wa (by omega), hm4, hm3 wa (by omega), hm2]

private theorem u66_ch_loop (n_limbs : Nat) (hn1 : 1 ≤ n_limbs) (hn : n_limbs ≤ 64) :
    ∀ k ptr, 1 ≤ k → k < 2 ^ 32 → 0x4900 ≤ ptr → ptr + 5 * k ≤ 0x49c0 →
      ∀ ls : List Nat, ls.length = n_limbs → FracCodec.LimbsOK ls →
      ∀ u : MachineState, u.pc = AutoLayout.VR_PC_unpack_66_5_stage + 16#64 →
      LimbsAtN u n_limbs ls →
      u.getReg .x9 = BitVec.ofNat 64 ptr →
      u.getReg .x11 = BitVec.ofNat 64 n_limbs →
      u.getReg .x18 = BitVec.ofNat 64 k →
      ∃ (w : MachineState) (ls' : List Nat),
        Steps verifyImage u (k * (9 * n_limbs + 46)) (k * (15 * n_limbs + 76)) w ∧
        w.pc = AutoLayout.VR_PC_unpack_66_5_stage + 68#64 ∧
        ls'.length = n_limbs ∧ FracCodec.LimbsOK ls' ∧
        FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls / 66 ^ (5 * k) ∧
        LimbsAtN w n_limbs ls' ∧
        w.getReg .x9 = BitVec.ofNat 64 (ptr + 5 * k) ∧
        w.getReg .x11 = BitVec.ofNat 64 n_limbs ∧
        (∀ j < 5 * k, (w.getByte (BitVec.ofNat 64 (ptr + j))).toNat =
          (FracCodec.ofLimbs ls / 66 ^ j) % 66) ∧
        (∀ a : Word, (0x4900 ≤ a.toNat ∧ a.toNat < 0x49c0) →
          (∀ j < 5 * k, a ≠ BitVec.ofNat 64 (ptr + j)) → w.getByte a = u.getByte a) ∧
        (∀ i, n_limbs ≤ i → i < 64 → w.getWord32 (limbA i) = u.getWord32 (limbA i)) ∧
        (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x49c0 ≤ wa.toNat) → w.getMem wa = u.getMem wa) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29] u w := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro ptr _ hk_lt hptr_lo hptr_hi ls hlen hok u hpc hlimbs hx9 hx11 hx18
    obtain ⟨u1, hst1, hpc1, hlimbs1, hx9_1, hx11_1, hx18_1, hbd1, hne1, hw1, hfr1, hr1⟩ :=
      u66_ch_iter n_limbs ptr hn1 hn hptr_lo (by omega) (k + 1) (by omega) hk_lt ls hlen hok
        u hpc hlimbs hx9 hx11 hx18
    set ls1 := (FracCodec.divModLimbs32 (66 ^ 5) ls).1 with hls1
    have hlen1 : ls1.length = n_limbs := by rw [hls1, FracCodec.length_divModLimbs32, hlen]
    have hok1 : FracCodec.LimbsOK ls1 := (FracCodec.divModLimbs32_ok (by decide) (by decide) hok).1
    have hval1 : FracCodec.ofLimbs ls1 = FracCodec.ofLimbs ls / 66 ^ 5 :=
      (FracCodec.divModLimbs32_spec (by decide) ls).1
    have hmod_div : ∀ j < 5, ((FracCodec.ofLimbs ls % 66 ^ 5) / 66 ^ j) % 66 = (FracCodec.ofLimbs ls / 66 ^ j) % 66 := by
      intro j hj
      have hpow : 66 ^ 5 = 66 ^ j * 66 * 66 ^ (4 - j) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      set V := FracCodec.ofLimbs ls
      have h1 : V = V % 66 ^ 5 + 66 ^ 5 * (V / 66 ^ 5) := (Nat.mod_add_div V (66 ^ 5)).symm
      have h2 : V / 66 ^ j = (V % 66 ^ 5) / 66 ^ j + 66 * (66 ^ (4 - j) * (V / 66 ^ 5)) := by
        have hterm : 66 ^ 5 * (V / 66 ^ 5) = (66 * (66 ^ (4 - j) * (V / 66 ^ 5))) * 66 ^ j := by
          rw [hpow]; ring
        conv_lhs => rw [h1, hterm]
        rw [Nat.add_mul_div_right _ _ (by positivity)]
      rw [h2, Nat.add_mul_mod_self_left]
    simp only [Nat.add_sub_cancel] at hpc1 hx18_1
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl] at hpc1
      refine ⟨u1, ls1, Steps.of_eq hst1 (by ring) (by ring), hpc1, hlen1, hok1, hval1, hlimbs1,
        hx9_1, hx11_1, fun j hj => by rw [hbd1 j hj, hmod_div j hj], hne1, hw1, hfr1, hr1⟩
    · rw [if_neg hk0] at hpc1
      obtain ⟨w, ls2, hst2, hpc2, hlen2, hok2, hval2, hlimbs2, hx9_2, hx11_2, hbd2, hne2, hw2, hfr2, hr2⟩ :=
        ih (ptr + 5) (by omega) (by omega) (by omega) (by omega) ls1 hlen1 hok1 u1 hpc1 hlimbs1 hx9_1 hx11_1 hx18_1
      refine ⟨w, ls2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, hlen2, hok2, ?_, hlimbs2,
        ?_, hx11_2, ?_, ?_, fun i hi1 hi2 => (hw2 i hi1 hi2).trans (hw1 i hi1 hi2),
        fun wa hwa => (hfr2 wa hwa).trans (hfr1 wa hwa), hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩
      · rw [hval2, hval1, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      · rw [hx9_2]; congr 1; omega
      · intro j hj
        by_cases hj5 : j < 5
        · have hne : ∀ m < 5 * k, BitVec.ofNat 64 (ptr + j) ≠ BitVec.ofNat 64 (ptr + 5 + m) := by
            intro m hm heq
            have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
          have hba : 0x4900 ≤ (BitVec.ofNat 64 (ptr + j)).toNat ∧ (BitVec.ofNat 64 (ptr + j)).toNat < 0x49c0 := by
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hne2 _ hba hne, hbd1 j hj5, hmod_div j hj5]
        · have heq : BitVec.ofNat 64 (ptr + j) = BitVec.ofNat 64 (ptr + 5 + (j - 5)) := by congr 1; omega
          rw [heq, hbd2 (j - 5) (by omega), hval1, Nat.div_div_eq_div_mul, ← pow_add]
          congr 3; omega
      · intro a ha hne
        have hne2' : ∀ m < 5 * k, a ≠ BitVec.ofNat 64 (ptr + 5 + m) := fun m hm => by
          rw [show ptr + 5 + m = ptr + (5 + m) by omega]; exact hne (5 + m) (by omega)
        exact (hne2 a ha hne2').trans (hne1 a ha fun m hm => hne m (by omega))

/-- **`unpack_66_5_stage` spec** on `verifyImage`:
    runs `n_chunks` chunks of `divmod_limbs(66^5, n_limbs)` and writes `5 * n_chunks` base-66 digits
    to `s1` (`ptr .. ptr + 5 * n_chunks - 1`), updating `LIMBS[0..n_limbs-1]` to `ofLimbs ls / 66^(5*n_chunks)`
    and `s1 ← ptr + 5 * n_chunks`. Preserves `ra`, `sp`, `s2`, `a1`! -/
theorem unpack665Stage_spec
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_66_5_stage)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x5000 ≤ (s.getReg .x2).toNat) (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (n_chunks n_limbs ptr : Nat)
    (hc1 : 1 ≤ n_chunks) (hc_lt : n_chunks < 2 ^ 32)
    (hn1 : 1 ≤ n_limbs) (hn : n_limbs ≤ 64)
    (hptr_lo : 0x4900 ≤ ptr) (hptr_hi : ptr + 5 * n_chunks ≤ 0x49c0)
    (ls : List Nat) (hlen : ls.length = n_limbs) (hok : FracCodec.LimbsOK ls)
    (hlimbs : LimbsAtN s n_limbs ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 n_chunks)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 n_limbs)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 ptr) :
    ∃ (t : MachineState) (ls' : List Nat),
      Steps verifyImage s (n_chunks * (9 * n_limbs + 46) + 8) (n_chunks * (15 * n_limbs + 76) + 8) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      ls'.length = n_limbs ∧ FracCodec.LimbsOK ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls / 66 ^ (5 * n_chunks) ∧
      LimbsAtN t n_limbs ls' ∧
      t.getReg .x9 = BitVec.ofNat 64 (ptr + 5 * n_chunks) ∧
      (∀ j < 5 * n_chunks, (t.getByte (BitVec.ofNat 64 (ptr + j))).toNat =
        (FracCodec.ofLimbs ls / 66 ^ j) % 66) ∧
      (∀ a : Word, (0x4900 ≤ a.toNat ∧ a.toNat < 0x49c0) →
        (∀ j < 5 * n_chunks, a ≠ BitVec.ofNat 64 (ptr + j)) → t.getByte a = s.getByte a) ∧
      (∀ i, n_limbs ≤ i → i < 64 → t.getWord32 (limbA i) = s.getWord32 (limbA i)) ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x49c0 ≤ wa.toNat) →
        (wa.toNat < (s.getReg .x2).toNat - 16 ∨ (s.getReg .x2).toNat ≤ wa.toNat) →
        t.getMem wa = s.getMem wa) ∧
      RegsPreserved unpack665StageClob s t := by
  have hcode : CodeAt verifyImage AutoLayout.VR_PC_unpack_66_5_stage u66CodeLit := by
    rw [← unpack665StageCode_eq]; exact codeAt_unpack665Stage_verify
  set sp := s.getReg .x2 with hsp_def
  set sp' := sp + 0xfffffffffffffff0#64 with hsp'_def
  have hsp'_toNat : sp'.toNat = sp.toNat - 16 := by
    rw [hsp'_def, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsp8_toNat : (sp' + 8#64).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_add, hsp'_toNat]; simp only [BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsp'_ne : sp' ≠ sp' + 8#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hsp'_toNat, hsp8_toNat] at this; omega
  have hsp_v0 : accessValid sp' 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp'_toNat]; unfold MEMORY_BYTES at hsp_hi ⊢; omega) (by rw [hsp'_toNat]; omega)
  have hsp_v8 : accessValid (sp' + 8#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp8_toNat]; unfold MEMORY_BYTES at hsp_hi ⊢; omega) (by rw [hsp8_toNat]; omega)
  -- [0..3] prologue
  have hsubP : CodeAt verifyImage AutoLayout.VR_PC_unpack_66_5_stage u66BlkPro := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [u66BlkPro] using this
  have hsp8_eq : sp + 0xfffffffffffffff8#64 = sp' + 8#64 := by
    rw [hsp'_def, BitVec.add_assoc]; rfl
  have hoblP : u66SymPro.res.obligs s := by
    simp only [Result.obligs, u66SymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    exact ⟨by rw [← hsp_def, hsp8_eq]; exact hsp_v8, hsp_v0⟩
  have hst0 := symRun_reloc u66SymPro u66IndepPro hsubP s hpc hoblP
  set u := u66SymPro.res.st.toState s (u66SymPro.res.pc.eval s + (AutoLayout.VR_PC_unpack_66_5_stage - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x2, .x18] s u := SymState.regsPreserved u66PresPro s _
  have hupc : u.pc = AutoLayout.VR_PC_unpack_66_5_stage + 16#64 := by
    simp only [hu, SymState.toState_pc, u66SymPro.res, E.eval]
    exact bv_reloc_pc0 AutoLayout.VR_PC_unpack_66_5_stage 16#64
  have hu_mem : ∀ a : Word, u.getMem a =
      if a = sp' + 8#64 then s.getReg .x18 else if a = sp' then s.getReg .x1 else s.getMem a := by
    intro a; rw [hu, SymState.toState_getMem]
    simp only [u66SymPro.res, memEval, Addr.eval, E.eval, BinOp.eval]
    have h1 : s.getReg .x2 + 0xfffffffffffffff8#64 = sp' + 8#64 := by rw [← hsp_def, hsp8_eq]
    have h2 : s.getReg .x2 + 0xfffffffffffffff0#64 = sp' := by rw [← hsp_def]
    simp only [h1, h2]
  have hu_mem_out : ∀ a : Word, a.toNat < sp.toNat - 16 ∨ sp.toNat ≤ a.toNat → u.getMem a = s.getMem a := by
    intro a ha
    rw [hu_mem, if_neg (fun h => by rw [h, hsp8_toNat] at ha; omega),
        if_neg (fun h => by rw [h, hsp'_toNat] at ha; omega)]
  have hu_2 : u.getReg .x2 = sp' := by
    simp only [hu, SymState.toState_getReg, u66SymPro.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu_18 : u.getReg .x18 = BitVec.ofNat 64 n_chunks := by
    simp only [hu, SymState.toState_getReg, u66SymPro.res, RegFile.get, E.eval, BinOp.eval, ha0]
  have hu_limbs : LimbsAtN u n_limbs ls :=
    LimbsAtN.of_getMem hn hlimbs fun a _ ha2 => hu_mem_out a (Or.inl (by omega))
  -- chunk loop
  obtain ⟨w, ls', hstL, hwpc, hlen', hok', hval', hlimbs', hw9, hw11, hbd, hne, hw_hi, hfrL, hrL⟩ :=
    u66_ch_loop n_limbs hn1 hn n_chunks ptr hc1 hc_lt hptr_lo hptr_hi ls hlen hok u hupc hu_limbs
      (by rw [hr0 .x9 (by decide), hs1]) (by rw [hr0 .x11 (by decide), ha1]) hu_18
  -- [17..19] epilogue
  have hsubE : CodeAt verifyImage (AutoLayout.VR_PC_unpack_66_5_stage + 68#64) u66BlkEpi :=
    CodeAt.sub hcode 17 3 (by decide)
  have hw2 : w.getReg .x2 = sp' := by rw [hrL .x2 (by decide), hu_2]
  have hoblE : u66SymEpi.res.obligs w := by
    simp only [Result.obligs, u66SymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hw2]
    exact ⟨hsp_v8, by simpa using hsp_v0⟩
  have hstE := symRun_reloc u66SymEpi u66IndepEpi hsubE w hwpc hoblE
  set w2 := u66SymEpi.res.st.toState w (u66SymEpi.res.pc.eval w + (AutoLayout.VR_PC_unpack_66_5_stage + 68#64 - 0x1000#64)) with hw2_def
  have hrE : RegsPreserved [.x1, .x2, .x18] w w2 := SymState.regsPreserved u66PresEpi w _
  have hmE : ∀ a, w2.getMem a = w.getMem a := SymState.memEq_of_nil u66MemEpi w _
  have hw2pc : w2.pc = AutoLayout.VR_PC_unpack_66_5_stage + BitVec.ofNat 64 (4 * 20) := by
    simp only [hw2_def, SymState.toState_pc, u66SymEpi.res, E.eval]
    exact bv_reloc_pc AutoLayout.VR_PC_unpack_66_5_stage 68#64 12#64
  have hret := Steps.of_ret hcode 20 rfl w2 hw2pc
  have hw_sp0 : w.getMem sp' = s.getReg .x1 := by
    rw [hfrL sp' (Or.inr (by rw [hsp'_toNat]; omega)), hu_mem, if_neg hsp'_ne, if_pos rfl]
  have hw_sp8 : w.getMem (sp' + 8#64) = s.getReg .x18 := by
    rw [hfrL (sp' + 8#64) (Or.inr (by rw [hsp8_toNat]; omega)), hu_mem, if_pos rfl]
  have hw2_1 : w2.getReg .x1 = s.getReg .x1 := by
    simp only [hw2_def, SymState.toState_getReg, u66SymEpi.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hw2]
    exact hw_sp0
  have hw2_18 : w2.getReg .x18 = s.getReg .x18 := by
    simp only [hw2_def, SymState.toState_getReg, u66SymEpi.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hw2]
    exact hw_sp8
  have hw2_2 : w2.getReg .x2 = sp := by
    simp only [hw2_def, SymState.toState_getReg, u66SymEpi.res, RegFile.get, E.eval, BinOp.eval, hw2, hsp'_def]
    rw [BitVec.add_assoc]; exact BitVec.add_zero _
  have hregs : RegsPreserved unpack665StageClob s w2 := by
    intro r hr
    by_cases hr1 : r = .x1
    · subst hr1; exact hw2_1
    · by_cases hr2 : r = .x2
      · subst hr2; exact hw2_2
      · by_cases hr18 : r = .x18
        · subst hr18; exact hw2_18
        · have hrE' : r ∉ ([.x1, .x2, .x18] : List Reg) := by simp [hr1, hr2, hr18]
          have hrL' : r ∉ ([.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29] : List Reg) := by
            simp only [unpack665StageClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp [hr1, hr18, hr]
          have hr0' : r ∉ ([.x2, .x18] : List Reg) := by simp [hr2, hr18]
          rw [hrE r hrE', hrL r hrL', hr0 r hr0']
  refine ⟨_, ls', Steps.of_eq (((hst0.trans hstL).trans hstE).trans hret) (by change 4 + n_chunks * (9 * n_limbs + 46) + 3 + 1 = n_chunks * (9 * n_limbs + 46) + 8; ring) (by change 4 + n_chunks * (15 * n_limbs + 76) + 3 + 1 = n_chunks * (15 * n_limbs + 76) + 8; ring),
    by change w2.getReg .x1 &&& ~~~1#64 = _; rw [hw2_1],
    hlen', hok', hval',
    LimbsAtN.of_getMem hn hlimbs' (fun a _ _ => by rw [MachineState.getMem_setPC, hmE]),
    by rw [MachineState.getReg_setPC, hrE .x9 (by decide), hw9],
    fun j hj => by
      have : (w2.setPC (w2.getReg .x1 &&& ~~~1#64)).getByte (BitVec.ofNat 64 (ptr + j)) =
          w.getByte (BitVec.ofNat 64 (ptr + j)) := by
        unfold MachineState.getByte; rw [MachineState.getMem_setPC, hmE]
      rw [this]; exact hbd j hj,
    fun a ha hne_a => by
      have h1 : (w2.setPC (w2.getReg .x1 &&& ~~~1#64)).getByte a = w.getByte a := by
        unfold MachineState.getByte; rw [MachineState.getMem_setPC, hmE]
      rw [h1, hne a ha hne_a]
      unfold MachineState.getByte
      rw [hu_mem_out (alignToDword a) (Or.inl (by rw [alignToDword_toNat]; omega))],
    fun i hi1 hi2 => by
      have h1 : (w2.setPC (w2.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
        unfold MachineState.getWord32; rw [MachineState.getMem_setPC, hmE]
      have h2 : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by
        unfold MachineState.getWord32
        rw [hu_mem_out (alignToDword (limbA i)) (Or.inl (by rw [alignToDword_toNat, limbA_toNat hi2]; omega))]
      rw [h1, hw_hi i hi1 hi2, h2],
    fun wa hwa1 hwa2 => by
      rw [MachineState.getMem_setPC, hmE, hfrL wa hwa1, hu_mem_out wa hwa2],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregs r hr⟩

/-! ### 3. `muladd_limbs` (`10` insns, sign) -/

def maCodeLit : List (BitVec 32) := [0x000052b7#32, 0x09828393#32, 0x8002ee03#32, 0x02ae0e33#32,
  0x00be0e33#32, 0x81c2a023#32, 0x020e5593#32, 0x00428293#32, 0xfe7294e3#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem mulAddLimbsCode_eq : mulAddLimbsCode = maCodeLit := rfl

private def maBlkInit : List (BitVec 32) := (maCodeLit.drop 0).take 2
private def maBlkArith : List (BitVec 32) := (maCodeLit.drop 3).take 2
private def maBlkNext : List (BitVec 32) := (maCodeLit.drop 6).take 3
shrincs_block maSymInit := symRun {} maBlkInit 0x1000#64 6
shrincs_block maSymArith := symRun {} maBlkArith 0x1000#64 4
shrincs_block maSymNext := symRun {} maBlkNext 0x1000#64 6
private theorem maIndepInit : allPcIndep maBlkInit = true := rfl
private theorem maIndepArith : allPcIndep maBlkArith = true := rfl
private theorem maIndepNext : allPcIndep maBlkNext = true := rfl

/-- Registers clobbered by `muladd_limbs` (`t0`, `t2`, `t3`, `a1`). -/
def mulAddLimbsClob : List Reg := [.x5, .x7, .x11, .x28]
private theorem maPresInit : regFilePreserved [.x5, .x7] maSymInit.res.st.regs = true := rfl
private theorem maPresArith : regFilePreserved [.x28] maSymArith.res.st.regs = true := rfl
private theorem maPresNext : regFilePreserved [.x5, .x11] maSymNext.res.st.regs = true := rfl
private theorem maMemInit : maSymInit.res.st.mem = [] := rfl
private theorem maMemArith : maSymArith.res.st.mem = [] := rfl
private theorem maMemNext : maSymNext.res.st.mem = [] := rfl

private theorem decode_sw_x5_x28 : decodeInstruction 0x81c2a023#32 = some (.base (.SW .x5 .x28 0x800#12)) := rfl

/-- `t0 - 2048` addresses limb `j` when `t0 = 0x5000 + 4 j`. -/
private theorem ma_addr {j : Nat} (hj : j < 64) :
    BitVec.ofNat 64 (0x5000 + 4 * j) + signExtend12 0x800#12 = limbA j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (signExtend12 0x800#12).toNat = 2 ^ 64 - 2048 from rfl, limbA_toNat hj]
  omega

/-- Loop invariant of `mal_loop` (`base + 8`) after `j` limbs, carry `c`, outputs `pre`. -/
def MaInv (D : Nat) (ls : List Nat) (j c : Nat) (pre : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + 4 * j) ∧
  u.getReg .x7 = BitVec.ofNat 64 (0x5000 + 4 * N_LIMBS) ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  u.getReg .x11 = BitVec.ofNat 64 c ∧
  pre.length = j ∧
  (∀ i < j, (u.getWord32 (limbA i)).toNat = pre.getD i 0) ∧
  (∀ i, j ≤ i → i < N_LIMBS → (u.getWord32 (limbA i)).toNat = ls.getD i 0)

private theorem ma_iter {image : Image} {base : Word} (hcode : CodeAt image base maCodeLit)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (j c : Nat) (hc : c < 2 ^ 32) (pre : List Nat) (hj : j < N_LIMBS)
    (u : MachineState) (hpc : u.pc = base + 8#64) (hinv : MaInv D ls j c pre u) :
    let t := ls.getD j 0 * D + c
    ∃ w : MachineState, Steps image u 7 10 w ∧
      w.pc = (if j + 1 = N_LIMBS then base + 36#64 else base + 8#64) ∧
      MaInv D ls (j + 1) (t / 2 ^ 32) (pre ++ [t % 2 ^ 32]) w ∧
      RegsPreserved mulAddLimbsClob u w ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro t
  obtain ⟨h5, h7, h10, h11, hpl, hlow, hhigh⟩ := hinv
  unfold N_LIMBS at hlen hj h7
  set l := ls.getD j 0 with hl
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨ht64, htc⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
  have haddr : u.getReg .x5 + signExtend12 0x800#12 = limbA j := by rw [h5]; exact ma_addr (by omega)
  have hlwu_code : maCodeLit[2]? = some 0x8002ee03#32 := rfl
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0x800#12)) := by
    rw [CodeAt.fetch_at hcode 2 _ hlwu_code u (by rw [hpc])]; rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0x800#12) 4 = true := by
    rw [haddr]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x28 ((u.getWord32 (u.getReg .x5 + signExtend12 0x800#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 l := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, hhigh j le_rfl (by unfold N_LIMBS; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr1 : RegsPreserved [.x28] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1pc : u1.pc = base + 12#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hsubA : CodeAt image (base + 12#64) maBlkArith := CodeAt.sub hcode 3 2 (by decide)
  have hst2 := symRun_reloc maSymArith maIndepArith hsubA u1 hu1pc trivial
  set u2 := maSymArith.res.st.toState u1 (maSymArith.res.pc.eval u1 + (base + 12#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved maPresArith u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil maMemArith u1 _
  have hmul : BitVec.ofNat 64 l * BitVec.ofNat 64 D = BitVec.ofNat 64 (l * D) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (n := l) (by omega), bv_ofNat_toNat_of_lt (n := D) (by omega),
      bv_ofNat_toNat_of_lt (n := l * D) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 t := by
    simp only [hu2, SymState.toState_getReg, maSymArith.res, RegFile.get, E.eval, BinOp.eval, hu1_28,
      hr1 .x10 (by decide), hr1 .x11 (by decide), h10, h11, hmul, bv_ofNat_add]
    rfl
  have hu2pc : u2.pc = base + 20#64 := by
    simp only [hu2, SymState.toState_pc, maSymArith.res, E.eval]; exact bv_reloc_pc base 12#64 8#64
  have hsw_code : maCodeLit[5]? = some 0x81c2a023#32 := rfl
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x28 0x800#12)) := by
    rw [CodeAt.fetch_at hcode 5 _ hsw_code u2 (by rw [hu2pc]), decode_sw_x5_x28]
  have hu2_5 : u2.getReg .x5 + signExtend12 0x800#12 = limbA j := by
    rw [hr2 .x5 (by decide), hr1 .x5 (by decide), haddr]
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0x800#12) 4 = true := by
    rw [hu2_5]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0x800#12) ((u2.getReg .x28).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + 24#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hr3 : RegsPreserved [] u2 u3 :=
    (setWord32_regsPreserved [] u2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have ht32 : ((BitVec.ofNat 64 t).truncate 32).toNat = t % 2 ^ 32 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hu3_word : ∀ i < N_LIMBS, u3.getWord32 (limbA i) =
      if i = j then (u2.getReg .x28).truncate 32 else u.getWord32 (limbA i) := by
    intro i hi
    unfold N_LIMBS at hi
    have hget : u3.getWord32 (limbA i) = (u2.setWord32 (limbA j) ((u2.getReg .x28).truncate 32)).getWord32 (limbA i) := by
      rw [hu3, hu2_5]; rfl
    rw [hget]
    split_ifs with hij
    · subst hij; exact getWord32_setWord32_eq _ _ _
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega)) (limbA_ne (by omega) (by omega) hij)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  have hsubN : CodeAt image (base + 24#64) maBlkNext := CodeAt.sub hcode 6 3 (by decide)
  have hst4 := symRun_reloc maSymNext maIndepNext hsubN u3 hu3pc trivial
  set w := maSymNext.res.st.toState u3 (maSymNext.res.pc.eval u3 + (base + 24#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5, .x11] u3 w := SymState.regsPreserved maPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil maMemNext u3 _
  have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (0x5000 + 4 * j) := by
    rw [hr3 .x5 (by simp), hr2 .x5 (by decide), hr1 .x5 (by decide), h5]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 (0x5000 + 4 * 38) := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]
  have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 t := by rw [hr3 .x28 (by simp), hu2_28]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hw11 : w.getReg .x11 = BitVec.ofNat 64 (t / 2 ^ 32) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_28, hsh32]
    exact bv_ofNat_shr ht64
  have h5' : BitVec.ofNat 64 (0x5000 + 4 * j) + 4#64 = BitVec.ofNat 64 (0x5000 + 4 * (j + 1)) := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 1
  have hw5 : w.getReg .x5 = BitVec.ofNat 64 (0x5000 + 4 * (j + 1)) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5, h5']
  have hw7 : w.getReg .x7 = BitVec.ofNat 64 (0x5000 + 4 * N_LIMBS) := by
    rw [hr4 .x7 (by decide), hu3_7]; rfl
  have hwpc : w.pc = (if j + 1 = N_LIMBS then base + 36#64 else base + 8#64) := by
    simp only [hw, SymState.toState_pc, maSymNext.res, E.eval, CmpOp.eval, BinOp.eval, hu3_5, hu3_7, h5']
    unfold N_LIMBS
    by_cases h0 : j + 1 = 38
    · rw [h0, if_pos rfl]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 24#64 12#64
    · have hne : BitVec.ofNat 64 (0x5000 + 4 * (j + 1)) ≠ BitVec.ofNat 64 (0x5000 + 4 * 38) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 24#64 0xfffffffffffffff0#64
  have hstAll : Steps image u 7 10 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
  have hregs : RegsPreserved mulAddLimbsClob u w :=
    ((hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)).trans hr4 (fun _ h => h) (by decide)
  refine ⟨w, hstAll, hwpc, ⟨hw5, hw7, ?_, hw11, by simp [hpl], ?_, ?_⟩, hregs, ?_⟩
  · rw [hr4 .x10 (by decide), hr3 .x10 (by simp), hr2 .x10 (by decide), hr1 .x10 (by decide), h10]
  · intro i hi
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by unfold N_LIMBS; omega)]
    by_cases hij : i = j
    · rw [if_pos hij, hu2_28, ht32, hij, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpl,
        Nat.sub_self]; rfl
    · rw [if_neg hij, hlow i (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [hpl]; omega)]
  · intro i hi1 hi2
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i hi2, if_neg (by omega)]
    exact hhigh i (by omega) hi2
  · intro wa hwa
    rw [hm4, hu3, MachineState.getMem_setPC, hu2_5,
      getMem_setWord32_ne _ _ _ _ (limbA_frame (by omega) wa hwa), hm2]
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem ma_loop {image : Image} {base : Word} (hcode : CodeAt image base maCodeLit)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    ∀ m j c (pre : List Nat) (u : MachineState), j + m = N_LIMBS → 1 ≤ m → c < 2 ^ 32 →
      u.pc = base + 8#64 → MaInv D ls j c pre u →
      ∃ w : MachineState, Steps image u (7 * m) (10 * m) w ∧ w.pc = base + 36#64 ∧
        (∀ i < N_LIMBS, (w.getWord32 (limbA i)).toNat =
          (pre ++ (FracCodec.mulAddLimbs32 D (ls.drop j) c).1).getD i 0) ∧
        w.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D (ls.drop j) c).2 ∧
        w.getReg .x10 = u.getReg .x10 ∧
        RegsPreserved mulAddLimbsClob u w ∧
        (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; omega
  | succ m ih =>
    intro j c pre u hjm _ hc hpc hinv
    have hj : j < N_LIMBS := by omega
    have hl32 : ls.getD j 0 < 2 ^ 32 := limbsOK_getD hok _
    obtain ⟨_, htc⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
    obtain ⟨w1, hst1, hpc1, hinv1, hr1, hm1⟩ := ma_iter hcode D hD ls hlen hok j c hc pre hj u hpc hinv
    have hdrop : ls.drop j = ls.getD j 0 :: ls.drop (j + 1) := getD_drop_cons (by rw [hlen]; exact hj)
    have hmal : FracCodec.mulAddLimbs32 D (ls.drop j) c =
        ((ls.getD j 0 * D + c) % 2 ^ 32 :: (FracCodec.mulAddLimbs32 D (ls.drop (j + 1)) ((ls.getD j 0 * D + c) / 2 ^ 32)).1,
         (FracCodec.mulAddLimbs32 D (ls.drop (j + 1)) ((ls.getD j 0 * D + c) / 2 ^ 32)).2) := by
      rw [hdrop]; rfl
    have hx10 : w1.getReg .x10 = u.getReg .x10 := hr1 .x10 (by decide)
    by_cases hm0 : m = 0
    · subst hm0
      have hj1 : j + 1 = N_LIMBS := by omega
      rw [if_pos hj1] at hpc1
      have hdrop1 : ls.drop (j + 1) = [] := by rw [List.drop_eq_nil_iff, hlen]; omega
      obtain ⟨_, _, _, h11, hpl, hlow, _⟩ := hinv1
      refine ⟨w1, by simpa using hst1, hpc1, ?_, ?_, hx10, hr1, hm1⟩
      · intro i hi
        rw [hlow i (by omega), hmal, hdrop1]; simp [FracCodec.mulAddLimbs32]
      · rw [h11, hmal, hdrop1]; rfl
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hst2, hpc2, hwords, h11, h10, hr2, hm2⟩ :=
        ih (j + 1) _ _ w1 (by omega) (by omega) htc hpc1 hinv1
      refine ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, ?_, ?_, h10.trans hx10,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun wa hwa => (hm2 wa hwa).trans (hm1 wa hwa)⟩
      · intro i hi; rw [hwords i hi, hmal, List.append_assoc]; rfl
      · rw [h11, hmal]

/-- **`muladd_limbs` spec**: with limbs `ls` at `LIMBS`, `a0 = D ≤ 2^32` and `a1 = c < 2^32`, one Horner step
    leaves `(mulAddLimbs32 D ls c).1` in `LIMBS` and the carry-out in `a1` (`269` steps, `383` cycles). -/
theorem mulAddLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base mulAddLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t : MachineState, Steps image s 269 383 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls c).1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D ls c).2 ∧
      RegsPreserved mulAddLimbsClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  rw [mulAddLimbsCode_eq] at hcode
  have hsub0 : CodeAt image base maBlkInit := by
    have := CodeAt.sub hcode 0 2 (by decide); simpa [maBlkInit] using this
  have hst0 := symRun_reloc maSymInit maIndepInit hsub0 s hpc trivial
  set u := maSymInit.res.st.toState s (maSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x7] s u := SymState.regsPreserved maPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil maMemInit s _
  have hupc : u.pc = base + 8#64 := by
    simp only [hu, SymState.toState_pc, maSymInit.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hinv : MaInv D ls 0 c [] u := by
    refine ⟨?_, ?_, by rw [hr0 .x10 (by decide), ha0], by rw [hr0 .x11 (by decide), ha1], rfl,
      fun i hi => by omega, ?_⟩
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval]
      try rfl
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval, BinOp.eval]
      try rfl
    · intro i _ hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i hi
  obtain ⟨w, hstL, hwpc, hwords, hw11, _, hrL, hmL⟩ :=
    ma_loop hcode D hD ls hlen hok 38 0 c [] u (by rfl) (by decide) hc hupc hinv
  have hret := Steps.of_ret hcode 9 rfl w (by rw [hwpc]; try rfl)
  have hregs : RegsPreserved mulAddLimbsClob s w := hr0.trans hrL (by decide) (fun _ h => h)
  refine ⟨_, Steps.of_eq ((hst0.trans hstL).trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro i hi
    have : (w.setPC (w.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC]
    rw [this, hwords i hi]; simp
  · rw [MachineState.getReg_setPC, hw11]; simp
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro wa hwa; rw [MachineState.getMem_setPC, hmL wa hwa, hm0]

/-! ### 4. `get_bits` (`13` insns, verify): `a2 ← SIG bits [a0, a0 + a1)` -/

set_option maxRecDepth 100000 in
private def gbBlk0 : List (BitVec 32) := (getBitsCode.drop 0).take 12
set_option maxRecDepth 100000 in
shrincs_block gbSym0 := symRun {} gbBlk0 0x1000#64 20
set_option maxRecDepth 100000 in
private theorem gbIndep0 : allPcIndep gbBlk0 = true := rfl

/-- Registers clobbered by `get_bits` (`t0..t4`, `a2`; `t3` is no longer written). -/
def getBitsClob : List Reg := [.x5, .x6, .x7, .x12, .x28, .x29]
set_option maxRecDepth 100000 in
private theorem gbPres0 : regFilePreserved getBitsClob gbSym0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem gbMem0 : gbSym0.res.st.mem = [] := rfl

private theorem xor63_toNat (r : Nat) (h : r < 64) : (BitVec.ofNat 64 r ^^^ 63#64).toNat = 63 - r := by
  interval_cases r <;> rfl

/-- `xori t4, a0, 63` as a shift amount: `(pos ^ 63) mod 64 = 63 - pos mod 64`. -/
private theorem xor63_mod (pos : Nat) (hpos : pos < 2 ^ 64) :
    (BitVec.ofNat 64 pos ^^^ 63#64).toNat % 64 = 63 - pos % 64 := by
  have hr : pos % 64 < 64 := Nat.mod_lt _ (by decide)
  have h := xor63_toNat (pos % 64) hr
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega)] at h
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hpos]
  rw [show (63#64 : Word).toNat = 63 from rfl] at h ⊢
  rw [← h]; exact Nat.xor_mod_two_pow (n := 6)

private theorem and63 (pos : Nat) (hpos : pos < 2 ^ 64) : BitVec.ofNat 64 pos &&& 63#64 = BitVec.ofNat 64 (pos % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hpos, BitVec.toNat_ofNat (w := 64) (x := pos % 64),
    Nat.mod_eq_of_lt (show pos % 64 < 2 ^ 64 by omega)]
  have := Nat.and_two_pow_sub_one_eq_mod pos 6; simpa using this

/-- `neg t4, a1` as a shift amount: `(-n) mod 64 = 64 - n` for `1 ≤ n ≤ 64`. -/
private theorem neg_mod64 (n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64) :
    (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  omega

private theorem shl_shl_toNat (B : Word) (r : Nat) (hr : r < 64) :
    ((B <<< 1) <<< (63 - r)).toNat = (B.toNat % 2 ^ r) * 2 ^ (64 - r) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_assoc, ← pow_succ', show 63 - r + 1 = 64 - r by omega]
  have h64 : (2 : Nat) ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right]

private theorem window_nat (A B r n : Nat) (hA : A < 2 ^ 64) (hr : r < 64) (hn : n ≤ 64) :
    (A / 2 ^ r + (B % 2 ^ r) * 2 ^ (64 - r)) % 2 ^ n = ((A + 2 ^ 64 * B) / 2 ^ r) % 2 ^ n := by
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  have hsplit : (A + 2 ^ 64 * B) / 2 ^ r = A / 2 ^ r + B * 2 ^ (64 - r) := by
    rw [h64, show 2 ^ (64 - r) * 2 ^ r * B = (B * 2 ^ (64 - r)) * 2 ^ r by ring,
      Nat.add_mul_div_right _ _ (by positivity)]
  have hB : B * 2 ^ (64 - r) = (B % 2 ^ r) * 2 ^ (64 - r) + 2 ^ n * ((B / 2 ^ r) * 2 ^ (64 - n)) := by
    have h1 := Nat.mod_add_div B (2 ^ r)
    have h2 : (2 : Nat) ^ n * 2 ^ (64 - n) = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc B * 2 ^ (64 - r) = (B % 2 ^ r + 2 ^ r * (B / 2 ^ r)) * 2 ^ (64 - r) := by rw [h1]
      _ = (B % 2 ^ r) * 2 ^ (64 - r) + (B / 2 ^ r) * (2 ^ r * 2 ^ (64 - r)) := by ring
      _ = _ := by rw [← h2]; ring
  rw [hsplit, hB, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-- The two signature dwords read by `get_bits` for bit position `pos` (`80 + 8 ⌊pos/64⌋`, `+ 8`). -/
def sigDwA (s : MachineState) (pos : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (80 + 8 * (pos / 64)))).toNat
def sigDwB (s : MachineState) (pos : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (88 + 8 * (pos / 64)))).toNat

set_option maxRecDepth 100000 in
/-- **`get_bits` spec**: `a2 ← ((A + 2^64·B) >> (pos mod 64)) mod 2^n` for the two aligned signature dwords
    `A, B` covering bit `pos` (`1 ≤ n ≤ 64`). `13` steps, no memory writes. -/
theorem getBits_spec {image : Image} {base : Word} (hcode : CodeAt image base getBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState, Steps image s 13 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 (((sigDwA s pos + 2 ^ 64 * sigDwB s pos) / 2 ^ (pos % 64)) % 2 ^ n) ∧
      RegsPreserved getBitsClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base gbBlk0 := by
    have := CodeAt.sub hcode 0 12 (by decide); simpa [gbBlk0] using this
  have haddr : ∀ k, k < 128 → (BitVec.ofNat 64 pos >>> 6) <<< 3 + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k + 8 * (pos / 64)) := by
    intro k hk
    rw [bv_ofNat_shr (by omega), bv_ofNat_shl, bv_ofNat_add]; congr 1; omega
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have h1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hobl : gbSym0.res.obligs s := by
    simp only [Result.obligs, gbSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h6, h3]
    rw [show (88#64 : Word) = BitVec.ofNat 64 88 from rfl, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl,
      haddr 88 (by decide), haddr 80 (by decide)]
    exact ⟨accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst := symRun_reloc gbSym0 gbIndep0 hsub s hpc hobl
  set u := gbSym0.res.st.toState s (gbSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, gbSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 12))
  have hret := Steps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved getBitsClob s u := SymState.regsPreserved gbPres0 s _
  set A := s.getMem (BitVec.ofNat 64 (80 + 8 * (pos / 64))) with hA
  set B := s.getMem (BitVec.ofNat 64 (88 + 8 * (pos / 64))) with hB
  set r := pos % 64 with hr
  have hr64 : r < 64 := Nat.mod_lt _ (by decide)
  have hW : (A >>> r ||| ((B <<< 1) <<< (63 - r))).toNat = A.toNat / 2 ^ r + (B.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    rw [BitVec.toNat_or, shl_shl_toNat B r hr64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : A.toNat / 2 ^ r < 2 ^ (64 - r) := by
      have := A.isLt
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    have := nat_lor_eq_add_of_shift (b := B.toNat % 2 ^ r) hlt
    rwa [Nat.shiftLeft_eq] at this
  have hu12 : u.getReg .x12 = ((A >>> r ||| ((B <<< 1) <<< (63 - r))) <<< (64 - n)) >>> (64 - n) := by
    simp only [hu, SymState.toState_getReg, gbSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, h6, h3, h1]
    rw [show (88#64 : Word) = BitVec.ofNat 64 88 from rfl, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl,
      haddr 88 (by decide), haddr 80 (by decide), xor63_mod pos (by omega), neg_mod64 n hn1 hn,
      bv_ofNat_toNat_of_lt (n := pos) (by omega)]
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu12]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by omega), hW, show 64 - (64 - n) = n by omega, bv_ofNat_toNat_of_lt
      (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hn))]
    exact window_nat _ _ _ _ A.isLt hr64 hn
  · intro r' hr'; rw [MachineState.getReg_setPC]; exact hregs r' hr'
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil gbMem0 s _ a

/-! ### 5. `put_bits` (`18` insns, sign): `WBUF bits [a0, a0 + a1) |= a2 mod 2^a1` -/

set_option maxRecDepth 100000 in
private def pbBlk0 : List (BitVec 32) := (putBitsCode.drop 0).take 17
set_option maxRecDepth 100000 in
shrincs_block pbSym0 := symRun {} pbBlk0 0x1000#64 25
set_option maxRecDepth 100000 in
private theorem pbIndep0 : allPcIndep pbBlk0 = true := rfl

/-- Registers clobbered by `put_bits` (`t0..t4`, `a2`; `t3` is no longer written but stays in the list). -/
def putBitsClob : List Reg := [.x5, .x6, .x7, .x12, .x28, .x29]
set_option maxRecDepth 100000 in
private theorem pbPres0 : regFilePreserved putBitsClob pbSym0.res.st.regs = true := rfl

/-- Dword `k` of the sign wire buffer `WBUF = 0x5000`. -/
def wbufW (k : Nat) : Word := BitVec.ofNat 64 (0x5000 + 8 * k)

/-- Bit `b` of the `WBUF` bit stream (little-endian: dword `⌊b/64⌋`, bit `b mod 64`). -/
def WbufBit (s : MachineState) (b : Nat) : Bool := (s.getMem (wbufW (b / 64))).getLsbD (b % 64)

theorem wbufW_toNat {k : Nat} (hk : k < 2 ^ 40) : (wbufW k).toNat = 0x5000 + 8 * k := by
  unfold wbufW; rw [BitVec.toNat_ofNat]; omega

theorem wbufW_inj {j k : Nat} (hj : j < 2 ^ 40) (hk : k < 2 ^ 40) (h : wbufW j = wbufW k) : j = k := by
  have := congrArg BitVec.toNat h; rw [wbufW_toNat hj, wbufW_toNat hk] at this; omega

private theorem v_mask_getLsbD (v : Word) (n j : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64) :
    ((v <<< (64 - n)) >>> (64 - n)).getLsbD j = (decide (j < n) && v.getLsbD j) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hj : j < n
  · simp only [hj, decide_true, Bool.true_and]
    rw [show 64 - n + j - (64 - n) = j by omega]
    simp [show 64 - n + j < 64 by omega]
  · simp only [hj, decide_false, Bool.false_and]
    by_cases hj2 : 64 - n + j < 64
    · omega
    · simp [hj2]

/-- `xori t4, a0, 63` as a shift amount: `(pos ^ 63) mod 64 = 63 - pos mod 64` (self-contained copy for `put_bits`). -/
private theorem pb_xor63_mod (pos : Nat) (hpos : pos < 2 ^ 64) :
    (BitVec.ofNat 64 pos ^^^ 63#64).toNat % 64 = 63 - pos % 64 := by
  have hr : pos % 64 < 64 := Nat.mod_lt _ (by decide)
  have h : (BitVec.ofNat 64 (pos % 64) ^^^ 63#64).toNat = 63 - pos % 64 := by
    generalize pos % 64 = r at hr ⊢
    interval_cases r <;> rfl
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega)] at h
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hpos]
  rw [show (63#64 : Word).toNat = 63 from rfl] at h ⊢
  rw [← h]; exact Nat.xor_mod_two_pow (n := 6)

set_option maxRecDepth 100000 in
/-- **`put_bits` spec**: ORs `a2 mod 2^n` into the `WBUF` bit stream at bit `pos` (`1 ≤ n ≤ 64`), touching only
    the two dwords `wbufW (pos/64)`, `wbufW (pos/64 + 1)`. `18` steps. -/
theorem putBits_spec {image : Image} {base : Word} (hcode : CodeAt image base putBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (v : Word)
    (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : s.getReg .x12 = v) :
    ∃ t : MachineState, Steps image s 18 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit s b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      (∀ a : Word, (a.toNat < 0x5000 + 8 * (pos / 64) ∨ 0x5000 + 8 * (pos / 64) + 16 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved putBitsClob s t := by
  have hsub : CodeAt image base pbBlk0 := by
    have := CodeAt.sub hcode 0 17 (by decide); simpa [pbBlk0] using this
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have h1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hA0 : (BitVec.ofNat 64 pos >>> 6) <<< 3 + 20480#64 = wbufW (pos / 64) := by
    rw [show (20480#64 : Word) = BitVec.ofNat 64 20480 from rfl, bv_ofNat_shr (by omega), bv_ofNat_shl,
      bv_ofNat_add]
    unfold wbufW; congr 1; omega
  have hA8 : (BitVec.ofNat 64 pos >>> 6) <<< 3 + 20488#64 = wbufW (pos / 64 + 1) := by
    rw [show (20488#64 : Word) = BitVec.ofNat 64 20488 from rfl, bv_ofNat_shr (by omega), bv_ofNat_shl,
      bv_ofNat_add]
    unfold wbufW; congr 1; omega
  have hk0 := wbufW_toNat (k := pos / 64) (by omega)
  have hk1 := wbufW_toNat (k := pos / 64 + 1) (by omega)
  have hobl : pbSym0.res.obligs s := by
    simp only [Result.obligs, pbSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h6, h3]
    rw [hA0, hA8]
    exact ⟨accessValid_of_nat _ 8 (by rw [hk1]; unfold MEMORY_BYTES; omega) (by rw [hk1]; omega),
      accessValid_of_nat _ 8 (by rw [hk0]; unfold MEMORY_BYTES; omega) (by rw [hk0]; omega)⟩
  have hst := symRun_reloc pbSym0 pbIndep0 hsub s hpc hobl
  set u := pbSym0.res.st.toState s (pbSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, pbSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 17))
  have hret := Steps.of_ret hcode 17 rfl u hupc
  have hregs : RegsPreserved putBitsClob s u := SymState.regsPreserved pbPres0 s _
  have hsh' : (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (n := n) (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hsh : ((0 : Word) - BitVec.ofNat 64 n).toNat % 64 = 64 - n := hsh'
  have hr : (BitVec.ofNat 64 pos).toNat % 64 = pos % 64 := by rw [bv_ofNat_toNat_of_lt (by omega)]
  have hx : (BitVec.ofNat 64 pos ^^^ 63#64).toNat % 64 = 63 - pos % 64 := pb_xor63_mod pos (by omega)
  set v' := (v <<< (64 - n)) >>> (64 - n) with hv'
  have hmem : ∀ a, u.getMem a =
      if a = wbufW (pos / 64 + 1) then s.getMem (wbufW (pos / 64 + 1)) ||| ((v' >>> 1) >>> (63 - pos % 64)) else
      if a = wbufW (pos / 64) then s.getMem (wbufW (pos / 64)) ||| (v' <<< (pos % 64)) else s.getMem a := by
    intro a
    rw [hu, SymState.toState_getMem]
    simp only [pbSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha1, ha2, h6, h3, h1, hsh, hsh',
      hr, hx]
    rw [hA0, hA8]
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro b hb
    unfold WbufBit
    rw [MachineState.getMem_setPC, hmem]
    by_cases hb1 : b / 64 = pos / 64 + 1
    · rw [hb1, if_pos rfl, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
        v_mask_getLsbD v n _ hn1 hn]
      congr 1
      have e1 : b - pos = 1 + (63 - pos % 64 + b % 64) := by omega
      rw [e1]
      by_cases hlt : 1 + (63 - pos % 64 + b % 64) < n
      · simp [hlt, show pos ≤ b by omega, show b < pos + n by omega]
      · simp [hlt, show ¬ b < pos + n by omega]
    · by_cases hb0 : b / 64 = pos / 64
      · rw [if_neg (fun h => hb1 (wbufW_inj (by omega) (by omega) h)), hb0, if_pos rfl, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft]
        congr 1
        by_cases hge : pos % 64 ≤ b % 64
        · rw [v_mask_getLsbD v n _ hn1 hn, show b % 64 - pos % 64 = b - pos by omega]
          have hiff : (b - pos < n) = (b < pos + n) := propext (by omega)
          simp [hiff, show b % 64 < 64 by omega, show ¬ b % 64 < pos % 64 by omega, show pos ≤ b by omega]
        · simp [show b % 64 < pos % 64 by omega, show ¬ pos ≤ b by omega]
      · rw [if_neg (fun h => hb1 (wbufW_inj (by omega) (by omega) h)),
          if_neg (fun h => hb0 (wbufW_inj (by omega) (by omega) h))]
        by_cases h1 : pos ≤ b
        · simp [h1, show ¬ b < pos + n by omega]
        · simp [h1]
  · intro a ha
    rw [MachineState.getMem_setPC, hmem,
      if_neg (fun h => by rw [h, hk1] at ha; omega), if_neg (fun h => by rw [h, hk0] at ha; omega)]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr

end ShrincsGolfCandidate.Bgs4.Machine.SigMem
