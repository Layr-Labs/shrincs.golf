import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.SignBase
import ShrincsGolfCandidate.Bgs4.Machine.SignBgsTree

/-!
# `S = 2,888 B` (`Wave 9B Tier 1B`) signature codec kernels (`SignSigMem.lean`)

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
5. `mulAddLimbs_spec` (`muladd_limbs`, sign, `12` insns): `LIMBS ← (mulAddLimbs32 D ls c).1`, `a1 ← carry`.
6. `getBits_spec` (`get_bits`, verify, `15` insns): `n ≤ 64`-bit window of `SIG = 80`.
7. `putBits_spec` (`put_bits`, sign, `20` insns): OR an `n`-bit value into `WBUF = 0x5000`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignSigMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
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

/-! ### 3. `muladd_limbs` (`12` insns, sign) -/

def maCodeLit : List (BitVec 32) := [0x000052b7#32, 0x80028293#32, 0x02600393#32, 0x0002ee03#32,
  0x02ae0e33#32, 0x00be0e33#32, 0x01c2a023#32, 0x020e5593#32, 0x00428293#32, 0xfff38393#32,
  0xfe0392e3#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem mulAddLimbsCode_eq : mulAddLimbsCode = maCodeLit := rfl

private def maBlkInit : List (BitVec 32) := (maCodeLit.drop 0).take 3
private def maBlkArith : List (BitVec 32) := (maCodeLit.drop 4).take 2
private def maBlkNext : List (BitVec 32) := (maCodeLit.drop 7).take 4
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
private theorem maPresNext : regFilePreserved [.x5, .x7, .x11] maSymNext.res.st.regs = true := rfl
private theorem maMemInit : maSymInit.res.st.mem = [] := rfl
private theorem maMemArith : maSymArith.res.st.mem = [] := rfl
private theorem maMemNext : maSymNext.res.st.mem = [] := rfl

private theorem decode_sw_x5_x28 : decodeInstruction 0x01c2a023#32 = some (.base (.SW .x5 .x28 0#12)) := rfl

/-- Loop invariant of `mal_loop` (`base + 12`) after `j` limbs, carry `c`, outputs `pre`. -/
def MaInv (D : Nat) (ls : List Nat) (j c : Nat) (pre : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * j) ∧
  u.getReg .x7 = BitVec.ofNat 64 (N_LIMBS - j) ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  u.getReg .x11 = BitVec.ofNat 64 c ∧
  pre.length = j ∧
  (∀ i < j, (u.getWord32 (limbA i)).toNat = pre.getD i 0) ∧
  (∀ i, j ≤ i → i < N_LIMBS → (u.getWord32 (limbA i)).toNat = ls.getD i 0)

private theorem ma_iter {image : Image} {base : Word} (hcode : CodeAt image base maCodeLit)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (j c : Nat) (hc : c < 2 ^ 32) (pre : List Nat) (hj : j < N_LIMBS)
    (u : MachineState) (hpc : u.pc = base + 12#64) (hinv : MaInv D ls j c pre u) :
    let t := ls.getD j 0 * D + c
    ∃ w : MachineState, Steps image u 8 11 w ∧
      w.pc = (if j + 1 = N_LIMBS then base + 44#64 else base + 12#64) ∧
      MaInv D ls (j + 1) (t / 2 ^ 32) (pre ++ [t % 2 ^ 32]) w ∧
      RegsPreserved mulAddLimbsClob u w ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro t
  obtain ⟨h5, h7, h10, h11, hpl, hlow, hhigh⟩ := hinv
  unfold N_LIMBS at hlen hj
  set l := ls.getD j 0 with hl
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨ht64, htc⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
  have haddr : BitVec.ofNat 64 (0x4800 + 4 * j) = limbA j := rfl
  have hse0 : signExtend12 0#12 = 0#64 := rfl
  have hlwu_code : maCodeLit[3]? = some 0x0002ee03#32 := rfl
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 _ hlwu_code u (by rw [hpc])]; rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [h5, hse0, BitVec.add_zero, haddr]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x28 ((u.getWord32 (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 l := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h5, hse0, BitVec.add_zero, haddr]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, hhigh j le_rfl (by unfold N_LIMBS; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr1 : RegsPreserved [.x28] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1pc : u1.pc = base + 16#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hsubA : CodeAt image (base + 16#64) maBlkArith := CodeAt.sub hcode 4 2 (by decide)
  have hst2 := symRun_reloc maSymArith maIndepArith hsubA u1 hu1pc trivial
  set u2 := maSymArith.res.st.toState u1 (maSymArith.res.pc.eval u1 + (base + 16#64 - 0x1000#64)) with hu2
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
  have hu2pc : u2.pc = base + 24#64 := by
    simp only [hu2, SymState.toState_pc, maSymArith.res, E.eval]; exact bv_reloc_pc base 16#64 8#64
  have hsw_code : maCodeLit[6]? = some 0x01c2a023#32 := rfl
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 6 _ hsw_code u2 (by rw [hu2pc]), decode_sw_x5_x28]
  have hu2_5 : u2.getReg .x5 = limbA j := by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), h5]; rfl
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hu2_5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x28).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + 28#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hr3 : RegsPreserved [] u2 u3 :=
    (setWord32_regsPreserved [] u2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have ht32 : ((BitVec.ofNat 64 t).truncate 32).toNat = t % 2 ^ 32 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hu3_word : ∀ i < N_LIMBS, u3.getWord32 (limbA i) =
      if i = j then (u2.getReg .x28).truncate 32 else u.getWord32 (limbA i) := by
    intro i hi
    unfold N_LIMBS at hi
    have hget : u3.getWord32 (limbA i) = (u2.setWord32 (limbA j) ((u2.getReg .x28).truncate 32)).getWord32 (limbA i) := by
      rw [hu3, hu2_5, hse0, BitVec.add_zero]; rfl
    rw [hget]
    split_ifs with hij
    · subst hij; exact getWord32_setWord32_eq _ _ _
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega)) (limbA_ne (by omega) (by omega) hij)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  have hsubN : CodeAt image (base + 28#64) maBlkNext := CodeAt.sub hcode 7 4 (by decide)
  have hst4 := symRun_reloc maSymNext maIndepNext hsubN u3 hu3pc trivial
  set w := maSymNext.res.st.toState u3 (maSymNext.res.pc.eval u3 + (base + 28#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5, .x7, .x11] u3 w := SymState.regsPreserved maPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil maMemNext u3 _
  have hu3_5 : u3.getReg .x5 = limbA j := by rw [hr3 .x5 (by simp), hu2_5]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 (38 - j) := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]; rfl
  have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 t := by rw [hr3 .x28 (by simp), hu2_28]
  have hk1bv : BitVec.ofNat 64 (38 - j) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (38 - (j + 1)) := by
    rw [show 38 - j = (38 - (j + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hw11 : w.getReg .x11 = BitVec.ofNat 64 (t / 2 ^ 32) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_28, hsh32]
    exact bv_ofNat_shr ht64
  have hw7 : w.getReg .x7 = BitVec.ofNat 64 (N_LIMBS - (j + 1)) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_7, hk1bv]; rfl
  have hw5 : w.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * (j + 1)) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5]
    rw [limbA, bv_ofNat_add]; congr 1
  have hwpc : w.pc = (if j + 1 = N_LIMBS then base + 44#64 else base + 12#64) := by
    simp only [hw, SymState.toState_pc, maSymNext.res, E.eval, CmpOp.eval, BinOp.eval, hu3_7, hk1bv]
    unfold N_LIMBS
    by_cases h0 : j + 1 = 38
    · have h42 : 38 - (j + 1) = 0 := by omega
      rw [h42, if_pos h0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 28#64 16#64
    · have hne : BitVec.ofNat 64 (38 - (j + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 28#64 0xfffffffffffffff0#64
  have hstAll : Steps image u 8 11 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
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
    rw [hm4, hu3, MachineState.getMem_setPC, hu2_5, hse0, BitVec.add_zero,
      getMem_setWord32_ne _ _ _ _ (limbA_frame (by omega) wa hwa), hm2]
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem ma_loop {image : Image} {base : Word} (hcode : CodeAt image base maCodeLit)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    ∀ m j c (pre : List Nat) (u : MachineState), j + m = N_LIMBS → 1 ≤ m → c < 2 ^ 32 →
      u.pc = base + 12#64 → MaInv D ls j c pre u →
      ∃ w : MachineState, Steps image u (8 * m) (11 * m) w ∧ w.pc = base + 44#64 ∧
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
    leaves `(mulAddLimbs32 D ls c).1` in `LIMBS` and the carry-out in `a1` (`308` steps, `422` cycles). -/
theorem mulAddLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base mulAddLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t : MachineState, Steps image s 308 422 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls c).1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D ls c).2 ∧
      RegsPreserved mulAddLimbsClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  rw [mulAddLimbsCode_eq] at hcode
  have hsub0 : CodeAt image base maBlkInit := by
    have := CodeAt.sub hcode 0 3 (by decide); simpa [maBlkInit] using this
  have hst0 := symRun_reloc maSymInit maIndepInit hsub0 s hpc trivial
  set u := maSymInit.res.st.toState s (maSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x7] s u := SymState.regsPreserved maPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil maMemInit s _
  have hupc : u.pc = base + 12#64 := by
    simp only [hu, SymState.toState_pc, maSymInit.res, E.eval]; exact bv_reloc_pc0 base 12#64
  have hinv : MaInv D ls 0 c [] u := by
    refine ⟨?_, ?_, by rw [hr0 .x10 (by decide), ha0], by rw [hr0 .x11 (by decide), ha1], rfl,
      fun i hi => by omega, ?_⟩
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval]
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval]
      try rfl
    · intro i _ hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i hi
  obtain ⟨w, hstL, hwpc, hwords, hw11, _, hrL, hmL⟩ :=
    ma_loop hcode D hD ls hlen hok 38 0 c [] u (by rfl) (by decide) hc hupc hinv
  have hret := Steps.of_ret hcode 11 rfl w (by rw [hwpc]; try rfl)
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

private theorem xor63_toNat (r : Nat) (h : r < 64) : (BitVec.ofNat 64 r ^^^ 63#64).toNat = 63 - r := by
  interval_cases r <;> rfl

private theorem and63 (pos : Nat) (hpos : pos < 2 ^ 64) : BitVec.ofNat 64 pos &&& 63#64 = BitVec.ofNat 64 (pos % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hpos, BitVec.toNat_ofNat (w := 64) (x := pos % 64),
    Nat.mod_eq_of_lt (show pos % 64 < 2 ^ 64 by omega)]
  have := Nat.and_two_pow_sub_one_eq_mod pos 6; simpa using this

/-- The two signature dwords read by `get_bits` for bit position `pos` (`80 + 8 ⌊pos/64⌋`, `+ 8`). -/
def sigDwA (s : MachineState) (pos : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (80 + 8 * (pos / 64)))).toNat
def sigDwB (s : MachineState) (pos : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (88 + 8 * (pos / 64)))).toNat

/-! ### 5. `put_bits` (`20` insns, sign): `WBUF bits [a0, a0 + a1) |= a2 mod 2^a1` -/

set_option maxRecDepth 100000 in
private def pbBlk0 : List (BitVec 32) := (putBitsCode.drop 0).take 19
set_option maxRecDepth 100000 in
shrincs_block pbSym0 := symRun {} pbBlk0 0x1000#64 25
set_option maxRecDepth 100000 in
private theorem pbIndep0 : allPcIndep pbBlk0 = true := rfl

/-- Registers clobbered by `put_bits` (`t0..t4`, `a2`). -/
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

set_option maxRecDepth 100000 in
/-- **`put_bits` spec**: ORs `a2 mod 2^n` into the `WBUF` bit stream at bit `pos` (`1 ≤ n ≤ 64`), touching only
    the two dwords `wbufW (pos/64)`, `wbufW (pos/64 + 1)`. `20` steps. -/
theorem putBits_spec {image : Image} {base : Word} (hcode : CodeAt image base putBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (v : Word)
    (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : s.getReg .x12 = v) :
    ∃ t : MachineState, Steps image s 20 20 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit s b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      (∀ a : Word, (a.toNat < 0x5000 + 8 * (pos / 64) ∨ 0x5000 + 8 * (pos / 64) + 16 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved putBitsClob s t := by
  have hsub : CodeAt image base pbBlk0 := by
    have := CodeAt.sub hcode 0 19 (by decide); simpa [pbBlk0] using this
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
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [hu, SymState.toState_pc, pbSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 19))
  have hret := Steps.of_ret hcode 19 rfl u hupc
  have hregs : RegsPreserved putBitsClob s u := SymState.regsPreserved pbPres0 s _
  have hsubn : (64#64 : Word) - BitVec.ofNat 64 n = BitVec.ofNat 64 (64 - n) := by
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub hn (by decide)
  have hsh : (BitVec.ofNat 64 (64 - n)).toNat % 64 = 64 - n := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hr : (BitVec.ofNat 64 pos &&& 63#64).toNat % 64 = pos % 64 := by
    have := and63 pos (by omega); rw [this, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hx : ((BitVec.ofNat 64 pos &&& 63#64) ^^^ 63#64).toNat % 64 = 63 - pos % 64 := by
    rw [and63 pos (by omega), xor63_toNat _ (by omega)]; omega
  set v' := (v <<< (64 - n)) >>> (64 - n) with hv'
  have hmem : ∀ a, u.getMem a =
      if a = wbufW (pos / 64 + 1) then s.getMem (wbufW (pos / 64 + 1)) ||| ((v' >>> 1) >>> (63 - pos % 64)) else
      if a = wbufW (pos / 64) then s.getMem (wbufW (pos / 64)) ||| (v' <<< (pos % 64)) else s.getMem a := by
    intro a
    rw [hu, SymState.toState_getMem]
    simp only [pbSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha1, ha2, h6, h3, h1, hsubn, hsh,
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

end ShrincsGolfCandidate.Bgs4.Machine.SignSigMem
