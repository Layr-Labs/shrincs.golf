import ShrincsGolfCandidate.W3.Ref.SignBlocks

/-!
# Wave 3 Sign Sub-Refinements: `exec_wotsGrind` and `exec_forsTree` (`SignFors`)

Proves exact RV64IM refinement and worst-case step/cycle bounds on `W3.Prog.Sign.signImage` for:
1. **`procWotsGrind` (`idx 387..439`)** ↔ `W3.Spec.wotsGrind`:
   Unpacks the 20 6-bit digits into `WOTS_DIGITS` (`0x2400..0x2413`) and stores `wotsCtr` at
   `0x3358`, returning `a0 = 1` on `some` and `a0 = 0` on `none`.
2. **`procForsTree` (`idx 213..386`)** ↔ `W3.Spec.forsTree`:
   Symbolic height `h ≤ 13`, harvesting `skVal` at `0x3200..0x320F` and `auth[j]` at
   `0x3210 + 16*j` when `targetLeaf` lies in the subtree, leaving `[0x3200..0x3300)` untouched
   otherwise.
-/

namespace ShrincsGolfCandidate.W3.Ref.SignWotsGrind
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### 1. Shared machine execution & memory helpers -/

private theorem getReg_setReg_ne' {s : MachineState} {r r' : Reg} {v : Word} (h : r' ≠ r) :
    (s.setReg r v).getReg r' = s.getReg r' :=
  MachineState.getReg_setReg_ne s r r' v (Ne.symm h)

private theorem ushiftRight_ushiftRight (x : Word) (a b : Nat) :
    (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

private theorem calleeSaved_setReg_t4_setPC (s : MachineState) (v p : Word) :
    CalleeSavedEq s ((s.setReg t4 v).setPC p) :=
  ⟨by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)],
   by rw [getReg_setPC, getReg_setReg_ne' (by decide)]⟩

theorem getMem_writeHash_2180 (s : MachineState) (ans : BitVec 256)
    (hdst : s.getReg a2 = 0x2180#64) :
    (writeHash s ans).getMem 0x2180#64 = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem 0x2188#64 = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem 0x2190#64 = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem 0x2198#64 = ans.extractLsb' 192 64 := by
  have h := getMem_writeHash_word s ans (by rw [hdst]; decide)
  rw [hdst] at h
  exact h

theorem getMem_writeHash_2180_frame (s : MachineState) (ans : BitVec 256) (a : Word)
    (hdst : s.getReg a2 = 0x2180#64)
    (ha : a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) :
    (writeHash s ans).getMem a = s.getMem a := by
  apply getMem_writeHash_frame s ans a <;>
  · rw [hdst]; intro h; have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem getReg_writeHash (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by
  simp [writeHash]

theorem pc_writeHash (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := by
  simp [writeHash]

theorem calleeSaved_refl (s : MachineState) : CalleeSavedEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem calleeSaved_trans {a b c : MachineState}
    (h1 : CalleeSavedEq a b) (h2 : CalleeSavedEq b c) : CalleeSavedEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem calleeSaved_writeHash (s : MachineState) (ans : BitVec 256) :
    CalleeSavedEq s (writeHash s ans) :=
  ⟨getReg_writeHash s ans sp, getReg_writeHash s ans gp,
   getReg_writeHash s ans s0, getReg_writeHash s ans s1,
   getReg_writeHash s ans s2, getReg_writeHash s ans s3,
   getReg_writeHash s ans s4, getReg_writeHash s ans s5,
   getReg_writeHash s ans s6, getReg_writeHash s ans s7,
   getReg_writeHash s ans s8, getReg_writeHash s ans s9,
   getReg_writeHash s ans s10, getReg_writeHash s ans s11⟩

private theorem mask_even_ra (x : Word) (hx : x.toNat % 2 = 0) :
    (x + signExtend12 0#12) &&& ~~~1#64 = x := by
  have h0 : signExtend12 0#12 = 0#64 := by decide
  rw [h0, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h1 : (1#64).getLsbD 0 = true := rfl
    have hx0 : x.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero, hx]
    rw [h1, hx0]; rfl
  | succ k =>
    have h1f : (1#64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    rw [h1f]; simp

private theorem Result_toState_getMem (r : Result) (s : MachineState) (a : Word) :
    (r.toState s).getMem a = memEval s r.st.mem a := rfl

private theorem memEval_cons_ne (s : MachineState) (p : Addr) (v : E) (rest : List (Addr × E))
    (a : Word) (hne : a.toNat ≠ (p.eval s).toNat) :
    memEval s ((p, v) :: rest) a = memEval s rest a := by
  simp only [memEval]; exact if_neg (fun h => hne (congrArg BitVec.toNat h))

private theorem memEval_cons_eq (s : MachineState) (p : Addr) (v : E) (rest : List (Addr × E))
    (a : Word) (heq : a.toNat = (p.eval s).toNat) :
    memEval s ((p, v) :: rest) a = v.eval s := by
  simp only [memEval]; exact if_pos (BitVec.eq_of_toNat_eq heq)

/-- Clean polymorphic `Steps.execute` under an observer `k : Execution → α`. -/
theorem map_execute_steps {α : Type} {image : Image} {s t : MachineState} {steps cyc : Nat}
    (h : Steps image s steps cyc t) (fuel : Nat) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + steps) s =
      (fun r => k (r.charge cyc 0)) <$> Riscv.execute image fuel t := by
  rw [Steps.execute h fuel, Functor.map_map]

/-- Clean polymorphic `execute_hash` under an observer `k : Execution → α`. -/
theorem map_execute_hash {α : Type} {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + 1) s = (do
      let a ← HashSpec.query (hashInput s)
      (fun r => k (r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks)) <$>
        Riscv.execute image fuel (writeHash s a)) := by
  rw [execute_hash fuel hf ht0 hv, map_bind]
  refine bind_congr fun a => ?_
  rw [Functor.map_map]

/-! ### 2. `procWotsGrind` (`idx 387..439`) exact refinement to `W3.Spec.wotsGrind` -/

/-- The 20 unpacked 6-bit WOTS+C digits of `dig` sit at bytes `0x2400 .. 0x2413`. -/
def WotsDigitsLoaded (dig : BitVec 256) (s : MachineState) : Prop :=
  ∀ i : Fin 20, s.getByte (0x2400#64 + BitVec.ofNat 64 i.val) = (wotsDigit dig i).zeroExtend 8

/-- Memory outside all regions touched by `procWotsGrind`:
`HASH_IN` (`0x2000..0x203F`), `HASH_OUT` (`0x2180..0x219F`), `WOTS_DIGITS` (`0x2400..0x2417`),
and `wotsCtr` slot `0x3358`. -/
def OutsideGrindMem (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) ∧
  (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) ∧
  (a.toNat < 0x2400 ∨ 0x2418 ≤ a.toNat) ∧
  a.toNat ≠ 0x3358

/-! #### Bit-level helpers for `wotsB0Lo`, `wotsB0Hi`, `wotsDigit`, and `wotsDigitSum` -/

private theorem srli60_eq_wotsB0Lo (dig : BitVec 256) :
    (dig.extractLsb' 0 64) >>> 60 = (wotsB0Lo dig).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wotsB0Lo, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h4 : i < 4
  · simp [h4, show 60 + i < 64 by omega]
  · have hge : ¬ (60 + i < 64) := by omega
    simp [h4, hge]

private theorem srli60_eq_wotsB0Hi (dig : BitVec 256) :
    (dig.extractLsb' 64 64) >>> 60 = (wotsB0Hi dig).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wotsB0Hi, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h4 : i < 4
  · simp [h4, show 60 + i < 64 by omega, show 64 + (60 + i) = 124 + i by omega]
  · have hge : ¬ (60 + i < 64) := by omega
    simp [h4, hge]

private theorem zeroExtend64_eq_zero_iff {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    x.zeroExtend 64 = 0#64 ↔ x = 0#n := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.zero_mod] at h'
    have hlt : x.toNat < 2 ^ 64 := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn)
    rw [Nat.mod_eq_of_lt hlt] at h'
    exact h'
  · intro h; subst h
    apply BitVec.eq_of_toNat_eq
    simp

private theorem and63_srli_lo (dig : BitVec 256) (j : Nat) (hj : j < 10) :
    ((dig.extractLsb' 0 64 >>> (6 * j)) &&& 63#64) = (wotsDigit dig ⟨j, by omega⟩).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wotsDigit, hj, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h6 : i < 6
  · have h63 : (63#64 : Word).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [h6, h63, show 6 * j + i < 64 by omega]
  · have h63 : (63#64 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 63 % 2 ^ 64 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ i)))
    simp [h6, h63]

private theorem and63_srli_hi (dig : BitVec 256) (j : Nat) (hj : j < 10) :
    ((dig.extractLsb' 64 64 >>> (6 * j)) &&& 63#64) =
      (wotsDigit dig ⟨10 + j, by omega⟩).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnot10 : ¬ (10 + j < 10) := by omega
  simp only [wotsDigit, hnot10, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, show 10 + j - 10 = j by omega]
  by_cases h6 : i < 6
  · have h63 : (63#64 : Word).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [h6, h63, show 6 * j + i < 64 by omega, show 64 + (6 * j + i) = 64 + 6 * j + i by omega]
  · have h63 : (63#64 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 63 % 2 ^ 64 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ i)))
    simp [h6, h63]

private theorem truncate8_zeroExtend64_bv6 (x : BitVec 6) :
    (x.zeroExtend 64).truncate 8 = x.zeroExtend 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

/-- Partial sum of `n` consecutive WOTS digits starting at `base`. -/
private def digitSumRange (dig : BitVec 256) (base : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digitSumRange dig base n +
      if h : base + n < 20 then (wotsDigit dig ⟨base + n, h⟩).toNat else 0

private theorem digitSumRange_le (dig : BitVec 256) (base : Nat) :
    ∀ n, digitSumRange dig base n ≤ 63 * n
  | 0 => Nat.zero_le _
  | n + 1 => by
      unfold digitSumRange
      have ih := digitSumRange_le dig base n
      split_ifs with h
      · have hlt : (wotsDigit dig ⟨base + n, h⟩).toNat < 64 := (wotsDigit dig _).isLt
        omega
      · omega

private theorem digitSumRange_total (dig : BitVec 256) :
    digitSumRange dig 0 10 + digitSumRange dig 10 10 = wotsDigitSum dig := by
  have hfin : List.finRange 20 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
       ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
       ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩] := by
    decide
  unfold wotsDigitSum
  rw [hfin]
  simp only [digitSumRange, List.foldl_cons, List.foldl_nil, Nat.zero_add,
    show 0 + 0 < 20 by decide, show 0 + 1 < 20 by decide, show 0 + 2 < 20 by decide,
    show 0 + 3 < 20 by decide, show 0 + 4 < 20 by decide, show 0 + 5 < 20 by decide,
    show 0 + 6 < 20 by decide, show 0 + 7 < 20 by decide, show 0 + 8 < 20 by decide,
    show 0 + 9 < 20 by decide, show 10 + 0 < 20 by decide, show 10 + 1 < 20 by decide,
    show 10 + 2 < 20 by decide, show 10 + 3 < 20 by decide, show 10 + 4 < 20 by decide,
    show 10 + 5 < 20 by decide, show 10 + 6 < 20 by decide, show 10 + 7 < 20 by decide,
    show 10 + 8 < 20 by decide, show 10 + 9 < 20 by decide, dite_true, Nat.reduceAdd]
  omega

private theorem digitSumRange_shift (dig : BitVec 256) (b : Nat) :
    ∀ k, digitSumRange dig b (k + 1) =
      (if h : b < 20 then (wotsDigit dig ⟨b, h⟩).toNat else 0) +
      digitSumRange dig (b + 1) k
  | 0 => by simp [digitSumRange]
  | k + 1 => by
      have ih := digitSumRange_shift dig b k
      change digitSumRange dig b (k + 1) +
        (if h : b + (k + 1) < 20 then (wotsDigit dig ⟨b + (k + 1), h⟩).toNat else 0) =
        (if h : b < 20 then (wotsDigit dig ⟨b, h⟩).toNat else 0) +
        (digitSumRange dig (b + 1) k +
          if h : b + 1 + k < 20 then (wotsDigit dig ⟨b + 1 + k, h⟩).toNat else 0)
      rw [ih, show b + 1 + k = b + (k + 1) by omega]
      omega

/-! #### Exact linear-DAG `Steps` lemmas for the two 10-iteration byte-unpack loops (`416..422` and `424..430`) -/

private theorem steps_grindUnpack0 (dig : BitVec 256) :
    ∀ (rem : Nat) (j : Nat) (accSum : Nat) (s : MachineState),
      j + (rem + 1) = 10 →
      accSum ≤ 63 * j →
      s.pc = pcAt IDX_grindUnpack0 →
      s.getReg t0 = (dig.extractLsb' 0 64) >>> (6 * j) →
      s.getReg t2 = BitVec.ofNat 64 accSum →
      s.getReg t3 = 0x2400#64 + BitVec.ofNat 64 j →
      s.getReg t4 = BitVec.ofNat 64 (rem + 1) →
      ∃ s',
        Steps signImage s (7 * (rem + 1)) (7 * (rem + 1)) s' ∧
        s'.pc = pcAt 523 ∧
        s'.getReg t1 = s.getReg t1 ∧
        s'.getReg t2 = BitVec.ofNat 64 (accSum + digitSumRange dig j (rem + 1)) ∧
        s'.getReg t3 = 0x240A#64 ∧
        s'.getReg t5 = s.getReg t5 ∧
        s'.getReg t6 = s.getReg t6 ∧
        s'.getReg ra = s.getReg ra ∧
        CalleeSavedEq s s' ∧
        (∀ i : Nat, j ≤ i → (hi : i < 10) →
          s'.getByte (0x2400#64 + BitVec.ofNat 64 i) =
            (wotsDigit dig ⟨i, by omega⟩).zeroExtend 8) ∧
        (∀ a : Word, a.toNat < 0x2400 + j ∨ 0x240A ≤ a.toNat →
          s'.getByte a = s.getByte a) ∧
        (∀ a : Word, (a.toNat < 0x2400 ∨ 0x2418 ≤ a.toNat) → s'.getMem a = s.getMem a)
  | rem, j, accSum, s, hjrem, hacc, hpc, ht0, ht2, ht3, ht4 => by
    have hj10 : j < 10 := by omega
    let dj := wotsDigit dig ⟨j, by omega⟩
    let d64 : Word := dj.zeroExtend 64
    let d8 : BitVec 8 := dj.zeroExtend 8
    let addr : Word := 0x2400#64 + BitVec.ofNat 64 j
    have hdj_lt : dj.toNat < 64 := dj.isLt
    have haddr_nat : addr.toNat = 0x2400 + j := by
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (0x2400 : Nat) % 2 ^ 64 = 0x2400 := by decide
      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    -- 416: andi a0 t0 63
    have hf0 : fetch signImage s = some (.base (.ANDI a0 t0 63#12)) :=
      fetch_sign (i := 516) hpc rfl
    have hdig_eq : (s.getReg t0 &&& signExtend12 63#12) = d64 := by
      have h63 : signExtend12 63#12 = 63#64 := by decide
      rw [h63, ht0]; exact and63_srli_lo dig j hj10
    set s1 := (s.setReg a0 d64).setPC (pcAt 517)
    have hst0 : Steps signImage s 1 1 s1 :=
      (step_andi hf0).of_state_eq (by rw [hdig_eq, hpc]; rfl)
    -- 417: sb t3 a0 0
    have hf1 : fetch signImage s1 = some (.base (.SB t3 a0 0#12)) :=
      fetch_sign (i := 517) rfl rfl
    have h1_t3 : s1.getReg t3 = addr := by
      simp only [s1, getReg_setPC, getReg_setReg_ne' (by decide : t3 ≠ a0), ht3]; rfl
    have h1_a0 : s1.getReg a0 = d64 := by rw [show s1.getReg a0 = (s.setReg a0 d64).getReg a0 from getReg_setPC, getReg_setReg_eq (by decide)]
    have h1_addr : s1.getReg t3 + signExtend12 0#12 = addr := by
      have h0 : signExtend12 0#12 = 0#64 := by decide
      rw [h1_t3, h0, BitVec.add_zero]
    have hsb_ok : (s1.getReg t3 + signExtend12 0#12).toNat + 1 ≤ MEMORY_BYTES := by
      rw [h1_addr, haddr_nat]; unfold MEMORY_BYTES; omega
    set s2 := (s1.setByte addr d8).setPC (pcAt 518)
    have hst1 : Steps signImage s1 1 1 s2 :=
      (step_sb hf1 hsb_ok).of_state_eq (by
        rw [h1_addr, h1_a0, truncate8_zeroExtend64_bv6]; rfl)
    -- 418: add t2 t2 a0
    have hf2 : fetch signImage s2 = some (.base (.ADD t2 t2 a0)) :=
      fetch_sign (i := 518) rfl rfl
    have h2_sum : s2.getReg t2 + s2.getReg a0 = BitVec.ofNat 64 (accSum + dj.toNat) := by
      have h2_t2 : s2.getReg t2 = BitVec.ofNat 64 accSum := by
        simp only [s2, s1, getReg_setPC, getReg_setByte, getReg_setReg_ne' (by decide : t2 ≠ a0), ht2]
      have h2_a0 : s2.getReg a0 = d64 := by
        simp only [s2, getReg_setPC, getReg_setByte, h1_a0]
      rw [h2_t2, h2_a0]
      apply BitVec.eq_of_toNat_eq
      simp only [d64, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show accSum < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show dj.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show accSum + dj.toNat < 2 ^ 64 by omega)]
    set s3 := (s2.setReg t2 (BitVec.ofNat 64 (accSum + dj.toNat))).setPC (pcAt 519)
    have hst2 : Steps signImage s2 1 1 s3 :=
      (step_add hf2).of_state_eq (by rw [h2_sum]; rfl)
    -- 419: srli t0 t0 6
    have hf3 : fetch signImage s3 = some (.base (.SRLI t0 t0 6#6)) :=
      fetch_sign (i := 519) rfl rfl
    have h3_srli : s3.getReg t0 >>> (6#6).toNat = (dig.extractLsb' 0 64) >>> (6 * (j + 1)) := by
      have h3_t0 : s3.getReg t0 = (dig.extractLsb' 0 64) >>> (6 * j) := by
        simp only [s3, s2, s1, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t0 ≠ t2), getReg_setReg_ne' (by decide : t0 ≠ a0), ht0]
      rw [h3_t0, show (6#6).toNat = 6 from rfl, ushiftRight_ushiftRight]
      congr 1
    set s4 := (s3.setReg t0 ((dig.extractLsb' 0 64) >>> (6 * (j + 1)))).setPC (pcAt 520)
    have hst3 : Steps signImage s3 1 1 s4 :=
      (step_srli hf3).of_state_eq (by rw [h3_srli]; rfl)
    -- 420: addi t3 t3 1
    have hf4 : fetch signImage s4 = some (.base (.ADDI t3 t3 0x1#12)) :=
      fetch_sign (i := 520) rfl rfl
    have h4_inc : s4.getReg t3 + signExtend12 0x1#12 = 0x2400#64 + BitVec.ofNat 64 (j + 1) := by
      have h4_t3 : s4.getReg t3 = addr := by
        simp only [s4, s3, s2, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t3 ≠ t0), getReg_setReg_ne' (by decide : t3 ≠ t2), h1_t3]
      rw [h4_t3, show signExtend12 0x1#12 = 1#64 by decide, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    set s5 := (s4.setReg t3 (0x2400#64 + BitVec.ofNat 64 (j + 1))).setPC (pcAt 521)
    have hst4 : Steps signImage s4 1 1 s5 :=
      (step_addi hf4).of_state_eq (by rw [h4_inc]; rfl)
    -- 421: addi t4 t4 0xFFF (-1)
    have hf5 : fetch signImage s5 = some (.base (.ADDI t4 t4 0xFFF#12)) :=
      fetch_sign (i := 521) rfl rfl
    have h5_dec : s5.getReg t4 + signExtend12 0xFFF#12 = BitVec.ofNat 64 rem := by
      have h5_t4 : s5.getReg t4 = BitVec.ofNat 64 (rem + 1) := by
        simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t4 ≠ t3), getReg_setReg_ne' (by decide : t4 ≠ t0),
          getReg_setReg_ne' (by decide : t4 ≠ t2), getReg_setReg_ne' (by decide : t4 ≠ a0), ht4]
      rw [h5_t4]
      apply BitVec.eq_of_toNat_eq
      have hneg : (signExtend12 0xFFF#12 : Word).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
      omega
    set s6 := (s5.setReg t4 (BitVec.ofNat 64 rem)).setPC (pcAt 522)
    have hst5 : Steps signImage s5 1 1 s6 :=
      (step_addi hf5).of_state_eq (by rw [h5_dec]; rfl)
    have hbody : Steps signImage s 6 6 s6 :=
      Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans hst5)))))
        (by decide) (by decide)
    -- O(1) linear register/memory properties of s6
    have hs6_other : ∀ (r : Reg), r ≠ t4 → r ≠ t3 → r ≠ t0 → r ≠ t2 → r ≠ a0 →
        s6.getReg r = s.getReg r := by
      intro r hr4 hr3 hr0 hr2 hra0
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setByte,
        getReg_setReg_ne' hr4, getReg_setReg_ne' hr3, getReg_setReg_ne' hr0,
        getReg_setReg_ne' hr2, getReg_setReg_ne' hra0]
    have hs6_t0 : s6.getReg t0 = (dig.extractLsb' 0 64) >>> (6 * (j + 1)) := by
      simp only [s6, s5, s4, getReg_setPC, getReg_setReg_ne' (by decide : t0 ≠ t4),
        getReg_setReg_ne' (by decide : t0 ≠ t3)]
      exact getReg_setReg_eq (by decide)
    have hs6_t2 : s6.getReg t2 = BitVec.ofNat 64 (accSum + dj.toNat) := by
      simp only [s6, s5, s4, s3, getReg_setPC, getReg_setReg_ne' (by decide : t2 ≠ t4),
        getReg_setReg_ne' (by decide : t2 ≠ t3), getReg_setReg_ne' (by decide : t2 ≠ t0)]
      exact getReg_setReg_eq (by decide)
    have hs6_t3 : s6.getReg t3 = 0x2400#64 + BitVec.ofNat 64 (j + 1) := by
      simp only [s6, s5, getReg_setPC, getReg_setReg_ne' (by decide : t3 ≠ t4)]
      exact getReg_setReg_eq (by decide)
    have hs6_t4 : s6.getReg t4 = BitVec.ofNat 64 rem := by
      rw [show s6.getReg t4 = (s5.setReg t4 (BitVec.ofNat 64 rem)).getReg t4 from getReg_setPC]
      exact getReg_setReg_eq (by decide)
    have hs6_cs : CalleeSavedEq s s6 :=
      ⟨hs6_other sp (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other gp (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s0 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x9 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x18 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x19 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x20 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x21 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x22 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s7 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s8 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s9 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s10 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s11 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    have hs6_byte_eq : s6.getByte addr = d8 := by
      simp only [s6, s5, s4, s3, s2, getByte_setPC, getByte_setReg, getByte_setByte_eq]
    have hs6_byte_ne : ∀ a : Word, a ≠ addr → s6.getByte a = s.getByte a := by
      intro a hne
      simp only [s6, s5, s4, s3, s2, s1, getByte_setPC, getByte_setReg, getByte_setByte_ne _ hne]
    have hs6_mem_out : ∀ a : Word, (a.toNat < 0x2400 ∨ 0x2418 ≤ a.toNat) → s6.getMem a = s.getMem a := by
      intro a ha
      have hne : alignToDword addr ≠ a := by
        intro heq; have hto := congrArg BitVec.toNat heq; rw [alignToDword_toNat, haddr_nat] at hto; omega
      simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg, getMem_setByte_of_align_ne _ hne]
    -- 422: bne t4 zero 0x1FE8 -> IDX_grindUnpack0 (416)
    have hf6 : fetch signImage s6 = some (.base (.BNE t4 zero 0x1FE8#13)) :=
      fetch_sign (i := 522) rfl rfl
    cases rem with
    | zero =>
      have hbeq : s6.getReg t4 = s6.getReg zero := by rw [hs6_t4, getReg_zero]
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt 523)) :=
        (step_bne_not_taken hf6 hbeq).of_state_eq rfl
      have hj9 : j = 9 := by omega
      have hsum_eq : digitSumRange dig j 1 = dj.toNat := by
        simp [digitSumRange, dj, show j < 20 by omega]
      refine ⟨s6.setPC (pcAt 523), Steps.of_eq (hbody.trans hbr) (by omega) (by omega),
        rfl, hs6_other t1 (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_,
        hs6_other t5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs6_other t6 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs6_other ra (by decide) (by decide) (by decide) (by decide) (by decide), hs6_cs, ?_, ?_, ?_⟩
      · simpa [hsum_eq] using hs6_t2
      · rw [show (s6.setPC (pcAt 523)).getReg t3 = s6.getReg t3 from rfl, hs6_t3, hj9]; decide
      · intro i hi1 hi2
        have hi9 : i = j := by omega
        subst hi9; exact hs6_byte_eq
      · intro a ha
        apply hs6_byte_ne
        intro heq; have hto := congrArg BitVec.toNat heq; rw [haddr_nat] at hto; omega
      · intro a ha; exact hs6_mem_out a ha
    | succ rem' =>
      have hne0 : s6.getReg t4 ≠ s6.getReg zero := by
        rw [hs6_t4, getReg_zero]
        intro h0; have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.mod_eq_of_lt (show rem' + 1 < 2 ^ 64 by omega)] at this
        omega
      have hpc_back : pcAt 522 + signExtend13 0x1FE8#13 = pcAt IDX_grindUnpack0 := by decide
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt IDX_grindUnpack0)) :=
        (step_bne_taken hf6 hne0).of_state_eq (by
          change s6.setPC (pcAt 522 + signExtend13 0x1FE8#13) = _; rw [hpc_back])
      set s7 := s6.setPC (pcAt IDX_grindUnpack0)
      have ⟨s', hrec, hpc', ht1', ht2', ht3', ht5', ht6', hra', hcs', hdigs', hbytes', hmem'⟩ :=
        steps_grindUnpack0 dig rem' (j + 1) (accSum + dj.toNat) s7
          (by omega) (by omega) rfl hs6_t0 hs6_t2 hs6_t3 hs6_t4
      have hsum_step : digitSumRange dig j (rem' + 2) =
          dj.toNat + digitSumRange dig (j + 1) (rem' + 1) := by
        have := digitSumRange_shift dig j (rem' + 1)
        simp only [show j < 20 by omega, dite_true] at this
        exact this
      refine ⟨s', Steps.of_eq ((hbody.trans hbr).trans hrec) (by omega) (by omega),
        hpc', ht1'.trans (hs6_other t1 (by decide) (by decide) (by decide) (by decide) (by decide)),
        ?_, ht3',
        ht5'.trans (hs6_other t5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        ht6'.trans (hs6_other t6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hra'.trans (hs6_other ra (by decide) (by decide) (by decide) (by decide) (by decide)),
        calleeSaved_trans hs6_cs hcs', ?_, ?_, ?_⟩
      · rw [ht2', hsum_step, Nat.add_assoc]
      · intro i hi1 hi2
        by_cases hij : i = j
        · subst hij
          rw [hbytes' addr (Or.inl (by rw [haddr_nat]; omega))]
          exact hs6_byte_eq
        · exact hdigs' i (by omega) hi2
      · intro a ha
        rw [hbytes' a (by omega)]
        exact hs6_byte_ne a (fun heq => by have := congrArg BitVec.toNat heq; rw [haddr_nat] at this; omega)
      · intro a ha
        exact (hmem' a ha).trans (hs6_mem_out a ha)

private theorem steps_grindUnpack1 (dig : BitVec 256) :
    ∀ (rem : Nat) (j : Nat) (accSum : Nat) (s : MachineState),
      j + (rem + 1) = 10 →
      accSum ≤ 63 * (10 + j) →
      s.pc = pcAt IDX_grindUnpack1 →
      s.getReg t1 = (dig.extractLsb' 64 64) >>> (6 * j) →
      s.getReg t2 = BitVec.ofNat 64 accSum →
      s.getReg t3 = 0x2400#64 + BitVec.ofNat 64 (10 + j) →
      s.getReg t4 = BitVec.ofNat 64 (rem + 1) →
      ∃ s',
        Steps signImage s (7 * (rem + 1)) (7 * (rem + 1)) s' ∧
        s'.pc = pcAt 531 ∧
        s'.getReg t2 = BitVec.ofNat 64 (accSum + digitSumRange dig (10 + j) (rem + 1)) ∧
        s'.getReg t5 = s.getReg t5 ∧
        s'.getReg t6 = s.getReg t6 ∧
        s'.getReg ra = s.getReg ra ∧
        CalleeSavedEq s s' ∧
        (∀ i : Nat, j ≤ i → (hi : i < 10) →
          s'.getByte (0x2400#64 + BitVec.ofNat 64 (10 + i)) =
            (wotsDigit dig ⟨10 + i, by omega⟩).zeroExtend 8) ∧
        (∀ a : Word, a.toNat < 0x2400 + 10 + j ∨ 0x2414 ≤ a.toNat →
          s'.getByte a = s.getByte a) ∧
        (∀ a : Word, (a.toNat < 0x2400 ∨ 0x2418 ≤ a.toNat) → s'.getMem a = s.getMem a)
  | rem, j, accSum, s, hjrem, hacc, hpc, ht1, ht2, ht3, ht4 => by
    have hj10 : j < 10 := by omega
    let dj := wotsDigit dig ⟨10 + j, by omega⟩
    let d64 : Word := dj.zeroExtend 64
    let d8 : BitVec 8 := dj.zeroExtend 8
    let addr : Word := 0x2400#64 + BitVec.ofNat 64 (10 + j)
    have hdj_lt : dj.toNat < 64 := dj.isLt
    have haddr_nat : addr.toNat = 0x2400 + 10 + j := by
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (0x2400 : Nat) % 2 ^ 64 = 0x2400 := by decide
      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- 424: andi a0 t1 63
    have hf0 : fetch signImage s = some (.base (.ANDI a0 t1 63#12)) :=
      fetch_sign (i := 524) hpc rfl
    have hdig_eq : (s.getReg t1 &&& signExtend12 63#12) = d64 := by
      have h63 : signExtend12 63#12 = 63#64 := by decide
      rw [h63, ht1]; exact and63_srli_hi dig j hj10
    set s1 := (s.setReg a0 d64).setPC (pcAt 525)
    have hst0 : Steps signImage s 1 1 s1 :=
      (step_andi hf0).of_state_eq (by rw [hdig_eq, hpc]; rfl)
    -- 425: sb t3 a0 0
    have hf1 : fetch signImage s1 = some (.base (.SB t3 a0 0#12)) :=
      fetch_sign (i := 525) rfl rfl
    have h1_t3 : s1.getReg t3 = addr := by
      simp only [s1, getReg_setPC, getReg_setReg_ne' (by decide : t3 ≠ a0), ht3]; rfl
    have h1_a0 : s1.getReg a0 = d64 := by rw [show s1.getReg a0 = (s.setReg a0 d64).getReg a0 from getReg_setPC, getReg_setReg_eq (by decide)]
    have h1_addr : s1.getReg t3 + signExtend12 0#12 = addr := by
      have h0 : signExtend12 0#12 = 0#64 := by decide
      rw [h1_t3, h0, BitVec.add_zero]
    have hsb_ok : (s1.getReg t3 + signExtend12 0#12).toNat + 1 ≤ MEMORY_BYTES := by
      rw [h1_addr, haddr_nat]; unfold MEMORY_BYTES; omega
    set s2 := (s1.setByte addr d8).setPC (pcAt 526)
    have hst1 : Steps signImage s1 1 1 s2 :=
      (step_sb hf1 hsb_ok).of_state_eq (by
        rw [h1_addr, h1_a0, truncate8_zeroExtend64_bv6]; rfl)
    -- 426: add t2 t2 a0
    have hf2 : fetch signImage s2 = some (.base (.ADD t2 t2 a0)) :=
      fetch_sign (i := 526) rfl rfl
    have h2_sum : s2.getReg t2 + s2.getReg a0 = BitVec.ofNat 64 (accSum + dj.toNat) := by
      have h2_t2 : s2.getReg t2 = BitVec.ofNat 64 accSum := by
        simp only [s2, s1, getReg_setPC, getReg_setByte, getReg_setReg_ne' (by decide : t2 ≠ a0), ht2]
      have h2_a0 : s2.getReg a0 = d64 := by
        simp only [s2, getReg_setPC, getReg_setByte, h1_a0]
      rw [h2_t2, h2_a0]
      apply BitVec.eq_of_toNat_eq
      simp only [d64, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show accSum < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show dj.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show accSum + dj.toNat < 2 ^ 64 by omega)]
    set s3 := (s2.setReg t2 (BitVec.ofNat 64 (accSum + dj.toNat))).setPC (pcAt 527)
    have hst2 : Steps signImage s2 1 1 s3 :=
      (step_add hf2).of_state_eq (by rw [h2_sum]; rfl)
    -- 427: srli t1 t1 6
    have hf3 : fetch signImage s3 = some (.base (.SRLI t1 t1 6#6)) :=
      fetch_sign (i := 527) rfl rfl
    have h3_srli : s3.getReg t1 >>> (6#6).toNat = (dig.extractLsb' 64 64) >>> (6 * (j + 1)) := by
      have h3_t1 : s3.getReg t1 = (dig.extractLsb' 64 64) >>> (6 * j) := by
        simp only [s3, s2, s1, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t1 ≠ t2), getReg_setReg_ne' (by decide : t1 ≠ a0), ht1]
      rw [h3_t1, show (6#6).toNat = 6 from rfl, ushiftRight_ushiftRight]
      congr 1
    set s4 := (s3.setReg t1 ((dig.extractLsb' 64 64) >>> (6 * (j + 1)))).setPC (pcAt 528)
    have hst3 : Steps signImage s3 1 1 s4 :=
      (step_srli hf3).of_state_eq (by rw [h3_srli]; rfl)
    -- 428: addi t3 t3 1
    have hf4 : fetch signImage s4 = some (.base (.ADDI t3 t3 0x1#12)) :=
      fetch_sign (i := 528) rfl rfl
    have h4_inc : s4.getReg t3 + signExtend12 0x1#12 = 0x2400#64 + BitVec.ofNat 64 (10 + (j + 1)) := by
      have h4_t3 : s4.getReg t3 = addr := by
        simp only [s4, s3, s2, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t3 ≠ t1), getReg_setReg_ne' (by decide : t3 ≠ t2), h1_t3]
      rw [h4_t3, show signExtend12 0x1#12 = 1#64 by decide, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
    set s5 := (s4.setReg t3 (0x2400#64 + BitVec.ofNat 64 (10 + (j + 1)))).setPC (pcAt 529)
    have hst4 : Steps signImage s4 1 1 s5 :=
      (step_addi hf4).of_state_eq (by rw [h4_inc]; rfl)
    -- 429: addi t4 t4 0xFFF (-1)
    have hf5 : fetch signImage s5 = some (.base (.ADDI t4 t4 0xFFF#12)) :=
      fetch_sign (i := 529) rfl rfl
    have h5_dec : s5.getReg t4 + signExtend12 0xFFF#12 = BitVec.ofNat 64 rem := by
      have h5_t4 : s5.getReg t4 = BitVec.ofNat 64 (rem + 1) := by
        simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t4 ≠ t3), getReg_setReg_ne' (by decide : t4 ≠ t1),
          getReg_setReg_ne' (by decide : t4 ≠ t2), getReg_setReg_ne' (by decide : t4 ≠ a0), ht4]
      rw [h5_t4]
      apply BitVec.eq_of_toNat_eq
      have hneg : (signExtend12 0xFFF#12 : Word).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
      omega
    set s6 := (s5.setReg t4 (BitVec.ofNat 64 rem)).setPC (pcAt 530)
    have hst5 : Steps signImage s5 1 1 s6 :=
      (step_addi hf5).of_state_eq (by rw [h5_dec]; rfl)
    have hbody : Steps signImage s 6 6 s6 :=
      Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans hst5)))))
        (by decide) (by decide)
    have hs6_other : ∀ (r : Reg), r ≠ t4 → r ≠ t3 → r ≠ t1 → r ≠ t2 → r ≠ a0 →
        s6.getReg r = s.getReg r := by
      intro r hr4 hr3 hr1 hr2 hra0
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setByte,
        getReg_setReg_ne' hr4, getReg_setReg_ne' hr3, getReg_setReg_ne' hr1,
        getReg_setReg_ne' hr2, getReg_setReg_ne' hra0]
    have hs6_t1 : s6.getReg t1 = (dig.extractLsb' 64 64) >>> (6 * (j + 1)) := by
      simp only [s6, s5, s4, getReg_setPC, getReg_setReg_ne' (by decide : t1 ≠ t4),
        getReg_setReg_ne' (by decide : t1 ≠ t3)]
      exact getReg_setReg_eq (by decide)
    have hs6_t2 : s6.getReg t2 = BitVec.ofNat 64 (accSum + dj.toNat) := by
      simp only [s6, s5, s4, s3, getReg_setPC, getReg_setReg_ne' (by decide : t2 ≠ t4),
        getReg_setReg_ne' (by decide : t2 ≠ t3), getReg_setReg_ne' (by decide : t2 ≠ t1)]
      exact getReg_setReg_eq (by decide)
    have hs6_t3 : s6.getReg t3 = 0x2400#64 + BitVec.ofNat 64 (10 + (j + 1)) := by
      simp only [s6, s5, getReg_setPC, getReg_setReg_ne' (by decide : t3 ≠ t4)]
      exact getReg_setReg_eq (by decide)
    have hs6_t4 : s6.getReg t4 = BitVec.ofNat 64 rem := by
      rw [show s6.getReg t4 = (s5.setReg t4 (BitVec.ofNat 64 rem)).getReg t4 from getReg_setPC]
      exact getReg_setReg_eq (by decide)
    have hs6_cs : CalleeSavedEq s s6 :=
      ⟨hs6_other sp (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other gp (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s0 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x9 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x18 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x19 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x20 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x21 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other Reg.x22 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s7 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s8 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s9 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s10 (by decide) (by decide) (by decide) (by decide) (by decide),
       hs6_other s11 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    have hs6_byte_eq : s6.getByte addr = d8 := by
      simp only [s6, s5, s4, s3, s2, getByte_setPC, getByte_setReg, getByte_setByte_eq]
    have hs6_byte_ne : ∀ a : Word, a ≠ addr → s6.getByte a = s.getByte a := by
      intro a hne
      simp only [s6, s5, s4, s3, s2, s1, getByte_setPC, getByte_setReg, getByte_setByte_ne _ hne]
    have hs6_mem_out : ∀ a : Word, (a.toNat < 0x2400 ∨ 0x2418 ≤ a.toNat) → s6.getMem a = s.getMem a := by
      intro a ha
      have hne : alignToDword addr ≠ a := by
        intro heq; have hto := congrArg BitVec.toNat heq; rw [alignToDword_toNat, haddr_nat] at hto; omega
      simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg, getMem_setByte_of_align_ne _ hne]
    -- 430: bne t4 zero 0x1FE8 -> IDX_grindUnpack1 (424)
    have hf6 : fetch signImage s6 = some (.base (.BNE t4 zero 0x1FE8#13)) :=
      fetch_sign (i := 530) rfl rfl
    cases rem with
    | zero =>
      have hbeq : s6.getReg t4 = s6.getReg zero := by rw [hs6_t4, getReg_zero]
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt 531)) :=
        (step_bne_not_taken hf6 hbeq).of_state_eq rfl
      have hsum_eq : digitSumRange dig (10 + j) 1 = dj.toNat := by
        simp [digitSumRange, dj, show 10 + j < 20 by omega]
      refine ⟨s6.setPC (pcAt 531), Steps.of_eq (hbody.trans hbr) (by omega) (by omega),
        rfl, ?_,
        hs6_other t5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs6_other t6 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs6_other ra (by decide) (by decide) (by decide) (by decide) (by decide), hs6_cs, ?_, ?_, ?_⟩
      · simpa [hsum_eq] using hs6_t2
      · intro i hi1 hi2
        have hi9 : i = j := by omega
        subst hi9; exact hs6_byte_eq
      · intro a ha
        apply hs6_byte_ne
        intro heq; have hto := congrArg BitVec.toNat heq; rw [haddr_nat] at hto; omega
      · intro a ha; exact hs6_mem_out a ha
    | succ rem' =>
      have hne0 : s6.getReg t4 ≠ s6.getReg zero := by
        rw [hs6_t4, getReg_zero]
        intro h0; have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.mod_eq_of_lt (show rem' + 1 < 2 ^ 64 by omega)] at this
        omega
      have hpc_back : pcAt 530 + signExtend13 0x1FE8#13 = pcAt IDX_grindUnpack1 := by decide
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt IDX_grindUnpack1)) :=
        (step_bne_taken hf6 hne0).of_state_eq (by
          change s6.setPC (pcAt 530 + signExtend13 0x1FE8#13) = _; rw [hpc_back])
      set s7 := s6.setPC (pcAt IDX_grindUnpack1)
      have ⟨s', hrec, hpc', ht2', ht5', ht6', hra', hcs', hdigs', hbytes', hmem'⟩ :=
        steps_grindUnpack1 dig rem' (j + 1) (accSum + dj.toNat) s7
          (by omega) (by omega) rfl hs6_t1 hs6_t2 hs6_t3 hs6_t4
      have hsum_step : digitSumRange dig (10 + j) (rem' + 2) =
          dj.toNat + digitSumRange dig (10 + (j + 1)) (rem' + 1) := by
        have := digitSumRange_shift dig (10 + j) (rem' + 1)
        simp only [show 10 + j < 20 by omega, dite_true, show 10 + j + 1 = 10 + (j + 1) by omega] at this
        exact this
      refine ⟨s', Steps.of_eq ((hbody.trans hbr).trans hrec) (by omega) (by omega),
        hpc', ?_,
        ht5'.trans (hs6_other t5 (by decide) (by decide) (by decide) (by decide) (by decide)),
        ht6'.trans (hs6_other t6 (by decide) (by decide) (by decide) (by decide) (by decide)),
        hra'.trans (hs6_other ra (by decide) (by decide) (by decide) (by decide) (by decide)),
        calleeSaved_trans hs6_cs hcs', ?_, ?_, ?_⟩
      · rw [ht2', hsum_step, Nat.add_assoc]
      · intro i hi1 hi2
        by_cases hij : i = j
        · subst hij
          rw [hbytes' addr (Or.inl (by rw [haddr_nat]; omega))]
          exact hs6_byte_eq
        · exact hdigs' i (by omega) hi2
      · intro a ha
        rw [hbytes' a (by omega)]
        exact hs6_byte_ne a (fun heq => by have := congrArg BitVec.toNat heq; rw [haddr_nat] at this; omega)
      · intro a ha
        exact (hmem' a ha).trans (hs6_mem_out a ha)

/-! #### Fast standalone register/memory projection lemmas for `blkGrind*` -/

private theorem blkGrindPreHash_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindPreHash.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindChk0_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindChk0.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindChk1_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindChk1.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindUnpackInit_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindUnpackInit.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindOk_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindOk.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindNext_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindNext.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindFail_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkGrindFail.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkGrindChk0_getMem (s : MachineState) (a : Word) :
    (blkGrindChk0.res.toState s).getMem a = s.getMem a := rfl

private theorem blkGrindChk1_getMem (s : MachineState) (a : Word) :
    (blkGrindChk1.res.toState s).getMem a = s.getMem a := rfl

private theorem blkGrindUnpackInit_getMem (s : MachineState) (a : Word) :
    (blkGrindUnpackInit.res.toState s).getMem a = s.getMem a := rfl

private theorem blkGrindChk0_regs (s : MachineState) :
    (blkGrindChk0.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkGrindChk0.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkGrindChk0.res.toState s).getReg t0 = s.getMem 0x2180#64 ∧
    (blkGrindChk0.res.toState s).getReg t1 = s.getMem 0x2188#64 ∧
    (blkGrindChk0.res.toState s).getReg t2 = s.getMem 0x2180#64 >>> 60 ∧
    (blkGrindChk0.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkGrindChk0.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkGrindChk0.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkGrindChk1_regs (s : MachineState) :
    (blkGrindChk1.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkGrindChk1.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkGrindChk1.res.toState s).getReg t0 = s.getReg t0 ∧
    (blkGrindChk1.res.toState s).getReg t1 = s.getReg t1 ∧
    (blkGrindChk1.res.toState s).getReg t2 = s.getReg t1 >>> 60 ∧
    (blkGrindChk1.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkGrindChk1.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkGrindChk1.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkGrindUnpackInit_regs (s : MachineState) :
    (blkGrindUnpackInit.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkGrindUnpackInit.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkGrindUnpackInit.res.toState s).getReg t0 = s.getReg t0 ∧
    (blkGrindUnpackInit.res.toState s).getReg t1 = s.getReg t1 ∧
    (blkGrindUnpackInit.res.toState s).getReg t2 = BitVec.ofNat 64 0 ∧
    (blkGrindUnpackInit.res.toState s).getReg t3 = 0x2400#64 + BitVec.ofNat 64 0 ∧
    (blkGrindUnpackInit.res.toState s).getReg t4 = BitVec.ofNat 64 10 ∧
    (blkGrindUnpackInit.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkGrindUnpackInit.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkGrindUnpackInit.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkGrindOk_regs (s : MachineState) :
    (blkGrindOk.res.toState s).getReg a0 = 1#64 ∧
    (blkGrindOk.res.toState s).getReg ra = s.getReg ra ∧
    (blkGrindOk.res.toState s).getMem 0x3358#64 = s.getReg t5 :=
  ⟨rfl, rfl, rfl⟩

/-! #### Worst-case step and cycle budgets for `procWotsGrind` -/

def S_GRIND_EXIT : Nat := 1 + blkGrindFail.res.steps + 1
def C_GRIND_EXIT : Nat := 1 + blkGrindFail.res.cycles + 1

def S_GRIND_ITER_MAX : Nat :=
  1 + blkGrindPreHash.res.steps + 1 + blkGrindChk0.res.steps + 1 +
  blkGrindChk1.res.steps + 1 + blkGrindUnpackInit.res.steps + 70 + 1 + 70 + 1 + 1 +
  blkGrindOk.res.steps + 1

def C_GRIND_ITER_MAX : Nat :=
  1 + blkGrindPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkGrindChk0.res.cycles + 1 +
  blkGrindChk1.res.cycles + 1 + blkGrindUnpackInit.res.cycles + 70 + 1 + 70 + 1 + 1 +
  blkGrindOk.res.cycles + 1

def S_WOTS_GRIND_LOOP_MAX (rem : Nat) : Nat := rem * S_GRIND_ITER_MAX + S_GRIND_EXIT
def C_WOTS_GRIND_LOOP_MAX (rem : Nat) : Nat := rem * C_GRIND_ITER_MAX + C_GRIND_EXIT

def S_WOTS_GRIND_MAX : Nat := blkGrindSetup.res.steps + S_WOTS_GRIND_LOOP_MAX T_WOTS
def C_WOTS_GRIND_MAX : Nat := blkGrindSetup.res.cycles + C_WOTS_GRIND_LOOP_MAX T_WOTS

/-- Exact refinement of `grindLoop` (`idx 400..439`) to `W3.Spec.wotsGrindLoop` for arbitrary
remaining iterations `rem` (`ctr + rem = T_WOTS`), tracking worst-case step/cycle bounds and exact
compression count `res.2` simultaneously. -/
theorem exec_wotsGrindLoop {α : Type} (layer : Fin 5) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16)
    (rem : Nat) :
    ∀ (ctr : Nat) (s : MachineState) (fuel : Nat)
      (k : Execution → α) (cont : Option (Bytes 3 × BitVec 256) × Nat → OracleComp HashSpec α),
      ctr + rem = T_WOTS →
      s.pc = pcAt IDX_grindLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg t5 = BitVec.ofNat 64 ctr →
      s.getReg t6 = BitVec.ofNat 64 T_WOTS →
      (s.getReg ra).toNat % 2 = 0 →
      s.getMem 0x2000#64 = hdrW0 TAG_DIGESTC (layerByte layer) (addr48 treeIdx) →
      s.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) 0 0 0 →
      s.getMem 0x2010#64 = lo64 msgRoot →
      s.getMem 0x2018#64 = hi64 msgRoot →
      s.getMem 0x2028#64 = 0#64 →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      (∀ (res : Option (Bytes 3 × BitVec 256) × Nat) (s' : MachineState)
          (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_WOTS_GRIND_LOOP_MAX rem →
        s'.pc = s.getReg ra →
        CalleeSavedEq s s' →
        (∀ a : Word, OutsideGrindMem a → s'.getMem a = s.getMem a) →
        (match res.1 with
          | none => s'.getReg a0 = 0#64
          | some (wotsCtr, dig) =>
              s'.getReg a0 = 1#64 ∧
              s'.getMem 0x3358#64 = wotsCtr.zeroExtend 64 ∧
              WotsDigitsLoaded dig s') →
        (fun r => k (r.charge cyc res.2)) <$> Riscv.execute signImage fuel' s' = cont res) →
      k <$> Riscv.execute signImage (fuel + S_WOTS_GRIND_LOOP_MAX rem) s =
        (wotsGrindLoop layer treeIdx leafIdx msgRoot rem ctr >>= cont) := by
  induction rem with
  | zero =>
    intro ctr s fuel k cont hsum hpc hgp hs11 ht5 ht6 hra hm0 hm1 hm2 hm3 hm5 hm6 hm7 hcont
    have hctr : ctr = T_WOTS := by omega
    subst hctr
    have hf_beq : fetch signImage s = some (.base (.BEQ t5 t6 0x98#13)) :=
      fetch_sign (i := 500) hpc rfl
    have hbeq_pc : pcAt 500 + signExtend13 0x98#13 = pcAt IDX_grindFail := by decide
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt IDX_grindFail)) :=
      (step_beq_taken hf_beq (by rw [ht5, ht6])).of_state_eq (by rw [hpc]; change s.setPC (pcAt 500 + signExtend13 0x98#13) = _; rw [hbeq_pc])
    set s1 := s.setPC (pcAt IDX_grindFail)
    have hblk := (pathRun_sound cfgNA signImage (pcAt 539) s1 10 (pcAt IDX_grindFail)
      stGpS11 blkGrindFail.res blkGrindFail (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s1 (pcAt IDX_grindFail) rfl hgp hs11] at hblk
    set s2 := blkGrindFail.res.toState s1
    have hf_ret : fetch signImage s2 = some (.base (.JALR zero ra 0#12)) :=
      fetch_sign (i := 539) rfl rfl
    have hret : Steps signImage s2 1 1 (s2.setPC (s.getReg ra)) :=
      (step_jalr hf_ret).of_state_eq (by
        have hra2 : s2.getReg ra = s.getReg ra := rfl
        simp only [setReg_zero, hra2, mask_even_ra _ hra])
    have hall : Steps signImage s S_GRIND_EXIT C_GRIND_EXIT (s2.setPC (s.getReg ra)) :=
      Steps.of_eq (hbeq.trans (hblk.trans hret)) rfl rfl
    simp only [S_WOTS_GRIND_LOOP_MAX, Nat.zero_mul, Nat.zero_add, wotsGrindLoop, pure_bind]
    rw [map_execute_steps hall fuel k]
    exact hcont (none, 0) (s2.setPC (s.getReg ra)) fuel C_GRIND_EXIT le_rfl (by simp [C_WOTS_GRIND_LOOP_MAX])
      rfl (blkGrindFail_cs s1 hgp hs11) (fun _ _ => rfl) rfl
  | succ rem ih =>
    intro ctr s fuel k cont hsum hpc hgp hs11 ht5 ht6 hra hm0 hm1 hm2 hm3 hm5 hm6 hm7 hcont
    have hctr_lt : ctr < T_WOTS := by omega
    have hctr_u24 : ctr < 2 ^ 24 := Nat.lt_trans hctr_lt (by decide : T_WOTS < 2 ^ 24)
    -- 400: beq t5 t6 -> NOT taken
    have hf_beq : fetch signImage s = some (.base (.BEQ t5 t6 0x98#13)) :=
      fetch_sign (i := 500) hpc rfl
    have hne : s.getReg t5 ≠ s.getReg t6 := by
      rw [ht5, ht6]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ctr < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show T_WOTS < 2 ^ 64 by unfold T_WOTS; decide)] at this
      omega
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt 501)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set s1 := s.setPC (pcAt 501)
    -- blkGrindPreHash (401..405 -> 406)
    have hblk1 := (pathRun_sound cfgNA signImage (pcAt 506) s1 10 (pcAt 501)
      stGpS11 blkGrindPreHash.res blkGrindPreHash (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s1 (pcAt 501) rfl hgp hs11] at hblk1
    set s2 := blkGrindPreHash.res.toState s1
    have h2_cs : CalleeSavedEq s s2 := blkGrindPreHash_cs s1 hgp hs11
    have h2_t5 : s2.getReg t5 = BitVec.ofNat 64 ctr := ht5
    have h2_t6 : s2.getReg t6 = BitVec.ofNat 64 T_WOTS := ht6
    have h2_ra : s2.getReg ra = s.getReg ra := rfl
    have h2_frame : ∀ a : Word, a.toNat ≠ 0x2020 → s2.getMem a = s.getMem a := by
      intro a ha
      refine Result.toState_getMem_frame blkGrindPreHash.res s1 a ?_
      intro p hp; simp only [blkGrindPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      intro heq; exact ha (by simpa [Addr.eval] using congrArg BitVec.toNat heq)
    have h2_m4 : s2.getMem 0x2020#64 = (BitVec.ofNat 24 ctr).zeroExtend 64 := by
      have hraw : s2.getMem 0x2020#64 = s.getReg t5 := rfl
      rw [hraw, ht5]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ctr < 2 ^ 64 by omega), Nat.mod_eq_of_lt hctr_u24]
    -- 406: ecall -> qDigestC
    have hf_ec : fetch signImage s2 = some (.base .ECALL) := fetch_sign (i := 506) rfl rfl
    have ht0_0 : s2.getReg .x5 = 0 := rfl
    have hv : hashArgumentsValid s2 = true := by
      simp only [hashArgumentsValid, show s2.getReg .x10 = 0x2000#64 from rfl,
        show s2.getReg .x11 = 64#64 from rfl, show s2.getReg .x12 = 0x2180#64 from rfl]; decide
    have hq_eq : hashInput s2 =
        qDigestC (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) msgRoot (BitVec.ofNat 24 ctr) := by
      have h10 : (s2.getReg .x10).toNat % 8 = 0 := by
        rw [show s2.getReg .x10 = 0x2000#64 from rfl]; decide
      rw [hashInput_eq_words s2 0 rfl (by decide) h10, show s2.getReg .x10 = 0x2000#64 from rfl]
      have hrw : s2.readWords 0x2000#64 8 =
          [ hdrW0 TAG_DIGESTC (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) 0 0 0,
            lo64 msgRoot, hi64 msgRoot,
            (BitVec.ofNat 24 ctr).zeroExtend 64, 0#64, 0#64, 0#64 ] := by
        simp only [MachineState.readWords]
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2000#64 (by decide)).trans hm0, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2008#64 (by decide)).trans hm1, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2010#64 (by decide)).trans hm2, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2018#64 (by decide)).trans hm3, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨h2_m4, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2028#64 (by decide)).trans hm5, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2030#64 (by decide)).trans hm6, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨(h2_frame 0x2038#64 (by decide)).trans hm7, rfl⟩
      rw [hrw]
      exact queryOfWords_qDigestC (layerByte layer) (addr48 treeIdx) (addr16 leafIdx)
        msgRoot (BitVec.ofNat 24 ctr)
    have hpre1 : Steps signImage s (1 + blkGrindPreHash.res.steps) (1 + blkGrindPreHash.res.cycles) s2 :=
      hbeq.trans hblk1
    have hfuel_split : fuel + S_WOTS_GRIND_LOOP_MAX (rem + 1) =
        ((fuel + S_WOTS_GRIND_LOOP_MAX rem + (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1))) + 1) +
        (1 + blkGrindPreHash.res.steps) := by
      simp only [S_WOTS_GRIND_LOOP_MAX, S_GRIND_ITER_MAX,
        show blkGrindPreHash.res.steps = 5 from rfl,
        show blkGrindChk0.res.steps = 3 from rfl,
        show blkGrindChk1.res.steps = 1 from rfl,
        show blkGrindUnpackInit.res.steps = 3 from rfl,
        show blkGrindOk.res.steps = 2 from rfl]
      ring
    rw [hfuel_split, map_execute_steps hpre1 _ k, map_execute_hash _ hf_ec ht0_0 hv, hq_eq]
    unfold wotsGrindLoop hashDigestC
    rw [bind_assoc]
    refine bind_congr fun dig => ?_
    rw [show (qDigestC (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) msgRoot
      (BitVec.ofNat 24 ctr)).blocks = 1 from blocks_qDigestC .., Nat.mul_one]
    set s3 := writeHash s2 dig
    have h3_pc : s3.pc = pcAt 507 := by rw [pc_writeHash]; rfl
    have h3_gp : s3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash s2 dig gp).trans rfl
    have h3_s11 : s3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash s2 dig s11).trans rfl
    have h3_t5 : s3.getReg t5 = BitVec.ofNat 64 ctr := (getReg_writeHash s2 dig t5).trans h2_t5
    have h3_t6 : s3.getReg t6 = BitVec.ofNat 64 T_WOTS := (getReg_writeHash s2 dig t6).trans h2_t6
    have h3_ra : s3.getReg ra = s.getReg ra := (getReg_writeHash s2 dig ra).trans h2_ra
    have h3_cs : CalleeSavedEq s s3 := calleeSaved_trans h2_cs (calleeSaved_writeHash s2 dig)
    have h3_w := getMem_writeHash_2180 s2 dig rfl
    have h3_frame : ∀ a : Word, (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) → s3.getMem a = s2.getMem a :=
      fun a ha => getMem_writeHash_2180_frame s2 dig a rfl ha
    -- Helper: jump to `grindNext` (`pcAt 533`), increment `t5`, recurse on `rem`
    have hnext : ∀ (sx : MachineState) (fuel_x cyc_x : Nat),
        wotsDigestGood dig = false →
        sx.pc = pcAt IDX_grindNext →
        sx.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        sx.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
        sx.getReg t5 = BitVec.ofNat 64 ctr →
        sx.getReg t6 = BitVec.ofNat 64 T_WOTS →
        sx.getReg ra = s.getReg ra →
        CalleeSavedEq s sx →
        (∀ a : Word, OutsideGrindMem a → sx.getMem a = s.getMem a) →
        sx.getMem 0x2000#64 = hdrW0 TAG_DIGESTC (layerByte layer) (addr48 treeIdx) →
        sx.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) 0 0 0 →
        sx.getMem 0x2010#64 = lo64 msgRoot →
        sx.getMem 0x2018#64 = hi64 msgRoot →
        sx.getMem 0x2028#64 = 0#64 →
        sx.getMem 0x2030#64 = 0#64 →
        sx.getMem 0x2038#64 = 0#64 →
        fuel + S_WOTS_GRIND_LOOP_MAX rem + blkGrindNext.res.steps ≤ fuel_x →
        cyc_x + blkGrindNext.res.cycles ≤ C_GRIND_ITER_MAX →
        (fun r => k (r.charge cyc_x 1)) <$> Riscv.execute signImage fuel_x sx =
          (if wotsDigestGood dig then
            pure (some (BitVec.ofNat 24 ctr, dig), 1)
          else do
            let (res, n) ← wotsGrindLoop layer treeIdx leafIdx msgRoot rem (ctr + 1)
            pure (res, n + 1)) >>= cont := by
      intro sx fuel_x cyc_x hbad hpcx hgpx hs11x ht5x ht6x hrax hcsx hmemx
        hm0x hm1x hm2x hm3x hm5x hm6x hm7x hfx hcx
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_grindLoop) sx 10 (pcAt IDX_grindNext)
        stGpS11 blkGrindNext.res blkGrindNext (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq sx (pcAt IDX_grindNext) hpcx hgpx hs11x] at hblkN
      set sn := blkGrindNext.res.toState sx
      have hn_t5 : sn.getReg t5 = BitVec.ofNat 64 (ctr + 1) := by
        have hraw : sn.getReg t5 = sx.getReg t5 + 1#64 := rfl
        rw [hraw, ht5x]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show ctr < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by decide),
          Nat.mod_eq_of_lt (show ctr + 1 < 2 ^ 64 by omega)]
      have hfuel_n : fuel_x = (fuel_x - blkGrindNext.res.steps - S_WOTS_GRIND_LOOP_MAX rem +
          S_WOTS_GRIND_LOOP_MAX rem) + blkGrindNext.res.steps := by omega
      rw [hfuel_n, map_execute_steps hblkN _ _]
      have hcs_n : CalleeSavedEq s sn := calleeSaved_trans hcsx (blkGrindNext_cs sx hgpx hs11x)
      exact ih (ctr + 1) sn (fuel_x - blkGrindNext.res.steps - S_WOTS_GRIND_LOOP_MAX rem)
        (fun r => k ((r.charge blkGrindNext.res.cycles 0).charge cyc_x 1))
        (fun p => cont (p.1, p.2 + 1))
        (by omega) rfl rfl rfl hn_t5 ht6x (by rw [show sn.getReg ra = sx.getReg ra from rfl, hrax]; exact hra)
        hm0x hm1x hm2x hm3x hm5x hm6x hm7x
        (fun res' s' fuel' cyc' hf' hcyc' hpc' hcs' hmem' hres' => by
          have hch : (fun r : Execution =>
              k (((r.charge cyc' res'.2).charge blkGrindNext.res.cycles 0).charge cyc_x 1)) =
              (fun r : Execution => k (r.charge (cyc' + blkGrindNext.res.cycles + cyc_x) (res'.2 + 1))) := by
            funext r; simp only [charge_charge]; congr 2 <;> ring
          rw [hch]
          have hcyc_tot : cyc' + blkGrindNext.res.cycles + cyc_x ≤ C_WOTS_GRIND_LOOP_MAX (rem + 1) := by
            simp only [C_WOTS_GRIND_LOOP_MAX, Nat.add_mul, Nat.one_mul] at hcyc' ⊢; omega
          exact hcont (res'.1, res'.2 + 1) s' fuel' (cyc' + blkGrindNext.res.cycles + cyc_x)
            (by omega) hcyc_tot (by rw [hpc']; exact hrax)
            (calleeSaved_trans hcs_n hcs')
            (fun a ha => (hmem' a ha).trans (hmemx a ha)) hres')
    -- Execute blkGrindChk0 (407..409 -> 410)
    have hblkC0 := (pathRun_sound cfgNA signImage (pcAt 510) s3 10 (pcAt 507)
      stGpS11 blkGrindChk0.res blkGrindChk0 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s3 (pcAt 507) h3_pc h3_gp h3_s11] at hblkC0
    set s4 := blkGrindChk0.res.toState s3
    have h4r := blkGrindChk0_regs s3
    have h4_t0 : s4.getReg t0 = dig.extractLsb' 0 64 := h4r.2.2.1.trans h3_w.1
    have h4_t1 : s4.getReg t1 = dig.extractLsb' 64 64 := h4r.2.2.2.1.trans h3_w.2.1
    have h4_t2 : s4.getReg t2 = (wotsB0Lo dig).zeroExtend 64 := by
      rw [h4r.2.2.2.2.1, h3_w.1]; exact srli60_eq_wotsB0Lo dig
    have h4_t5 : s4.getReg t5 = BitVec.ofNat 64 ctr := h4r.2.2.2.2.2.1.trans h3_t5
    have h4_t6 : s4.getReg t6 = BitVec.ofNat 64 T_WOTS := h4r.2.2.2.2.2.2.1.trans h3_t6
    have h4_ra : s4.getReg ra = s.getReg ra := h4r.2.2.2.2.2.2.2.trans h3_ra
    have h4_cs : CalleeSavedEq s s4 := calleeSaved_trans h3_cs (blkGrindChk0_cs s3 h3_gp h3_s11)
    have h4_mem : ∀ a : Word, OutsideGrindMem a → s4.getMem a = s.getMem a := by
      intro a ha
      rw [blkGrindChk0_getMem s3 a, h3_frame a ha.2.1, h2_frame a (by rcases ha.1 with h | h <;> omega)]
    have h4_hdr : s4.getMem 0x2000#64 = hdrW0 TAG_DIGESTC (layerByte layer) (addr48 treeIdx) ∧
        s4.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) 0 0 0 ∧
        s4.getMem 0x2010#64 = lo64 msgRoot ∧ s4.getMem 0x2018#64 = hi64 msgRoot ∧
        s4.getMem 0x2028#64 = 0#64 ∧ s4.getMem 0x2030#64 = 0#64 ∧ s4.getMem 0x2038#64 = 0#64 :=
      ⟨by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm0],
       by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm1],
       by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm2],
       by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm3],
       by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm5],
       by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm6],
       by rw [blkGrindChk0_getMem, h3_frame _ (Or.inl (by decide)), h2_frame _ (by decide), hm7]⟩
    -- 410: bne t2 zero 0x5C -> IDX_grindNext (433)
    have hf410 : fetch signImage s4 = some (.base (.BNE t2 zero 0x5C#13)) :=
      fetch_sign (i := 510) rfl rfl
    by_cases hb0 : wotsB0Lo dig = 0#4
    · -- b0Lo == 0: not taken -> 411
      have h4_z : s4.getReg t2 = s4.getReg zero := by
        rw [h4_t2, hb0, getReg_zero]; exact (zeroExtend64_eq_zero_iff (by decide) 0#4).mpr rfl
      have hbr0 : Steps signImage s4 1 1 (s4.setPC (pcAt 511)) :=
        (step_bne_not_taken hf410 h4_z).of_state_eq rfl
      set s5 := s4.setPC (pcAt 511)
      have hblkC1 := (pathRun_sound cfgNA signImage (pcAt 512) s5 10 (pcAt 511)
        stGpS11 blkGrindChk1.res blkGrindChk1 (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq s5 (pcAt 511) rfl h4r.1 h4r.2.1] at hblkC1
      set s6 := blkGrindChk1.res.toState s5
      have h6r := blkGrindChk1_regs s5
      have h6_t0 : s6.getReg t0 = dig.extractLsb' 0 64 := h6r.2.2.1.trans h4_t0
      have h6_t1 : s6.getReg t1 = dig.extractLsb' 64 64 := h6r.2.2.2.1.trans h4_t1
      have h6_t2 : s6.getReg t2 = (wotsB0Hi dig).zeroExtend 64 := by
        rw [h6r.2.2.2.2.1, show s5.getReg t1 = s4.getReg t1 from rfl, h4_t1]; exact srli60_eq_wotsB0Hi dig
      have h6_t5 : s6.getReg t5 = BitVec.ofNat 64 ctr := h6r.2.2.2.2.2.1.trans h4_t5
      have h6_t6 : s6.getReg t6 = BitVec.ofNat 64 T_WOTS := h6r.2.2.2.2.2.2.1.trans h4_t6
      have h6_ra : s6.getReg ra = s.getReg ra := h6r.2.2.2.2.2.2.2.trans h4_ra
      have h6_cs : CalleeSavedEq s s6 := calleeSaved_trans h4_cs (blkGrindChk1_cs s5 h4r.1 h4r.2.1)
      have hf412 : fetch signImage s6 = some (.base (.BNE t2 zero 0x54#13)) :=
        fetch_sign (i := 512) rfl rfl
      by_cases hb1 : wotsB0Hi dig = 0#4
      · -- b0Hi == 0: not taken -> 413 -> unpack0 -> unpack1 -> check sum == 660
        have h6_z : s6.getReg t2 = s6.getReg zero := by
          rw [h6_t2, hb1, getReg_zero]; exact (zeroExtend64_eq_zero_iff (by decide) 0#4).mpr rfl
        have hbr1 : Steps signImage s6 1 1 (s6.setPC (pcAt 513)) :=
          (step_bne_not_taken hf412 h6_z).of_state_eq rfl
        set s7 := s6.setPC (pcAt 513)
        have hblkUI := (pathRun_sound cfgNA signImage (pcAt IDX_grindUnpack0) s7 10 (pcAt 513)
          stGpS11 blkGrindUnpackInit.res blkGrindUnpackInit (by intro _ h; cases h)).1
        rw [stGpS11_toState_eq s7 (pcAt 513) rfl h6r.1 h6r.2.1] at hblkUI
        set s8 := blkGrindUnpackInit.res.toState s7
        have h8r := blkGrindUnpackInit_regs s7
        have h8_t0 : s8.getReg t0 = (dig.extractLsb' 0 64) >>> (6 * 0) := by
          rw [h8r.2.2.1, show s7.getReg t0 = s6.getReg t0 from rfl, h6_t0]; simp
        have h8_t1 : s8.getReg t1 = dig.extractLsb' 64 64 := h8r.2.2.2.1.trans h6_t1
        have h8_t2 : s8.getReg t2 = BitVec.ofNat 64 0 := h8r.2.2.2.2.1
        have h8_t3 : s8.getReg t3 = 0x2400#64 + BitVec.ofNat 64 0 := h8r.2.2.2.2.2.1
        have h8_t4 : s8.getReg t4 = BitVec.ofNat 64 10 := h8r.2.2.2.2.2.2.1
        have h8_t5 : s8.getReg t5 = BitVec.ofNat 64 ctr := h8r.2.2.2.2.2.2.2.1.trans h6_t5
        have h8_t6 : s8.getReg t6 = BitVec.ofNat 64 T_WOTS := h8r.2.2.2.2.2.2.2.2.1.trans h6_t6
        have h8_ra : s8.getReg ra = s.getReg ra := h8r.2.2.2.2.2.2.2.2.2.trans h6_ra
        have h8_cs : CalleeSavedEq s s8 := calleeSaved_trans h6_cs (blkGrindUnpackInit_cs s7 h6r.1 h6r.2.1)
        have h8_mem_eq : ∀ a : Word, s8.getMem a = s4.getMem a := fun a => by
          rw [blkGrindUnpackInit_getMem, getMem_setPC, blkGrindChk1_getMem, getMem_setPC]
        have ⟨s9, hu0, h9_pc, h9_t1, h9_t2, h9_t3, h9_t5, h9_t6, h9_ra, h9_cs, h9_digs, _, h9_mem⟩ :=
          steps_grindUnpack0 dig 9 0 0 s8 rfl (Nat.zero_le _) rfl h8_t0 h8_t2 h8_t3 h8_t4
        -- 423: addi t4 zero 10
        have hf423 : fetch signImage s9 = some (.base (.ADDI t4 zero 10#12)) :=
          fetch_sign (i := 523) h9_pc rfl
        set s10 := (s9.setReg t4 (BitVec.ofNat 64 10)).setPC (pcAt IDX_grindUnpack1)
        have hst423 : Steps signImage s9 1 1 s10 :=
          (step_addi hf423).of_state_eq (by rw [getReg_zero, h9_pc]; rfl)
        have h10_t1 : s10.getReg t1 = (dig.extractLsb' 64 64) >>> (6 * 0) := by
          simp only [s10, getReg_setPC, getReg_setReg_ne' (by decide : t1 ≠ t4), h9_t1, h8_t1]
          simp
        have h10_t2 : s10.getReg t2 = BitVec.ofNat 64 (digitSumRange dig 0 10) := by
          rw [show s10.getReg t2 = s9.getReg t2 from by rw [getReg_setPC, getReg_setReg_ne' (by decide)], h9_t2, Nat.zero_add]
        have h10_t3 : s10.getReg t3 = 0x2400#64 + BitVec.ofNat 64 (10 + 0) := by
          rw [show s10.getReg t3 = s9.getReg t3 from by rw [getReg_setPC, getReg_setReg_ne' (by decide)], h9_t3]; decide
        have h10_t4 : s10.getReg t4 = BitVec.ofNat 64 10 := by
          rw [show s10.getReg t4 = (s9.setReg t4 (BitVec.ofNat 64 10)).getReg t4 from getReg_setPC]
          exact getReg_setReg_eq (by decide)
        have h10_t5 : s10.getReg t5 = BitVec.ofNat 64 ctr := by
          simp only [s10, getReg_setPC, getReg_setReg_ne' (by decide : t5 ≠ t4), h9_t5, h8_t5]
        have h10_t6 : s10.getReg t6 = BitVec.ofNat 64 T_WOTS := by
          simp only [s10, getReg_setPC, getReg_setReg_ne' (by decide : t6 ≠ t4), h9_t6, h8_t6]
        have h10_ra : s10.getReg ra = s.getReg ra := by
          simp only [s10, getReg_setPC, getReg_setReg_ne' (by decide : ra ≠ t4), h9_ra, h8_ra]
        have h10_cs : CalleeSavedEq s9 s10 := calleeSaved_setReg_t4_setPC s9 _ _
        have ⟨s11_st, hu1, h11_pc, h11_t2, h11_t5, h11_t6, h11_ra, h11_cs, h11_digs, h11_bytes, h11_mem⟩ :=
          steps_grindUnpack1 dig 9 0 (digitSumRange dig 0 10) s10 rfl
            (by rw [Nat.add_zero]; exact digitSumRange_le dig 0 10) rfl h10_t1 h10_t2 h10_t3 h10_t4
        -- 431: addi t4 zero 660
        have hf431 : fetch signImage s11_st = some (.base (.ADDI t4 zero 0x29E#12)) :=
          fetch_sign (i := 531) h11_pc rfl
        set s12 := (s11_st.setReg t4 (BitVec.ofNat 64 WOTS_TARGET_SUM)).setPC (pcAt 532)
        have hst431 : Steps signImage s11_st 1 1 s12 :=
          (step_addi hf431).of_state_eq (by rw [getReg_zero, h11_pc]; rfl)
        have h12_t2 : s12.getReg t2 = BitVec.ofNat 64 (wotsDigitSum dig) := by
          rw [show s12.getReg t2 = s11_st.getReg t2 from by rw [getReg_setPC, getReg_setReg_ne' (by decide)], h11_t2, digitSumRange_total]
        have h12_t4 : s12.getReg t4 = BitVec.ofNat 64 WOTS_TARGET_SUM := by
          rw [show s12.getReg t4 = (s11_st.setReg t4 (BitVec.ofNat 64 WOTS_TARGET_SUM)).getReg t4 from getReg_setPC]
          exact getReg_setReg_eq (by decide)
        have h12_t5 : s12.getReg t5 = BitVec.ofNat 64 ctr := by
          simp only [s12, getReg_setPC, getReg_setReg_ne' (by decide : t5 ≠ t4), h11_t5, h10_t5]
        have h12_t6 : s12.getReg t6 = BitVec.ofNat 64 T_WOTS := by
          simp only [s12, getReg_setPC, getReg_setReg_ne' (by decide : t6 ≠ t4), h11_t6, h10_t6]
        have h12_ra : s12.getReg ra = s.getReg ra := by
          simp only [s12, getReg_setPC, getReg_setReg_ne' (by decide : ra ≠ t4), h11_ra, h10_ra]
        have h12_cs_step : CalleeSavedEq s11_st s12 := calleeSaved_setReg_t4_setPC s11_st _ _
        have h12_cs : CalleeSavedEq s s12 :=
          calleeSaved_trans (calleeSaved_trans (calleeSaved_trans (calleeSaved_trans h8_cs h9_cs) h10_cs) h11_cs) h12_cs_step
        have hsum_le : wotsDigitSum dig ≤ 1260 := by
          rw [← digitSumRange_total dig]
          exact Nat.add_le_add (digitSumRange_le dig 0 10) (digitSumRange_le dig 10 10)
        have hsteps_to_432 : Steps signImage s3
            (blkGrindChk0.res.steps + 1 + blkGrindChk1.res.steps + 1 +
              blkGrindUnpackInit.res.steps + 70 + 1 + 70 + 1)
            (blkGrindChk0.res.cycles + 1 + blkGrindChk1.res.cycles + 1 +
              blkGrindUnpackInit.res.cycles + 70 + 1 + 70 + 1) s12 :=
          Steps.of_eq
            (hblkC0.trans (hbr0.trans (hblkC1.trans (hbr1.trans (hblkUI.trans
              (hu0.trans (hst423.trans (hu1.trans hst431))))))))
            (by ring) (by ring)
        have h12_mem_out : ∀ a : Word, (a.toNat < 0x2400 ∨ 0x2418 ≤ a.toNat) → s12.getMem a = s4.getMem a := by
          intro a ha
          rw [show s12.getMem a = s11_st.getMem a from by simp only [s12, getMem_setPC, getMem_setReg],
            h11_mem a ha, show s10.getMem a = s9.getMem a from by simp only [s10, getMem_setPC, getMem_setReg],
            h9_mem a ha, h8_mem_eq a]
        have h12_mem : ∀ a : Word, OutsideGrindMem a → s12.getMem a = s.getMem a := by
          intro a ha
          exact (h12_mem_out a ha.2.2.1).trans (h4_mem a ha)
        have h12_hdr : s12.getMem 0x2000#64 = hdrW0 TAG_DIGESTC (layerByte layer) (addr48 treeIdx) ∧
            s12.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) 0 0 0 ∧
            s12.getMem 0x2010#64 = lo64 msgRoot ∧ s12.getMem 0x2018#64 = hi64 msgRoot ∧
            s12.getMem 0x2028#64 = 0#64 ∧ s12.getMem 0x2030#64 = 0#64 ∧ s12.getMem 0x2038#64 = 0#64 :=
          ⟨(h12_mem_out 0x2000#64 (Or.inl (by decide))).trans h4_hdr.1,
           (h12_mem_out 0x2008#64 (Or.inl (by decide))).trans h4_hdr.2.1,
           (h12_mem_out 0x2010#64 (Or.inl (by decide))).trans h4_hdr.2.2.1,
           (h12_mem_out 0x2018#64 (Or.inl (by decide))).trans h4_hdr.2.2.2.1,
           (h12_mem_out 0x2028#64 (Or.inl (by decide))).trans h4_hdr.2.2.2.2.1,
           (h12_mem_out 0x2030#64 (Or.inl (by decide))).trans h4_hdr.2.2.2.2.2.1,
           (h12_mem_out 0x2038#64 (Or.inl (by decide))).trans h4_hdr.2.2.2.2.2.2⟩
        have h12_digs : WotsDigitsLoaded dig s12 := by
          intro i
          by_cases hi10 : i.val < 10
          · have haddr_lt : (0x2400#64 + BitVec.ofNat 64 i.val : Word).toNat < 0x2400 + 10 + 0 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              have : (0x2400 : Nat) % 2 ^ 64 = 0x2400 := by decide
              rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hb_eq := h11_bytes _ (Or.inl haddr_lt)
            rw [show s12.getByte (0x2400#64 + BitVec.ofNat 64 i.val) =
                s11_st.getByte (0x2400#64 + BitVec.ofNat 64 i.val) from by
                  simp only [s12, getByte_setPC, getByte_setReg],
              hb_eq,
              show s10.getByte (0x2400#64 + BitVec.ofNat 64 i.val) =
                s9.getByte (0x2400#64 + BitVec.ofNat 64 i.val) from by
                  simp only [s10, getByte_setPC, getByte_setReg]]
            exact h9_digs i.val (Nat.zero_le _) hi10
          · have hsub := h11_digs (i.val - 10) (Nat.zero_le _) (by omega)
            have hi_eq : 10 + (i.val - 10) = i.val := by omega
            have hfin : (⟨10 + (i.val - 10), by omega⟩ : Fin 20) = i := Fin.ext hi_eq
            rw [hfin] at hsub
            rw [hi_eq] at hsub
            rw [show s12.getByte (0x2400#64 + BitVec.ofNat 64 i.val) =
                s11_st.getByte (0x2400#64 + BitVec.ofNat 64 i.val) from by
                  simp only [s12, getByte_setPC, getByte_setReg]]
            exact hsub
        have hf432 : fetch signImage s12 = some (.base (.BEQ t2 t4 0xC#13)) :=
          fetch_sign (i := 532) rfl rfl
        by_cases hsum_ok : wotsDigitSum dig = WOTS_TARGET_SUM
        · -- WIN! wotsDigestGood dig = true
          have hgood : wotsDigestGood dig = true := by
            simp only [wotsDigestGood, wotsB0Zero, hb0, hb1, hsum_ok, beq_self_eq_true, Bool.and_self]
          have hpc_ok : pcAt 532 + signExtend13 0xC#13 = pcAt IDX_grindOk := by decide
          have hbr_ok : Steps signImage s12 1 1 (s12.setPC (pcAt IDX_grindOk)) :=
            (step_beq_taken hf432 (by rw [h12_t2, h12_t4, hsum_ok])).of_state_eq
              (by change s12.setPC (pcAt 532 + signExtend13 0xC#13) = _; rw [hpc_ok])
          set s13 := s12.setPC (pcAt IDX_grindOk)
          have h13_gp : s13.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h12_cs.2.1.trans hgp
          have h13_s11 : s13.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
            h12_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11
          have hblkOk := (pathRun_sound cfgNA signImage (pcAt 537) s13 10 (pcAt IDX_grindOk)
            stGpS11 blkGrindOk.res blkGrindOk (by intro _ h; cases h)).1
          rw [stGpS11_toState_eq s13 (pcAt IDX_grindOk) rfl h13_gp h13_s11] at hblkOk
          set s14 := blkGrindOk.res.toState s13
          have hf437 : fetch signImage s14 = some (.base (.JALR zero ra 0#12)) :=
            fetch_sign (i := 537) rfl rfl
          have h14r := blkGrindOk_regs s13
          have h14_ra : s14.getReg ra = s.getReg ra := h14r.2.1.trans h12_ra
          have hret_ok : Steps signImage s14 1 1 (s14.setPC (s.getReg ra)) :=
            (step_jalr hf437).of_state_eq (by simp only [setReg_zero, h14_ra, mask_even_ra _ hra])
          have hwin_steps : Steps signImage s3
              (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1))
              (C_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES))
              (s14.setPC (s.getReg ra)) :=
            Steps.of_eq (hsteps_to_432.trans (hbr_ok.trans (hblkOk.trans hret_ok)))
              (by
                simp only [S_GRIND_ITER_MAX,
                  show blkGrindPreHash.res.steps = 5 from rfl,
                  show blkGrindChk0.res.steps = 3 from rfl,
                  show blkGrindChk1.res.steps = 1 from rfl,
                  show blkGrindUnpackInit.res.steps = 3 from rfl,
                  show blkGrindOk.res.steps = 2 from rfl])
              (by
                simp only [C_GRIND_ITER_MAX, ORACLE_QUERY_RISCV_CYCLES,
                  show blkGrindPreHash.res.cycles = 5 from rfl,
                  show blkGrindChk0.res.cycles = 3 from rfl,
                  show blkGrindChk1.res.cycles = 1 from rfl,
                  show blkGrindUnpackInit.res.cycles = 3 from rfl,
                  show blkGrindOk.res.cycles = 2 from rfl])
          rw [hgood, if_pos rfl, pure_bind]
          rw [map_execute_steps hwin_steps (fuel + S_WOTS_GRIND_LOOP_MAX rem)]
          have hch_win :
              (fun r : Execution =>
                k (((r.charge (C_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES)) 0).charge
                  ORACLE_QUERY_RISCV_CYCLES 1).charge (1 + blkGrindPreHash.res.cycles) 0)) =
              (fun r : Execution => k (r.charge C_GRIND_ITER_MAX 1)) := by
            funext r
            simp only [charge_charge]
            congr 2
          rw [hch_win]
          have h14_ctr : (s14.setPC (s.getReg ra)).getMem 0x3358#64 = (BitVec.ofNat 24 ctr).zeroExtend 64 := by
            rw [getMem_setPC, h14r.2.2, show s13.getReg t5 = BitVec.ofNat 64 ctr from h12_t5]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show ctr < 2 ^ 64 by omega), Nat.mod_eq_of_lt hctr_u24]
          have h14_frame : ∀ a : Word, a.toNat ≠ 0x3358 → s14.getMem a = s13.getMem a := by
            intro a ha
            refine Result.toState_getMem_frame blkGrindOk.res s13 a ?_
            intro p hp; simp only [blkGrindOk.res, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl
            intro heq; exact ha (by simpa [Addr.eval] using congrArg BitVec.toNat heq)
          have h14_digs : WotsDigitsLoaded dig (s14.setPC (s.getReg ra)) := by
            intro i
            have halign_ne : (alignToDword (0x2400#64 + BitVec.ofNat 64 i.val)).toNat ≠ 0x3358 := by
              rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              have h24 : (0x2400 : Nat) % 2 ^ 64 = 0x2400 := by decide
              have hi20 := i.isLt
              rw [h24, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hmem_eq : (s14.setPC (s.getReg ra)).getMem (alignToDword (0x2400#64 + BitVec.ofNat 64 i.val)) =
                s12.getMem (alignToDword (0x2400#64 + BitVec.ofNat 64 i.val)) :=
              h14_frame _ halign_ne
            change extractByte ((s14.setPC (s.getReg ra)).getMem _) _ = _
            rw [hmem_eq]; exact h12_digs i
          exact hcont (some (BitVec.ofNat 24 ctr, dig), 1) (s14.setPC (s.getReg ra))
            (fuel + S_WOTS_GRIND_LOOP_MAX rem) C_GRIND_ITER_MAX
            (Nat.le_add_right _ _) (by
              simp only [C_WOTS_GRIND_LOOP_MAX, Nat.add_mul, Nat.one_mul]
              exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
            rfl (calleeSaved_trans h12_cs (blkGrindOk_cs s13 h13_gp h13_s11))
            (fun a ha => (h14_frame a ha.2.2.2).trans (h12_mem a ha))
            ⟨h14r.1, h14_ctr, h14_digs⟩
        · -- sum ≠ 660: not taken -> IDX_grindNext (433)
          have hbad : wotsDigestGood dig = false := by
            simp only [wotsDigestGood, beq_false_of_ne hsum_ok, Bool.and_false]
          have hne_sum : s12.getReg t2 ≠ s12.getReg t4 := by
            rw [h12_t2, h12_t4]
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show wotsDigitSum dig < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show WOTS_TARGET_SUM < 2 ^ 64 by unfold WOTS_TARGET_SUM; decide)] at hto
            exact hsum_ok hto
          have hbr_no : Steps signImage s12 1 1 (s12.setPC (pcAt IDX_grindNext)) :=
            (step_beq_not_taken hf432 hne_sum).of_state_eq rfl
          have hst_no := hsteps_to_432.trans hbr_no
          have hfuel_no :
              fuel + S_WOTS_GRIND_LOOP_MAX rem + (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1)) =
              (fuel + S_WOTS_GRIND_LOOP_MAX rem + blkGrindNext.res.steps + 1) +
              (blkGrindChk0.res.steps + 1 + blkGrindChk1.res.steps + 1 +
                blkGrindUnpackInit.res.steps + 70 + 1 + 70 + 1 + 1) := by
            simp only [S_GRIND_ITER_MAX,
              show blkGrindPreHash.res.steps = 5 from rfl,
              show blkGrindChk0.res.steps = 3 from rfl,
              show blkGrindChk1.res.steps = 1 from rfl,
              show blkGrindUnpackInit.res.steps = 3 from rfl,
              show blkGrindOk.res.steps = 2 from rfl,
              show blkGrindNext.res.steps = 2 from rfl]
          rw [hfuel_no, map_execute_steps hst_no _ _]
          have hch_no :
              (fun r : Execution =>
                k (((r.charge (blkGrindChk0.res.cycles + 1 + blkGrindChk1.res.cycles + 1 +
                    blkGrindUnpackInit.res.cycles + 70 + 1 + 70 + 1 + 1) 0).charge
                  ORACLE_QUERY_RISCV_CYCLES 1).charge (1 + blkGrindPreHash.res.cycles) 0)) =
              (fun r : Execution =>
                k (r.charge (1 + blkGrindPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
                    blkGrindChk0.res.cycles + 1 + blkGrindChk1.res.cycles + 1 +
                    blkGrindUnpackInit.res.cycles + 70 + 1 + 70 + 1 + 1) 1)) := by
            funext r; simp only [charge_charge, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
          rw [hch_no]
          exact hnext (s12.setPC (pcAt IDX_grindNext))
            (fuel + S_WOTS_GRIND_LOOP_MAX rem + blkGrindNext.res.steps + 1) _ hbad rfl
            (h12_cs.2.1.trans hgp) (h12_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11)
            h12_t5 h12_t6 h12_ra h12_cs h12_mem
            h12_hdr.1 h12_hdr.2.1 h12_hdr.2.2.1 h12_hdr.2.2.2.1
            h12_hdr.2.2.2.2.1 h12_hdr.2.2.2.2.2.1 h12_hdr.2.2.2.2.2.2
            (Nat.le_succ _) (by
              simp only [C_GRIND_ITER_MAX, ORACLE_QUERY_RISCV_CYCLES,
                show blkGrindPreHash.res.cycles = 5 from rfl,
                show blkGrindChk0.res.cycles = 3 from rfl,
                show blkGrindChk1.res.cycles = 1 from rfl,
                show blkGrindUnpackInit.res.cycles = 3 from rfl,
                show blkGrindOk.res.cycles = 2 from rfl,
                show blkGrindNext.res.cycles = 2 from rfl]; decide)
      · -- b0Hi ≠ 0: taken -> IDX_grindNext (433)
        have hbad : wotsDigestGood dig = false := by
          simp only [wotsDigestGood, wotsB0Zero, beq_false_of_ne hb1, Bool.and_false, Bool.false_and]
        have h6_ne : s6.getReg t2 ≠ s6.getReg zero := by
          rw [h6_t2, getReg_zero]
          intro h0; exact hb1 ((zeroExtend64_eq_zero_iff (by decide) _).mp h0)
        have hpc_nx : pcAt 512 + signExtend13 0x54#13 = pcAt IDX_grindNext := by decide
        have hbr1 : Steps signImage s6 1 1 (s6.setPC (pcAt IDX_grindNext)) :=
          (step_bne_taken hf412 h6_ne).of_state_eq (by change s6.setPC (pcAt 512 + _) = _; rw [hpc_nx])
        have hst1 : Steps signImage s3
            (blkGrindChk0.res.steps + 1 + blkGrindChk1.res.steps + 1)
            (blkGrindChk0.res.cycles + 1 + blkGrindChk1.res.cycles + 1)
            (s6.setPC (pcAt IDX_grindNext)) :=
          Steps.of_eq (hblkC0.trans (hbr0.trans (hblkC1.trans hbr1))) (by ring) (by ring)
        have hfuel1 :
            fuel + S_WOTS_GRIND_LOOP_MAX rem + (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1)) =
            (fuel + S_WOTS_GRIND_LOOP_MAX rem + (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1) -
              (blkGrindChk0.res.steps + 1 + blkGrindChk1.res.steps + 1))) +
            (blkGrindChk0.res.steps + 1 + blkGrindChk1.res.steps + 1) := by
          simp only [S_GRIND_ITER_MAX,
            show blkGrindPreHash.res.steps = 5 from rfl,
            show blkGrindChk0.res.steps = 3 from rfl,
            show blkGrindChk1.res.steps = 1 from rfl,
            show blkGrindUnpackInit.res.steps = 3 from rfl,
            show blkGrindOk.res.steps = 2 from rfl]
        rw [hfuel1, map_execute_steps hst1 _ _]
        have hch1 :
            (fun r : Execution =>
              k (((r.charge (blkGrindChk0.res.cycles + 1 + blkGrindChk1.res.cycles + 1) 0).charge
                ORACLE_QUERY_RISCV_CYCLES 1).charge (1 + blkGrindPreHash.res.cycles) 0)) =
            (fun r : Execution =>
              k (r.charge (1 + blkGrindPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
                blkGrindChk0.res.cycles + 1 + blkGrindChk1.res.cycles + 1) 1)) := by
          funext r; simp only [charge_charge, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
        rw [hch1]
        have h6_mem_eq : ∀ a : Word, s6.getMem a = s4.getMem a := fun a => by
          rw [blkGrindChk1_getMem, getMem_setPC]
        exact hnext (s6.setPC (pcAt IDX_grindNext)) _ _ hbad rfl h6r.1 h6r.2.1 h6_t5 h6_t6 h6_ra h6_cs
          (fun a ha => by rw [getMem_setPC, h6_mem_eq a]; exact h4_mem a ha)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.1)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.2.1)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.2.2.1)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.2.2.2.1)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.2.2.2.2.1)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.2.2.2.2.2.1)
          (by rw [getMem_setPC, h6_mem_eq]; exact h4_hdr.2.2.2.2.2.2)
          (by
            simp only [S_GRIND_ITER_MAX,
              show blkGrindPreHash.res.steps = 5 from rfl,
              show blkGrindChk0.res.steps = 3 from rfl,
              show blkGrindChk1.res.steps = 1 from rfl,
              show blkGrindUnpackInit.res.steps = 3 from rfl,
              show blkGrindOk.res.steps = 2 from rfl,
              show blkGrindNext.res.steps = 2 from rfl]; exact Nat.add_le_add_left (by decide) _)
          (by
            simp only [C_GRIND_ITER_MAX, ORACLE_QUERY_RISCV_CYCLES,
              show blkGrindPreHash.res.cycles = 5 from rfl,
              show blkGrindChk0.res.cycles = 3 from rfl,
              show blkGrindChk1.res.cycles = 1 from rfl,
              show blkGrindUnpackInit.res.cycles = 3 from rfl,
              show blkGrindOk.res.cycles = 2 from rfl,
              show blkGrindNext.res.cycles = 2 from rfl]; decide)
    · -- b0Lo ≠ 0: taken -> IDX_grindNext (433)
      have hbad : wotsDigestGood dig = false := by
        simp only [wotsDigestGood, wotsB0Zero, beq_false_of_ne hb0, Bool.false_and]
      have h4_ne : s4.getReg t2 ≠ s4.getReg zero := by
        rw [h4_t2, getReg_zero]
        intro h0; exact hb0 ((zeroExtend64_eq_zero_iff (by decide) _).mp h0)
      have hpc_nx : pcAt 510 + signExtend13 0x5C#13 = pcAt IDX_grindNext := by decide
      have hbr0 : Steps signImage s4 1 1 (s4.setPC (pcAt IDX_grindNext)) :=
        (step_bne_taken hf410 h4_ne).of_state_eq (by change s4.setPC (pcAt 510 + _) = _; rw [hpc_nx])
      have hst0 := hblkC0.trans hbr0
      have hfuel0 :
          fuel + S_WOTS_GRIND_LOOP_MAX rem + (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1)) =
          (fuel + S_WOTS_GRIND_LOOP_MAX rem + (S_GRIND_ITER_MAX - (1 + blkGrindPreHash.res.steps + 1) -
            (blkGrindChk0.res.steps + 1))) +
          (blkGrindChk0.res.steps + 1) := by
        simp only [S_GRIND_ITER_MAX,
          show blkGrindPreHash.res.steps = 5 from rfl,
          show blkGrindChk0.res.steps = 3 from rfl,
          show blkGrindChk1.res.steps = 1 from rfl,
          show blkGrindUnpackInit.res.steps = 3 from rfl,
          show blkGrindOk.res.steps = 2 from rfl]
      rw [hfuel0, map_execute_steps hst0 _ _]
      have hch0 :
          (fun r : Execution =>
            k (((r.charge (blkGrindChk0.res.cycles + 1) 0).charge
              ORACLE_QUERY_RISCV_CYCLES 1).charge (1 + blkGrindPreHash.res.cycles) 0)) =
          (fun r : Execution =>
            k (r.charge (1 + blkGrindPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
              blkGrindChk0.res.cycles + 1) 1)) := by
        funext r; simp only [charge_charge, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
      rw [hch0]
      exact hnext (s4.setPC (pcAt IDX_grindNext)) _ _ hbad rfl h4r.1 h4r.2.1 h4_t5 h4_t6 h4_ra h4_cs h4_mem
        h4_hdr.1 h4_hdr.2.1 h4_hdr.2.2.1 h4_hdr.2.2.2.1
        h4_hdr.2.2.2.2.1 h4_hdr.2.2.2.2.2.1 h4_hdr.2.2.2.2.2.2
        (by
          simp only [S_GRIND_ITER_MAX,
            show blkGrindPreHash.res.steps = 5 from rfl,
            show blkGrindChk0.res.steps = 3 from rfl,
            show blkGrindChk1.res.steps = 1 from rfl,
            show blkGrindUnpackInit.res.steps = 3 from rfl,
            show blkGrindOk.res.steps = 2 from rfl,
            show blkGrindNext.res.steps = 2 from rfl]; exact Nat.add_le_add_left (by decide) _)
        (by
          simp only [C_GRIND_ITER_MAX, ORACLE_QUERY_RISCV_CYCLES,
            show blkGrindPreHash.res.cycles = 5 from rfl,
            show blkGrindChk0.res.cycles = 3 from rfl,
            show blkGrindChk1.res.cycles = 1 from rfl,
            show blkGrindUnpackInit.res.cycles = 3 from rfl,
            show blkGrindOk.res.cycles = 2 from rfl,
            show blkGrindNext.res.cycles = 2 from rfl]; decide)

/-- **Top-level `procWotsGrind` (`idx 387..439`) refinement to `W3.Spec.wotsGrind`.** -/
theorem exec_wotsGrind {α : Type} (layer : Fin 5) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16)
    (hleaf : leafIdx < 2 ^ 16)
    (s : MachineState) (fuel : Nat)
    (k : Execution → α) (cont : Option (Bytes 3 × BitVec 256) × Nat → OracleComp HashSpec α)
    (hpc : s.pc = pcAt IDX_procWotsGrind)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = w0Base layer treeIdx)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 leafIdx)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hmr0 : s.getMem 0x3340#64 = lo64 msgRoot)
    (hmr1 : s.getMem 0x3348#64 = hi64 msgRoot)
    (hcont : ∀ (res : Option (Bytes 3 × BitVec 256) × Nat) (s' : MachineState)
        (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_WOTS_GRIND_MAX →
      s'.pc = s.getReg ra →
      CalleeSavedEq s s' →
      (∀ a : Word, OutsideGrindMem a → s'.getMem a = s.getMem a) →
      (match res.1 with
        | none => s'.getReg a0 = 0#64
        | some (wotsCtr, dig) =>
            s'.getReg a0 = 1#64 ∧
            s'.getMem 0x3358#64 = wotsCtr.zeroExtend 64 ∧
            WotsDigitsLoaded dig s') →
      (fun r => k (r.charge cyc res.2)) <$> Riscv.execute signImage fuel' s' = cont res) :
    k <$> Riscv.execute signImage (fuel + S_WOTS_GRIND_MAX) s =
      (wotsGrind layer treeIdx leafIdx msgRoot >>= cont) := by
  have hblk := (pathRun_sound cfgNA signImage (pcAt IDX_grindLoop) s 20 (pcAt IDX_procWotsGrind)
    stGpS11 blkGrindSetup.res blkGrindSetup (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_procWotsGrind) hpc hgp hs11] at hblk
  set s1 := blkGrindSetup.res.toState s
  have h1_t5 : s1.getReg t5 = BitVec.ofNat 64 0 := rfl
  have h1_t6 : s1.getReg t6 = BitVec.ofNat 64 T_WOTS := by
    change ((BitVec.ofNat 64 (0x727 * 4096) : Word) + signExtend12 0xE0#12) = _
    decide
  have h1_m0 : s1.getMem 0x2000#64 = hdrW0 TAG_DIGESTC (layerByte layer) (addr48 treeIdx) := by
    change s.getReg s10 ||| 7#64 = _; rw [hs10]; exact w0Base_or_tag layer treeIdx TAG_DIGESTC
  have h1_m1 : s1.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) 0 0 0 := by
    change s.getReg a0 = _; rw [ha0]; exact w1_1_eq leafIdx hleaf
  have h1_m2 : s1.getMem 0x2010#64 = lo64 msgRoot := by
    change s.getMem 0x3340#64 = _; exact hmr0
  have h1_m3 : s1.getMem 0x2018#64 = hi64 msgRoot := by
    change s.getMem 0x3348#64 = _; exact hmr1
  have h1_m5 : s1.getMem 0x2028#64 = 0#64 := rfl
  have h1_m6 : s1.getMem 0x2030#64 = 0#64 := rfl
  have h1_m7 : s1.getMem 0x2038#64 = 0#64 := rfl
  have h1_frame : ∀ a : Word, OutsideGrindMem a → s1.getMem a = s.getMem a := by
    intro a ha
    refine Result.toState_getMem_frame blkGrindSetup.res s a ?_
    intro p hp; simp only [blkGrindSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro heq; have hto := congrArg BitVec.toNat heq
      simp only [Addr.eval, BitVec.toNat_ofNat] at hto
      rcases ha.1 with h | h <;> omega
  have h1_cs : CalleeSavedEq s s1 :=
    ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩
  rw [show fuel + S_WOTS_GRIND_MAX = (fuel + S_WOTS_GRIND_LOOP_MAX T_WOTS) + blkGrindSetup.res.steps by
    unfold S_WOTS_GRIND_MAX; omega, map_execute_steps hblk _ k]
  exact exec_wotsGrindLoop layer treeIdx leafIdx msgRoot T_WOTS 0 s1 fuel
    (fun r => k (r.charge blkGrindSetup.res.cycles 0)) cont
    (Nat.zero_add T_WOTS) rfl rfl rfl h1_t5 h1_t6 hra
    h1_m0 h1_m1 h1_m2 h1_m3 h1_m5 h1_m6 h1_m7
    (fun res s' fuel' cyc hf' hcyc' hpc' hcs' hmem' hres' => by
      have hch : (fun r : Execution => k ((r.charge cyc res.2).charge blkGrindSetup.res.cycles 0)) =
          (fun r : Execution => k (r.charge (cyc + blkGrindSetup.res.cycles) res.2)) := by
        funext r; simp only [charge_charge]; congr 2 <;> ring
      rw [hch]
      exact hcont res s' fuel' (cyc + blkGrindSetup.res.cycles) hf'
        (by unfold C_WOTS_GRIND_MAX; omega) hpc' (calleeSaved_trans h1_cs hcs')
        (fun a ha => (hmem' a ha).trans (h1_frame a ha)) hres')



end ShrincsGolfCandidate.W3.Ref.SignWotsGrind
