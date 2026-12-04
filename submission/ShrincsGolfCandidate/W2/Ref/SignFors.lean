import ShrincsGolfCandidate.W2.Ref.SignBlocks

/-!
# Wave 2 Sign Sub-Refinements: `exec_wotsGrind` and `exec_forsTree` (`SignFors`)

Proves exact RV64IM refinement and worst-case step/cycle bounds on `W2.Prog.Sign.signImage` for:
1. **`procWotsGrind` (`idx 361..413`)** ↔ `W2.Spec.wotsGrind`:
   Unpacks the 20 6-bit digits into `WOTS_DIGITS` (`0x2400..0x2413`) and stores `wotsCtr` at
   `0x3358`, returning `a0 = 1` on `some` and `a0 = 0` on `none`.
2. **`procForsTree` (`idx 198..360`)** ↔ `W2.Spec.forsTree`:
   Symbolic height `h ≤ 13`, harvesting `skVal` at `0x3200..0x320F` and `auth[j]` at
   `0x3210 + 16*j` when `targetLeaf` lies in the subtree, leaving `[0x3200..0x3300)` untouched
   otherwise.
-/

namespace ShrincsGolfCandidate.W2.Ref.SignFors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks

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

/-! ### 2. `procWotsGrind` (`idx 361..413`) exact refinement to `W2.Spec.wotsGrind` -/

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
        s'.pc = pcAt 390 ∧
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
    -- 390: andi a0 t0 63
    have hf0 : fetch signImage s = some (.base (.ANDI a0 t0 63#12)) :=
      fetch_sign (i := 383) hpc rfl
    have hdig_eq : (s.getReg t0 &&& signExtend12 63#12) = d64 := by
      have h63 : signExtend12 63#12 = 63#64 := by decide
      rw [h63, ht0]; exact and63_srli_lo dig j hj10
    set s1 := (s.setReg a0 d64).setPC (pcAt 384)
    have hst0 : Steps signImage s 1 1 s1 :=
      (step_andi hf0).of_state_eq (by rw [hdig_eq, hpc]; rfl)
    -- 391: sb t3 a0 0
    have hf1 : fetch signImage s1 = some (.base (.SB t3 a0 0#12)) :=
      fetch_sign (i := 384) rfl rfl
    have h1_t3 : s1.getReg t3 = addr := by
      simp only [s1, getReg_setPC, getReg_setReg_ne' (by decide : t3 ≠ a0), ht3]; rfl
    have h1_a0 : s1.getReg a0 = d64 := by rw [show s1.getReg a0 = (s.setReg a0 d64).getReg a0 from getReg_setPC, getReg_setReg_eq (by decide)]
    have h1_addr : s1.getReg t3 + signExtend12 0#12 = addr := by
      have h0 : signExtend12 0#12 = 0#64 := by decide
      rw [h1_t3, h0, BitVec.add_zero]
    have hsb_ok : (s1.getReg t3 + signExtend12 0#12).toNat + 1 ≤ MEMORY_BYTES := by
      rw [h1_addr, haddr_nat]; unfold MEMORY_BYTES; omega
    set s2 := (s1.setByte addr d8).setPC (pcAt 385)
    have hst1 : Steps signImage s1 1 1 s2 :=
      (step_sb hf1 hsb_ok).of_state_eq (by
        rw [h1_addr, h1_a0, truncate8_zeroExtend64_bv6]; rfl)
    -- 392: add t2 t2 a0
    have hf2 : fetch signImage s2 = some (.base (.ADD t2 t2 a0)) :=
      fetch_sign (i := 385) rfl rfl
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
    set s3 := (s2.setReg t2 (BitVec.ofNat 64 (accSum + dj.toNat))).setPC (pcAt 386)
    have hst2 : Steps signImage s2 1 1 s3 :=
      (step_add hf2).of_state_eq (by rw [h2_sum]; rfl)
    -- 393: srli t0 t0 6
    have hf3 : fetch signImage s3 = some (.base (.SRLI t0 t0 6#6)) :=
      fetch_sign (i := 386) rfl rfl
    have h3_srli : s3.getReg t0 >>> (6#6).toNat = (dig.extractLsb' 0 64) >>> (6 * (j + 1)) := by
      have h3_t0 : s3.getReg t0 = (dig.extractLsb' 0 64) >>> (6 * j) := by
        simp only [s3, s2, s1, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t0 ≠ t2), getReg_setReg_ne' (by decide : t0 ≠ a0), ht0]
      rw [h3_t0, show (6#6).toNat = 6 from rfl, ushiftRight_ushiftRight]
      congr 1
    set s4 := (s3.setReg t0 ((dig.extractLsb' 0 64) >>> (6 * (j + 1)))).setPC (pcAt 387)
    have hst3 : Steps signImage s3 1 1 s4 :=
      (step_srli hf3).of_state_eq (by rw [h3_srli]; rfl)
    -- 394: addi t3 t3 1
    have hf4 : fetch signImage s4 = some (.base (.ADDI t3 t3 0x1#12)) :=
      fetch_sign (i := 387) rfl rfl
    have h4_inc : s4.getReg t3 + signExtend12 0x1#12 = 0x2400#64 + BitVec.ofNat 64 (j + 1) := by
      have h4_t3 : s4.getReg t3 = addr := by
        simp only [s4, s3, s2, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t3 ≠ t0), getReg_setReg_ne' (by decide : t3 ≠ t2), h1_t3]
      rw [h4_t3, show signExtend12 0x1#12 = 1#64 by decide, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    set s5 := (s4.setReg t3 (0x2400#64 + BitVec.ofNat 64 (j + 1))).setPC (pcAt 388)
    have hst4 : Steps signImage s4 1 1 s5 :=
      (step_addi hf4).of_state_eq (by rw [h4_inc]; rfl)
    -- 395: addi t4 t4 0xFFF (-1)
    have hf5 : fetch signImage s5 = some (.base (.ADDI t4 t4 0xFFF#12)) :=
      fetch_sign (i := 388) rfl rfl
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
    set s6 := (s5.setReg t4 (BitVec.ofNat 64 rem)).setPC (pcAt 389)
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
    -- 396: bne t4 zero 0x1FE8 -> IDX_grindUnpack0 (390)
    have hf6 : fetch signImage s6 = some (.base (.BNE t4 zero 0x1fe8#13)) :=
      fetch_sign (i := 389) rfl rfl
    cases rem with
    | zero =>
      have hbeq : s6.getReg t4 = s6.getReg zero := by rw [hs6_t4, getReg_zero]
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt 390)) :=
        (step_bne_not_taken hf6 hbeq).of_state_eq rfl
      have hj9 : j = 9 := by omega
      have hsum_eq : digitSumRange dig j 1 = dj.toNat := by
        simp [digitSumRange, dj, show j < 20 by omega]
      refine ⟨s6.setPC (pcAt 390), Steps.of_eq (hbody.trans hbr) (by omega) (by omega),
        rfl, hs6_other t1 (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_,
        hs6_other t5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs6_other t6 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs6_other ra (by decide) (by decide) (by decide) (by decide) (by decide), hs6_cs, ?_, ?_, ?_⟩
      · simpa [hsum_eq] using hs6_t2
      · rw [show (s6.setPC (pcAt 390)).getReg t3 = s6.getReg t3 from rfl, hs6_t3, hj9]; decide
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
      have hpc_back : pcAt 389 + signExtend13 0x1fe8#13 = pcAt IDX_grindUnpack0 := by decide
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt IDX_grindUnpack0)) :=
        (step_bne_taken hf6 hne0).of_state_eq (by
          change s6.setPC (pcAt 389 + signExtend13 0x1fe8#13) = _; rw [hpc_back])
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
        s'.pc = pcAt 398 ∧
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
    -- 398: andi a0 t1 63
    have hf0 : fetch signImage s = some (.base (.ANDI a0 t1 63#12)) :=
      fetch_sign (i := 391) hpc rfl
    have hdig_eq : (s.getReg t1 &&& signExtend12 63#12) = d64 := by
      have h63 : signExtend12 63#12 = 63#64 := by decide
      rw [h63, ht1]; exact and63_srli_hi dig j hj10
    set s1 := (s.setReg a0 d64).setPC (pcAt 392)
    have hst0 : Steps signImage s 1 1 s1 :=
      (step_andi hf0).of_state_eq (by rw [hdig_eq, hpc]; rfl)
    -- 399: sb t3 a0 0
    have hf1 : fetch signImage s1 = some (.base (.SB t3 a0 0#12)) :=
      fetch_sign (i := 392) rfl rfl
    have h1_t3 : s1.getReg t3 = addr := by
      simp only [s1, getReg_setPC, getReg_setReg_ne' (by decide : t3 ≠ a0), ht3]; rfl
    have h1_a0 : s1.getReg a0 = d64 := by rw [show s1.getReg a0 = (s.setReg a0 d64).getReg a0 from getReg_setPC, getReg_setReg_eq (by decide)]
    have h1_addr : s1.getReg t3 + signExtend12 0#12 = addr := by
      have h0 : signExtend12 0#12 = 0#64 := by decide
      rw [h1_t3, h0, BitVec.add_zero]
    have hsb_ok : (s1.getReg t3 + signExtend12 0#12).toNat + 1 ≤ MEMORY_BYTES := by
      rw [h1_addr, haddr_nat]; unfold MEMORY_BYTES; omega
    set s2 := (s1.setByte addr d8).setPC (pcAt 393)
    have hst1 : Steps signImage s1 1 1 s2 :=
      (step_sb hf1 hsb_ok).of_state_eq (by
        rw [h1_addr, h1_a0, truncate8_zeroExtend64_bv6]; rfl)
    -- 400: add t2 t2 a0
    have hf2 : fetch signImage s2 = some (.base (.ADD t2 t2 a0)) :=
      fetch_sign (i := 393) rfl rfl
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
    set s3 := (s2.setReg t2 (BitVec.ofNat 64 (accSum + dj.toNat))).setPC (pcAt 394)
    have hst2 : Steps signImage s2 1 1 s3 :=
      (step_add hf2).of_state_eq (by rw [h2_sum]; rfl)
    -- 401: srli t1 t1 6
    have hf3 : fetch signImage s3 = some (.base (.SRLI t1 t1 6#6)) :=
      fetch_sign (i := 394) rfl rfl
    have h3_srli : s3.getReg t1 >>> (6#6).toNat = (dig.extractLsb' 64 64) >>> (6 * (j + 1)) := by
      have h3_t1 : s3.getReg t1 = (dig.extractLsb' 64 64) >>> (6 * j) := by
        simp only [s3, s2, s1, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t1 ≠ t2), getReg_setReg_ne' (by decide : t1 ≠ a0), ht1]
      rw [h3_t1, show (6#6).toNat = 6 from rfl, ushiftRight_ushiftRight]
      congr 1
    set s4 := (s3.setReg t1 ((dig.extractLsb' 64 64) >>> (6 * (j + 1)))).setPC (pcAt 395)
    have hst3 : Steps signImage s3 1 1 s4 :=
      (step_srli hf3).of_state_eq (by rw [h3_srli]; rfl)
    -- 402: addi t3 t3 1
    have hf4 : fetch signImage s4 = some (.base (.ADDI t3 t3 0x1#12)) :=
      fetch_sign (i := 395) rfl rfl
    have h4_inc : s4.getReg t3 + signExtend12 0x1#12 = 0x2400#64 + BitVec.ofNat 64 (10 + (j + 1)) := by
      have h4_t3 : s4.getReg t3 = addr := by
        simp only [s4, s3, s2, getReg_setPC, getReg_setByte,
          getReg_setReg_ne' (by decide : t3 ≠ t1), getReg_setReg_ne' (by decide : t3 ≠ t2), h1_t3]
      rw [h4_t3, show signExtend12 0x1#12 = 1#64 by decide, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
    set s5 := (s4.setReg t3 (0x2400#64 + BitVec.ofNat 64 (10 + (j + 1)))).setPC (pcAt 396)
    have hst4 : Steps signImage s4 1 1 s5 :=
      (step_addi hf4).of_state_eq (by rw [h4_inc]; rfl)
    -- 403: addi t4 t4 0xFFF (-1)
    have hf5 : fetch signImage s5 = some (.base (.ADDI t4 t4 0xFFF#12)) :=
      fetch_sign (i := 396) rfl rfl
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
    set s6 := (s5.setReg t4 (BitVec.ofNat 64 rem)).setPC (pcAt 397)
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
    -- 404: bne t4 zero 0x1FE8 -> IDX_grindUnpack1 (398)
    have hf6 : fetch signImage s6 = some (.base (.BNE t4 zero 0x1fe8#13)) :=
      fetch_sign (i := 397) rfl rfl
    cases rem with
    | zero =>
      have hbeq : s6.getReg t4 = s6.getReg zero := by rw [hs6_t4, getReg_zero]
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt 398)) :=
        (step_bne_not_taken hf6 hbeq).of_state_eq rfl
      have hsum_eq : digitSumRange dig (10 + j) 1 = dj.toNat := by
        simp [digitSumRange, dj, show 10 + j < 20 by omega]
      refine ⟨s6.setPC (pcAt 398), Steps.of_eq (hbody.trans hbr) (by omega) (by omega),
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
      have hpc_back : pcAt 397 + signExtend13 0x1fe8#13 = pcAt IDX_grindUnpack1 := by decide
      have hbr : Steps signImage s6 1 1 (s6.setPC (pcAt IDX_grindUnpack1)) :=
        (step_bne_taken hf6 hne0).of_state_eq (by
          change s6.setPC (pcAt 397 + signExtend13 0x1fe8#13) = _; rw [hpc_back])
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

/-- Exact refinement of `grindLoop` (`idx 374..413`) to `W2.Spec.wotsGrindLoop` for arbitrary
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
      fetch_sign (i := 367) hpc rfl
    have hbeq_pc : pcAt 367 + signExtend13 0x98#13 = pcAt IDX_grindFail := by decide
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt IDX_grindFail)) :=
      (step_beq_taken hf_beq (by rw [ht5, ht6])).of_state_eq (by rw [hpc]; change s.setPC (pcAt 367 + signExtend13 0x98#13) = _; rw [hbeq_pc])
    set s1 := s.setPC (pcAt IDX_grindFail)
    have hblk := (pathRun_sound cfgNA signImage (pcAt 406) s1 10 (pcAt IDX_grindFail)
      stGpS11 blkGrindFail.res blkGrindFail (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s1 (pcAt IDX_grindFail) rfl hgp hs11] at hblk
    set s2 := blkGrindFail.res.toState s1
    have hf_ret : fetch signImage s2 = some (.base (.JALR zero ra 0#12)) :=
      fetch_sign (i := 406) rfl rfl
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
    have hctr_u24 : ctr < 2 ^ 24 := Nat.lt_trans hctr_lt t_wots_lt_u24
    -- 374: beq t5 t6 -> NOT taken
    have hf_beq : fetch signImage s = some (.base (.BEQ t5 t6 0x98#13)) :=
      fetch_sign (i := 367) hpc rfl
    have hne : s.getReg t5 ≠ s.getReg t6 := by
      rw [ht5, ht6]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ctr < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show T_WOTS < 2 ^ 64 by unfold T_WOTS; decide)] at this
      omega
    have hbeq : Steps signImage s 1 1 (s.setPC (pcAt 368)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [hpc]; rfl)
    set s1 := s.setPC (pcAt 368)
    -- blkGrindPreHash (379..383 -> 384)
    have hblk1 := (pathRun_sound cfgNA signImage (pcAt 373) s1 10 (pcAt 368)
      stGpS11 blkGrindPreHash.res blkGrindPreHash (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s1 (pcAt 368) rfl hgp hs11] at hblk1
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
    -- 380: ecall -> qDigestC
    have hf_ec : fetch signImage s2 = some (.base .ECALL) := fetch_sign (i := 373) rfl rfl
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
    have h3_pc : s3.pc = pcAt 374 := by rw [pc_writeHash]; rfl
    have h3_gp : s3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash s2 dig gp).trans rfl
    have h3_s11 : s3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash s2 dig s11).trans rfl
    have h3_t5 : s3.getReg t5 = BitVec.ofNat 64 ctr := (getReg_writeHash s2 dig t5).trans h2_t5
    have h3_t6 : s3.getReg t6 = BitVec.ofNat 64 T_WOTS := (getReg_writeHash s2 dig t6).trans h2_t6
    have h3_ra : s3.getReg ra = s.getReg ra := (getReg_writeHash s2 dig ra).trans h2_ra
    have h3_cs : CalleeSavedEq s s3 := calleeSaved_trans h2_cs (calleeSaved_writeHash s2 dig)
    have h3_w := getMem_writeHash_2180 s2 dig rfl
    have h3_frame : ∀ a : Word, (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) → s3.getMem a = s2.getMem a :=
      fun a ha => getMem_writeHash_2180_frame s2 dig a rfl ha
    -- Helper: jump to `grindNext` (`pcAt 400`), increment `t5`, recurse on `rem`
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
    -- Execute blkGrindChk0 (385..387 -> 388)
    have hblkC0 := (pathRun_sound cfgNA signImage (pcAt 377) s3 10 (pcAt 374)
      stGpS11 blkGrindChk0.res blkGrindChk0 (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s3 (pcAt 374) h3_pc h3_gp h3_s11] at hblkC0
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
    -- 384: bne t2 zero 0x5C -> IDX_grindNext (407)
    have hf410 : fetch signImage s4 = some (.base (.BNE t2 zero 0x5c#13)) :=
      fetch_sign (i := 377) rfl rfl
    by_cases hb0 : wotsB0Lo dig = 0#4
    · -- b0Lo == 0: not taken -> 411
      have h4_z : s4.getReg t2 = s4.getReg zero := by
        rw [h4_t2, hb0, getReg_zero]; exact (zeroExtend64_eq_zero_iff (by decide) 0#4).mpr rfl
      have hbr0 : Steps signImage s4 1 1 (s4.setPC (pcAt 378)) :=
        (step_bne_not_taken hf410 h4_z).of_state_eq rfl
      set s5 := s4.setPC (pcAt 378)
      have hblkC1 := (pathRun_sound cfgNA signImage (pcAt 379) s5 10 (pcAt 378)
        stGpS11 blkGrindChk1.res blkGrindChk1 (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq s5 (pcAt 378) rfl h4r.1 h4r.2.1] at hblkC1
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
        fetch_sign (i := 379) rfl rfl
      by_cases hb1 : wotsB0Hi dig = 0#4
      · -- b0Hi == 0: not taken -> 413 -> unpack0 -> unpack1 -> check sum == 660
        have h6_z : s6.getReg t2 = s6.getReg zero := by
          rw [h6_t2, hb1, getReg_zero]; exact (zeroExtend64_eq_zero_iff (by decide) 0#4).mpr rfl
        have hbr1 : Steps signImage s6 1 1 (s6.setPC (pcAt 380)) :=
          (step_bne_not_taken hf412 h6_z).of_state_eq rfl
        set s7 := s6.setPC (pcAt 380)
        have hblkUI := (pathRun_sound cfgNA signImage (pcAt IDX_grindUnpack0) s7 10 (pcAt 380)
          stGpS11 blkGrindUnpackInit.res blkGrindUnpackInit (by intro _ h; cases h)).1
        rw [stGpS11_toState_eq s7 (pcAt 380) rfl h6r.1 h6r.2.1] at hblkUI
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
        -- 397: addi t4 zero 10
        have hf423 : fetch signImage s9 = some (.base (.ADDI t4 zero 10#12)) :=
          fetch_sign (i := 390) h9_pc rfl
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
        -- 405: addi t4 zero 660
        have hf431 : fetch signImage s11_st = some (.base (.ADDI t4 zero 660#12)) :=
          fetch_sign (i := 398) h11_pc rfl
        set s12 := (s11_st.setReg t4 (BitVec.ofNat 64 WOTS_TARGET_SUM)).setPC (pcAt 399)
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
        have hf432 : fetch signImage s12 = some (.base (.BEQ t2 t4 0xc#13)) :=
          fetch_sign (i := 399) rfl rfl
        by_cases hsum_ok : wotsDigitSum dig = WOTS_TARGET_SUM
        · -- WIN! wotsDigestGood dig = true
          have hgood : wotsDigestGood dig = true := by
            simp only [wotsDigestGood, wotsB0Zero, hb0, hb1, hsum_ok, beq_self_eq_true, Bool.and_self]
          have hpc_ok : pcAt 399 + signExtend13 0xc#13 = pcAt IDX_grindOk := by decide
          have hbr_ok : Steps signImage s12 1 1 (s12.setPC (pcAt IDX_grindOk)) :=
            (step_beq_taken hf432 (by rw [h12_t2, h12_t4, hsum_ok])).of_state_eq
              (by change s12.setPC (pcAt 399 + signExtend13 0xc#13) = _; rw [hpc_ok])
          set s13 := s12.setPC (pcAt IDX_grindOk)
          have h13_gp : s13.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h12_cs.2.1.trans hgp
          have h13_s11 : s13.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
            h12_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11
          have hblkOk := (pathRun_sound cfgNA signImage (pcAt 404) s13 10 (pcAt IDX_grindOk)
            stGpS11 blkGrindOk.res blkGrindOk (by intro _ h; cases h)).1
          rw [stGpS11_toState_eq s13 (pcAt IDX_grindOk) rfl h13_gp h13_s11] at hblkOk
          set s14 := blkGrindOk.res.toState s13
          have hf437 : fetch signImage s14 = some (.base (.JALR zero ra 0#12)) :=
            fetch_sign (i := 404) rfl rfl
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
        · -- sum ≠ 660: not taken -> IDX_grindNext (407)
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
      · -- b0Hi ≠ 0: taken -> IDX_grindNext (407)
        have hbad : wotsDigestGood dig = false := by
          simp only [wotsDigestGood, wotsB0Zero, beq_false_of_ne hb1, Bool.and_false, Bool.false_and]
        have h6_ne : s6.getReg t2 ≠ s6.getReg zero := by
          rw [h6_t2, getReg_zero]
          intro h0; exact hb1 ((zeroExtend64_eq_zero_iff (by decide) _).mp h0)
        have hpc_nx : pcAt 379 + signExtend13 0x54#13 = pcAt IDX_grindNext := by decide
        have hbr1 : Steps signImage s6 1 1 (s6.setPC (pcAt IDX_grindNext)) :=
          (step_bne_taken hf412 h6_ne).of_state_eq (by change s6.setPC (pcAt 379 + _) = _; rw [hpc_nx])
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
    · -- b0Lo ≠ 0: taken -> IDX_grindNext (407)
      have hbad : wotsDigestGood dig = false := by
        simp only [wotsDigestGood, wotsB0Zero, beq_false_of_ne hb0, Bool.false_and]
      have h4_ne : s4.getReg t2 ≠ s4.getReg zero := by
        rw [h4_t2, getReg_zero]
        intro h0; exact hb0 ((zeroExtend64_eq_zero_iff (by decide) _).mp h0)
      have hpc_nx : pcAt 377 + signExtend13 0x5c#13 = pcAt IDX_grindNext := by decide
      have hbr0 : Steps signImage s4 1 1 (s4.setPC (pcAt IDX_grindNext)) :=
        (step_bne_taken hf410 h4_ne).of_state_eq (by change s4.setPC (pcAt 377 + _) = _; rw [hpc_nx])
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

/-- **Top-level `procWotsGrind` (`idx 361..413`) refinement to `W2.Spec.wotsGrind`.** -/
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
    change ((BitVec.ofNat 64 (0x6AD * 4096) : Word) + signExtend12 0xFC0#12) = _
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


/-! ### 3. `procForsTree` (`idx 198..360`) exact refinement to `W2.Spec.forsTree` -/

/-- Exact compression count of `forsTree` at symbolic height `h` (`4` at `h = 0`, `40,959` at `h = 13`). -/
def forsTreeCompressions : Nat → Nat
  | 0 => 4
  | h + 1 => 2 * forsTreeCompressions h + 1

theorem forsTreeCompressions_13 : forsTreeCompressions 13 = FORS_TREE_COMPRESSIONS := by decide

/-- Worst-case step and cycle budgets for `procForsTree`. -/
def S_FORS_BASE_MAX : Nat :=
  1 + blkForsBasePrf.res.steps + 1 + blkForsBaseL0.res.steps + 1 +
  blkForsBaseL1.res.steps + 1 + blkForsBaseChk.res.steps + 1 + 1 + 1 +
  blkForsBaseHarvL.res.steps + blkForsBaseHash.res.steps + 1 +
  blkForsBaseExit.res.steps + 1

def C_FORS_BASE_MAX : Nat :=
  1 + blkForsBasePrf.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkForsBaseL0.res.cycles +
  ORACLE_QUERY_RISCV_CYCLES + blkForsBaseL1.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
  blkForsBaseChk.res.cycles + 1 + 1 + 1 + blkForsBaseHarvL.res.cycles +
  blkForsBaseHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkForsBaseExit.res.cycles + 1

def S_FORS_REC_MAX : Nat :=
  1 + blkForsRecEnter.res.steps + blkForsRecMid.res.steps + blkForsRecChk.res.steps +
  1 + blkForsRecDir.res.steps + 1 + blkForsRecPickL.res.steps +
  blkForsRecPreHash.res.steps + 1 + blkForsRecPostHash.res.steps + 1

def C_FORS_REC_MAX : Nat :=
  1 + blkForsRecEnter.res.cycles + blkForsRecMid.res.cycles + blkForsRecChk.res.cycles +
  1 + blkForsRecDir.res.cycles + 1 + blkForsRecPickL.res.cycles +
  blkForsRecPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkForsRecPostHash.res.cycles + 1

def S_FORS_MAX : Nat → Nat
  | 0 => S_FORS_BASE_MAX
  | h + 1 => 2 * S_FORS_MAX h + S_FORS_REC_MAX

def C_FORS_MAX : Nat → Nat
  | 0 => C_FORS_BASE_MAX
  | h + 1 => 2 * C_FORS_MAX h + C_FORS_REC_MAX

/-- Whether `targetLeaf` lies inside the height-`h` pair subtree `[2*startPair, 2*(startPair + 2^h))`. -/
def ForsInSubtree (targetLeaf h startPair : Nat) : Prop :=
  2 * startPair ≤ targetLeaf ∧ targetLeaf < 2 * (startPair + 2 ^ h)

/-- Harvested FORS secret `skVal` at `0x3200..0x320F` and auth path `auth[0..h]` at `0x3210 + 16*j`. -/
def ForsHarvestLoaded (h : Nat) (auth : Fin (h + 1) → Bytes 16) (skVal : Bytes 16)
    (s : MachineState) : Prop :=
  s.getMem 0x3200#64 = lo64 skVal ∧
  s.getMem 0x3208#64 = hi64 skVal ∧
  ∀ j : Fin (h + 1),
    s.getMem (0x3210#64 + BitVec.ofNat 64 (16 * j.val)) = lo64 (auth j) ∧
    s.getMem (0x3218#64 + BitVec.ofNat 64 (16 * j.val)) = hi64 (auth j)

/-- Memory outside scratch `[0x2000, 0x2200)` and stack below `spNat` (`[0xF00000, spNat)`). -/
def OutsideForsMiss (spNat : Nat) (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) ∧
  (a.toNat < 0xF00000 ∨ spNat ≤ a.toNat)

/-- Memory outside scratch `[0x2000, 0x2200)`, stack `[0xF00000, spNat)`, and harvest `[0x3200, 0x3210 + 16*(h+1))`. -/
def OutsideForsHit (spNat h : Nat) (a : Word) : Prop :=
  OutsideForsMiss spNat a ∧
  (a.toNat < 0x3200 ∨ 0x3210 + 16 * (h + 1) ≤ a.toNat)

/-! #### Bit-level & stack-address helpers for `procForsTree` -/

private theorem sp_sub_toNat (spv : Word) (m : Nat) (hm0 : 0 < m) (hm : m ≤ spv.toNat) :
    (spv + BitVec.ofNat 64 (2 ^ 64 - m)).toNat = spv.toNat - m := by
  have hlt := spv.isLt
  have hm_lt : 2 ^ 64 - m < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  omega

private theorem sp48_off_toNat (spv : Word) (off : Nat) (hlo : 48 ≤ spv.toNat) (hoff : off ≤ 48) :
    ((spv + 18446744073709551568#64) + BitVec.ofNat 64 off).toNat = spv.toNat - (48 - off) := by
  have hsub : (spv + 18446744073709551568#64).toNat = spv.toNat - 48 :=
    sp_sub_toNat spv 48 (by omega) hlo
  have hlt := spv.isLt
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sp48_add_48 (spv : Word) :
    (spv + 18446744073709551568#64) + 48#64 = spv := by
  rw [BitVec.add_assoc]; simp

private theorem fors_w1_leaf0 (t : Fin 8) (startPair : Nat) (hsp : startPair < 2 ^ 13) :
    ((BitVec.ofNat 64 startPair <<< 17) ||| BitVec.ofNat 64 t.val) =
      hdrW1 (addr16 t.val) (addr16 (2 * startPair)) 0 0 := by
  have hsh : (BitVec.ofNat 64 startPair <<< 17 : Word) = BitVec.ofNat 64 (2 * startPair) <<< 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show startPair < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 * startPair < 2 ^ 64 by omega)]
    have hmul : startPair * 2 ^ 17 = 2 * startPair * 2 ^ 16 := by ring
    rw [hmul]
  rw [hsh]
  exact w1_2_eq t.val (2 * startPair) (by have := t.isLt; omega) (by omega)

private theorem fors_w1_leaf1 (t : Fin 8) (startPair : Nat) (hsp : startPair < 2 ^ 13) :
    ((((BitVec.ofNat 64 startPair <<< 1) + 1#64) <<< 16) ||| BitVec.ofNat 64 t.val) =
      hdrW1 (addr16 t.val) (addr16 (2 * startPair + 1)) 0 0 := by
  have h1 : (BitVec.ofNat 64 startPair <<< 1) + 1#64 = BitVec.ofNat 64 (2 * startPair + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show startPair < 2 ^ 64 by omega)]
    have : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [h1]
  exact w1_2_eq t.val (2 * startPair + 1) (by have := t.isLt; omega) (by omega)

private theorem fors_w1_baseNode (t : Fin 8) (startPair : Nat) (hsp : startPair < 2 ^ 13) :
    (((BitVec.ofNat 64 startPair <<< 32) ||| 65536#64) ||| BitVec.ofNat 64 t.val) =
      hdrW1 (addr16 t.val) (addr16 1) (addr16 startPair) 0 := by
  rw [BitVec.or_assoc, show (65536#64 : Word) = BitVec.ofNat 64 1 <<< 16 by decide]
  exact w1_3_eq t.val 1 startPair (by have := t.isLt; omega) (by decide) (by omega)

private theorem fors_w1_recNode (t : Fin 8) (h startPair : Nat) (hh : h + 1 ≤ 13)
    (hsp : startPair < 2 ^ 13) :
    ((((BitVec.ofNat 64 startPair >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64)) <<< 32) |||
        ((BitVec.ofNat 64 (h + 1) + 1#64) <<< 16)) ||| BitVec.ofNat 64 t.val) =
      hdrW1 (addr16 t.val) (addr16 (h + 2)) (addr16 (startPair / 2 ^ (h + 1))) 0 := by
  have hsh_mod : (BitVec.ofNat 64 (h + 1)).toNat % 64 = h + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hdiv : BitVec.ofNat 64 startPair >>> (h + 1) = BitVec.ofNat 64 (startPair / 2 ^ (h + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show startPair < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show startPair / 2 ^ (h + 1) < 2 ^ 64 by
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    rw [Nat.shiftRight_eq_div_pow]
  have hadd : BitVec.ofNat 64 (h + 1) + 1#64 = BitVec.ofNat 64 (h + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh_mod, hdiv, hadd, BitVec.or_assoc]
  exact w1_3_eq t.val (h + 2) (startPair / 2 ^ (h + 1)) (by have := t.isLt; omega) (by omega)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

private theorem base_inSubtree_iff (targetLeaf startPair : Nat)
    (htgt : targetLeaf < 2 ^ 14) (hsp : startPair < 2 ^ 13) :
    (BitVec.ofNat 64 targetLeaf >>> 1 = BitVec.ofNat 64 startPair) ↔
      ForsInSubtree targetLeaf 0 startPair := by
  have hto : (BitVec.ofNat 64 targetLeaf >>> 1 : Word).toNat = targetLeaf / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
    unfold ForsInSubtree; simp only [Nat.pow_zero]; omega
  · intro ⟨hlo, hhi⟩
    simp only [Nat.pow_zero] at hhi
    apply BitVec.eq_of_toNat_eq
    rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem base_inLeft_iff (targetLeaf startPair : Nat)
    (hin : ForsInSubtree targetLeaf 0 startPair) (htgt : targetLeaf < 2 ^ 14) :
    ((BitVec.ofNat 64 targetLeaf &&& 1#64) = 0#64) ↔ targetLeaf = 2 * startPair := by
  have hmod : (BitVec.ofNat 64 targetLeaf &&& 1#64 : Word).toNat = targetLeaf % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  unfold ForsInSubtree at hin; simp only [Nat.pow_zero] at hin
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [hmod] at hnat
    have h0 : (0#64 : Word).toNat = 0 := rfl
    rw [h0] at hnat; omega
  · intro heq
    apply BitVec.eq_of_toNat_eq
    rw [hmod, heq]; simp

private theorem rec_inSubtree_iff (targetLeaf h startPair : Nat)
    (hh : h + 1 ≤ 13) (hhtgt : targetLeaf < 2 ^ 14) (hsp : startPair < 2 ^ 13)
    (hdiv : startPair % 2 ^ (h + 1) = 0) :
    (BitVec.ofNat 64 targetLeaf >>> ((BitVec.ofNat 64 (h + 1) + 1#64).toNat % 64) =
      BitVec.ofNat 64 startPair >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64)) ↔
      ForsInSubtree targetLeaf (h + 1) startPair := by
  have hm1 : (BitVec.ofNat 64 (h + 1)).toNat % 64 = h + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm2 : (BitVec.ofNat 64 (h + 1) + 1#64).toNat % 64 = h + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hL : (BitVec.ofNat 64 targetLeaf >>> (h + 2) : Word).toNat = targetLeaf / 2 ^ (h + 2) := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
  have hR : (BitVec.ofNat 64 startPair >>> (h + 1) : Word).toNat = startPair / 2 ^ (h + 1) := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
  have hpow2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [Nat.pow_succ]; ring
  have hsp_eq : startPair = (startPair / 2 ^ (h + 1)) * 2 ^ (h + 1) := by
    have := Nat.div_add_mod startPair (2 ^ (h + 1))
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  rw [hm1, hm2]
  constructor
  · intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [hL, hR] at hnat
    have hpos : 0 < 2 ^ (h + 2) := Nat.pos_of_ne_zero (by positivity)
    have hmod_lt := Nat.mod_lt targetLeaf hpos
    have hdm := Nat.div_add_mod targetLeaf (2 ^ (h + 2))
    have h2s : 2 * startPair = 2 ^ (h + 2) * (targetLeaf / 2 ^ (h + 2)) := by
      rw [hnat, hpow2]; conv_lhs => rw [hsp_eq]
      ring
    unfold ForsInSubtree
    constructor <;> omega
  · intro ⟨hlo, hhi⟩
    apply BitVec.eq_of_toNat_eq
    rw [hL, hR]
    apply Nat.div_eq_of_lt_le <;> nlinarith

private theorem bv64_add_neg1 (h : Nat) (_hh : h + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (h + 1) + 18446744073709551615#64 = BitVec.ofNat 64 h := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem rec_inLeft_iff (targetLeaf h startPair : Nat)
    (hh : h + 1 ≤ 13) (htgt : targetLeaf < 2 ^ 14)
    (hdiv : startPair % 2 ^ (h + 1) = 0)
    (hin : ForsInSubtree targetLeaf (h + 1) startPair) :
    (((BitVec.ofNat 64 targetLeaf >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64)) &&& 1#64) = 0#64) ↔
      targetLeaf < 2 * (startPair + 2 ^ h) := by
  have hm1 : (BitVec.ofNat 64 (h + 1)).toNat % 64 = h + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmod : ((BitVec.ofNat 64 targetLeaf >>> (h + 1)) &&& 1#64 : Word).toNat =
      (targetLeaf / 2 ^ (h + 1)) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
      show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; ring
  have hsp_eq : startPair = (startPair / 2 ^ (h + 1)) * 2 ^ (h + 1) := by
    have := Nat.div_add_mod startPair (2 ^ (h + 1))
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hpos : 0 < 2 ^ (h + 1) := Nat.pos_of_ne_zero (by positivity)
  rcases hin with ⟨hlo, hhi⟩
  rw [hm1]
  by_cases hL : targetLeaf < 2 * (startPair + 2 ^ h)
  · have hq : targetLeaf / 2 ^ (h + 1) = 2 * (startPair / 2 ^ (h + 1)) := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    have heq : (BitVec.ofNat 64 targetLeaf >>> (h + 1)) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hmod, hq]; simp
    exact ⟨fun _ => hL, fun _ => heq⟩
  · have hq : targetLeaf / 2 ^ (h + 1) = 2 * (startPair / 2 ^ (h + 1)) + 1 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    have hne : (BitVec.ofNat 64 targetLeaf >>> (h + 1)) &&& 1#64 ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0; rw [hmod, hq] at this
      have h0n : (0#64 : Word).toNat = 0 := rfl
      rw [h0n] at this; omega
    exact ⟨fun h0 => absurd h0 hne, fun hlt => absurd hlt hL⟩

private theorem t4_harv_addr (h : Nat) (hh : h + 1 ≤ 13) :
    (((BitVec.ofNat 64 (h + 1) <<< 4) + 12288#64) + 528#64 =
      0x3210#64 + BitVec.ofNat 64 (16 * (h + 1))) ∧
    (((BitVec.ofNat 64 (h + 1) <<< 4) + 12288#64) + 536#64 =
      0x3218#64 + BitVec.ofNat 64 (16 * (h + 1))) ∧
    (0x3210#64 + BitVec.ofNat 64 (16 * (h + 1)) : Word).toNat = 0x3210 + 16 * (h + 1) ∧
    (0x3218#64 + BitVec.ofNat 64 (16 * (h + 1)) : Word).toNat = 0x3218 + 16 * (h + 1) := by
  have hsh : (BitVec.ofNat 64 (h + 1) <<< 4 : Word).toNat = 16 * (h + 1) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have h0 : (0x3210#64 + BitVec.ofNat 64 (16 * (h + 1)) : Word).toNat = 0x3210 + 16 * (h + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0x3210 : Nat) % 2 ^ 64 = 0x3210 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h8 : (0x3218#64 + BitVec.ofNat 64 (16 * (h + 1)) : Word).toNat = 0x3218 + 16 * (h + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0x3218 : Nat) % 2 ^ 64 = 0x3218 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, h0, h8⟩
  · apply BitVec.eq_of_toNat_eq
    rw [h0, BitVec.toNat_add, BitVec.toNat_add, hsh]
    have h12 : (12288#64 : Word).toNat = 12288 := rfl
    have h528 : (528#64 : Word).toNat = 528 := rfl
    rw [h12, h528, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [h8, BitVec.toNat_add, BitVec.toNat_add, hsh]
    have h12 : (12288#64 : Word).toNat = 12288 := rfl
    have h536 : (536#64 : Word).toNat = 536 := rfl
    rw [h12, h536, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! #### Fast standalone O(1) register & memory projection lemmas for all 16 `blkFors*` blocks -/

private theorem blkForsBasePrf_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBasePrf.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBasePrf_out (s : MachineState) :
    (blkForsBasePrf.res.toState s).pc = pcAt 212 ∧
    (blkForsBasePrf.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBasePrf.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBasePrf.res.toState s).getReg t5 = s.getReg a1 ∧
    (blkForsBasePrf.res.toState s).getReg ra = s.getReg ra ∧
    (blkForsBasePrf.res.toState s).getReg .x5 = 0 ∧
    (blkForsBasePrf.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkForsBasePrf.res.toState s).getReg .x11 = 64#64 ∧
    (blkForsBasePrf.res.toState s).getReg .x12 = 0x2180#64 ∧
    (blkForsBasePrf.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 8#64) ∧
    (blkForsBasePrf.res.toState s).getMem 0x2008#64 = ((s.getReg a1 <<< 16) ||| s.getReg s9) ∧
    (blkForsBasePrf.res.toState s).getMem 0x2010#64 = s.getMem 0x20#64 ∧
    (blkForsBasePrf.res.toState s).getMem 0x2018#64 = s.getMem 0x28#64 ∧
    (blkForsBasePrf.res.toState s).getMem 0x2020#64 = s.getMem 0x30#64 ∧
    (blkForsBasePrf.res.toState s).getMem 0x2028#64 = s.getMem 0x38#64 ∧
    (blkForsBasePrf.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkForsBasePrf.res.toState s).getMem 0x2038#64 = 0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsBasePrf_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (blkForsBasePrf.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsBasePrf.res s a ?_
  intro p hp; simp only [blkForsBasePrf.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsBaseL0_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseL0.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseL0_out (s : MachineState) :
    (blkForsBaseL0.res.toState s).pc = pcAt 233 ∧
    (blkForsBaseL0.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBaseL0.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBaseL0.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkForsBaseL0.res.toState s).getReg ra = s.getReg ra ∧
    (blkForsBaseL0.res.toState s).getReg .x5 = 0 ∧
    (blkForsBaseL0.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkForsBaseL0.res.toState s).getReg .x11 = 64#64 ∧
    (blkForsBaseL0.res.toState s).getReg .x12 = 0x2180#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 9#64) ∧
    (blkForsBaseL0.res.toState s).getMem 0x2008#64 = ((s.getReg t5 <<< 17) ||| s.getReg s9) ∧
    (blkForsBaseL0.res.toState s).getMem 0x2010#64 = s.getMem 0x2180#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x2018#64 = s.getMem 0x2188#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x2020#64 = 0#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x2028#64 = 0#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x2038#64 = 0#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x21A0#64 = s.getMem 0x2180#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x21A8#64 = s.getMem 0x2188#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x21E0#64 = s.getMem 0x2190#64 ∧
    (blkForsBaseL0.res.toState s).getMem 0x21E8#64 = s.getMem 0x2198#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseL0_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) :
    (blkForsBaseL0.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsBaseL0.res s a ?_
  intro p hp; simp only [blkForsBaseL0.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsBaseL1_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseL1.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseL1_out (s : MachineState) :
    (blkForsBaseL1.res.toState s).pc = pcAt 248 ∧
    (blkForsBaseL1.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBaseL1.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBaseL1.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkForsBaseL1.res.toState s).getReg ra = s.getReg ra ∧
    (blkForsBaseL1.res.toState s).getReg .x5 = 0 ∧
    (blkForsBaseL1.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkForsBaseL1.res.toState s).getReg .x11 = 64#64 ∧
    (blkForsBaseL1.res.toState s).getReg .x12 = 0x2180#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2000#64 = s.getMem 0x2000#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2008#64 =
      ((((s.getReg t5 <<< 1) + 1#64) <<< 16) ||| s.getReg s9) ∧
    (blkForsBaseL1.res.toState s).getMem 0x2010#64 = s.getMem 0x21E0#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2018#64 = s.getMem 0x21E8#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2020#64 = s.getMem 0x2020#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2028#64 = s.getMem 0x2028#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2030#64 = s.getMem 0x2030#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x2038#64 = s.getMem 0x2038#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x21A0#64 = s.getMem 0x21A0#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x21A8#64 = s.getMem 0x21A8#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x21C0#64 = s.getMem 0x2180#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x21C8#64 = s.getMem 0x2188#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x21E0#64 = s.getMem 0x21E0#64 ∧
    (blkForsBaseL1.res.toState s).getMem 0x21E8#64 = s.getMem 0x21E8#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseL1_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) :
    (blkForsBaseL1.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsBaseL1.res s a ?_
  intro p hp; simp only [blkForsBaseL1.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsBaseChk_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseChk.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseChk_out (s : MachineState) :
    (blkForsBaseChk.res.toState s).pc = pcAt 251 ∧
    (blkForsBaseChk.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBaseChk.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBaseChk.res.toState s).getReg t0 = s.getMem 0x3368#64 ∧
    (blkForsBaseChk.res.toState s).getReg t1 = s.getMem 0x3368#64 >>> 1 ∧
    (blkForsBaseChk.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkForsBaseChk.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseChk_getMem (s : MachineState) (a : Word) :
    (blkForsBaseChk.res.toState s).getMem a = s.getMem a := rfl

private theorem blkForsBaseHarvL_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseHarvL.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseHarvL_out (s : MachineState) :
    (blkForsBaseHarvL.res.toState s).pc = pcAt IDX_forsBaseHash ∧
    (blkForsBaseHarvL.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBaseHarvL.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBaseHarvL.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkForsBaseHarvL.res.toState s).getReg ra = s.getReg ra ∧
    (blkForsBaseHarvL.res.toState s).getMem 0x3200#64 = s.getMem 0x21A0#64 ∧
    (blkForsBaseHarvL.res.toState s).getMem 0x3208#64 = s.getMem 0x21A8#64 ∧
    (blkForsBaseHarvL.res.toState s).getMem 0x3210#64 = s.getMem 0x2180#64 ∧
    (blkForsBaseHarvL.res.toState s).getMem 0x3218#64 = s.getMem 0x2188#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseHarvL_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x3200 ∨ 0x3220 ≤ a.toNat) :
    (blkForsBaseHarvL.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsBaseHarvL.res s a ?_
  intro p hp; simp only [blkForsBaseHarvL.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsBaseHarvR_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseHarvR.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseHarvR_out (s : MachineState) :
    (blkForsBaseHarvR.res.toState s).pc = pcAt IDX_forsBaseHash ∧
    (blkForsBaseHarvR.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBaseHarvR.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBaseHarvR.res.toState s).getReg t5 = s.getReg t5 ∧
    (blkForsBaseHarvR.res.toState s).getReg ra = s.getReg ra ∧
    (blkForsBaseHarvR.res.toState s).getMem 0x3200#64 = s.getMem 0x21E0#64 ∧
    (blkForsBaseHarvR.res.toState s).getMem 0x3208#64 = s.getMem 0x21E8#64 ∧
    (blkForsBaseHarvR.res.toState s).getMem 0x3210#64 = s.getMem 0x21C0#64 ∧
    (blkForsBaseHarvR.res.toState s).getMem 0x3218#64 = s.getMem 0x21C8#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseHarvR_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x3200 ∨ 0x3220 ≤ a.toNat) :
    (blkForsBaseHarvR.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsBaseHarvR.res s a ?_
  intro p hp; simp only [blkForsBaseHarvR.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsBaseHash_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseHash.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseHash_out (s : MachineState) :
    (blkForsBaseHash.res.toState s).pc = pcAt 289 ∧
    (blkForsBaseHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsBaseHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsBaseHash.res.toState s).getReg ra = s.getReg ra ∧
    (blkForsBaseHash.res.toState s).getReg .x5 = 0 ∧
    (blkForsBaseHash.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkForsBaseHash.res.toState s).getReg .x11 = 64#64 ∧
    (blkForsBaseHash.res.toState s).getReg .x12 = 0x2180#64 ∧
    (blkForsBaseHash.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 10#64) ∧
    (blkForsBaseHash.res.toState s).getMem 0x2008#64 =
      (((s.getReg t5 <<< 32) ||| 65536#64) ||| s.getReg s9) ∧
    (blkForsBaseHash.res.toState s).getMem 0x2010#64 = s.getMem 0x21C0#64 ∧
    (blkForsBaseHash.res.toState s).getMem 0x2018#64 = s.getMem 0x21C8#64 ∧
    (blkForsBaseHash.res.toState s).getMem 0x2020#64 = s.getMem 0x2180#64 ∧
    (blkForsBaseHash.res.toState s).getMem 0x2028#64 = s.getMem 0x2188#64 ∧
    (blkForsBaseHash.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkForsBaseHash.res.toState s).getMem 0x2038#64 = 0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseHash_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (blkForsBaseHash.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsBaseHash.res s a ?_
  intro p hp; simp only [blkForsBaseHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsBaseExit_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsBaseExit.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsBaseExit_out (s : MachineState) :
    (blkForsBaseExit.res.toState s).pc = pcAt 292 ∧
    (blkForsBaseExit.res.toState s).getReg a0 = s.getMem 0x2180#64 ∧
    (blkForsBaseExit.res.toState s).getReg a1 = s.getMem 0x2188#64 ∧
    (blkForsBaseExit.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem blkForsBaseExit_getMem (s : MachineState) (a : Word) :
    (blkForsBaseExit.res.toState s).getMem a = s.getMem a := rfl

private theorem blkForsRecEnter_out (s : MachineState) :
    (blkForsRecEnter.res.toState s).pc = pcAt IDX_procForsTree ∧
    (blkForsRecEnter.res.toState s).getReg sp = s.getReg sp + 18446744073709551568#64 ∧
    (blkForsRecEnter.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecEnter.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecEnter.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkForsRecEnter.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkForsRecEnter.res.toState s).getReg s0 = s.getReg a0 ∧
    (blkForsRecEnter.res.toState s).getReg s1 = s.getReg a1 ∧
    (blkForsRecEnter.res.toState s).getReg ra = pcAt 301 ∧
    (blkForsRecEnter.res.toState s).getReg a0 = s.getReg a0 + 18446744073709551615#64 ∧
    (blkForsRecEnter.res.toState s).getReg a1 = s.getReg a1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecEnter_s2_11 (s : MachineState) :
    (blkForsRecEnter.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkForsRecEnter.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkForsRecEnter.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkForsRecEnter.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkForsRecEnter.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkForsRecEnter.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkForsRecEnter.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkForsRecEnter.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkForsRecEnter.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkForsRecEnter.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecMid_out (s : MachineState) :
    (blkForsRecMid.res.toState s).pc = pcAt IDX_procForsTree ∧
    (blkForsRecMid.res.toState s).getReg sp = s.getReg sp ∧
    (blkForsRecMid.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecMid.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecMid.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkForsRecMid.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkForsRecMid.res.toState s).getReg s0 = s.getReg s0 ∧
    (blkForsRecMid.res.toState s).getReg s1 = s.getReg s1 ∧
    (blkForsRecMid.res.toState s).getReg ra = pcAt 308 ∧
    (blkForsRecMid.res.toState s).getReg a0 = s.getReg s0 + 18446744073709551615#64 ∧
    (blkForsRecMid.res.toState s).getReg a1 =
      s.getReg s1 + (1#64 <<< ((s.getReg s0 + 18446744073709551615#64).toNat % 64)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecMid_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsRecMid.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsRecChk_out (s : MachineState) :
    (blkForsRecChk.res.toState s).pc = pcAt 312 ∧
    (blkForsRecChk.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecChk.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecChk.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkForsRecChk.res.toState s).getReg a1 = s.getReg a1 ∧
    (blkForsRecChk.res.toState s).getReg t0 = s.getMem 0x3368#64 ∧
    (blkForsRecChk.res.toState s).getReg t2 =
      s.getMem 0x3368#64 >>> ((s.getReg s0 + 1#64).toNat % 64) ∧
    (blkForsRecChk.res.toState s).getReg t3 =
      s.getReg s1 >>> ((s.getReg s0).toNat % 64) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecChk_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsRecChk.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsRecChk_getMem (s : MachineState) (a : Word) :
    (blkForsRecChk.res.toState s).getMem a = s.getMem a := rfl

private theorem blkForsRecDir_out (s : MachineState) :
    (blkForsRecDir.res.toState s).pc = pcAt 317 ∧
    (blkForsRecDir.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecDir.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecDir.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkForsRecDir.res.toState s).getReg a1 = s.getReg a1 ∧
    (blkForsRecDir.res.toState s).getReg t2 =
      ((s.getReg t0 >>> ((s.getReg s0).toNat % 64)) &&& 1#64) ∧
    (blkForsRecDir.res.toState s).getReg t4 = (s.getReg s0 <<< 4) + 12288#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecDir_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsRecDir.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsRecDir_getMem (s : MachineState) (a : Word) :
    (blkForsRecDir.res.toState s).getMem a = s.getMem a := rfl

private theorem blkForsRecPickR_out (s : MachineState) :
    (blkForsRecPickR.res.toState s).pc = pcAt IDX_forsRecHash ∧
    (blkForsRecPickR.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecPickR.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecPickR.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkForsRecPickR.res.toState s).getReg a1 = s.getReg a1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecPickR_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsRecPickR.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsRecPickL_out (s : MachineState) :
    (blkForsRecPickL.res.toState s).pc = pcAt IDX_forsRecHash ∧
    (blkForsRecPickL.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecPickL.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecPickL.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkForsRecPickL.res.toState s).getReg a1 = s.getReg a1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecPickL_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsRecPickL.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsRecPreHash_out (s : MachineState) :
    (blkForsRecPreHash.res.toState s).pc = pcAt 346 ∧
    (blkForsRecPreHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecPreHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkForsRecPreHash.res.toState s).getReg .x5 = 0 ∧
    (blkForsRecPreHash.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkForsRecPreHash.res.toState s).getReg .x11 = 64#64 ∧
    (blkForsRecPreHash.res.toState s).getReg .x12 = 0x2180#64 ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 10#64) ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2008#64 =
      ((((s.getReg s1 >>> ((s.getReg s0).toNat % 64)) <<< 32) |||
        ((s.getReg s0 + 1#64) <<< 16)) ||| s.getReg s9) ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2010#64 = s.getMem (s.getReg sp + 24#64) ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2018#64 = s.getMem (s.getReg sp + 32#64) ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2020#64 = s.getReg a0 ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2028#64 = s.getReg a1 ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkForsRecPreHash.res.toState s).getMem 0x2038#64 = 0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecPreHash_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkForsRecPreHash.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkForsRecPreHash_frame (s : MachineState) (a : Word)
    (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (blkForsRecPreHash.res.toState s).getMem a = s.getMem a := by
  refine Result.toState_getMem_frame blkForsRecPreHash.res s a ?_
  intro p hp; simp only [blkForsRecPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro heq; have hto := congrArg BitVec.toNat heq
    simp only [Addr.eval, BitVec.toNat_ofNat] at hto; omega

private theorem blkForsRecPostHash_out (s : MachineState) :
    (blkForsRecPostHash.res.toState s).pc = pcAt 353 ∧
    (blkForsRecPostHash.res.toState s).getReg a0 = s.getMem 0x2180#64 ∧
    (blkForsRecPostHash.res.toState s).getReg a1 = s.getMem 0x2188#64 ∧
    (blkForsRecPostHash.res.toState s).getReg ra = s.getMem (s.getReg sp) ∧
    (blkForsRecPostHash.res.toState s).getReg s0 = s.getMem (s.getReg sp + 8#64) ∧
    (blkForsRecPostHash.res.toState s).getReg s1 = s.getMem (s.getReg sp + 16#64) ∧
    (blkForsRecPostHash.res.toState s).getReg sp = s.getReg sp + 48#64 ∧
    (blkForsRecPostHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkForsRecPostHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecPostHash_s2_10 (s : MachineState) :
    (blkForsRecPostHash.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkForsRecPostHash.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkForsRecPostHash.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkForsRecPostHash.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkForsRecPostHash.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkForsRecPostHash.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkForsRecPostHash.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkForsRecPostHash.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkForsRecPostHash.res.toState s).getReg s10 = s.getReg s10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkForsRecPostHash_getMem (s : MachineState) (a : Word) :
    (blkForsRecPostHash.res.toState s).getMem a = s.getMem a := rfl

/-! #### Base case (`h = 0`, `idx 198..299`) refinement to `W2.Spec.forsTree _ _ _ _ 0` -/

private theorem exec_forsTree_base {α : Type} (pos : BitVec 43) (t : Fin 8) (sk : SecretKey)
    (targetLeaf : Nat) (htgt : targetLeaf < 2 ^ 14)
    (startPair : Nat) (hsp : startPair < 2 ^ 13)
    (s : MachineState) (fuel : Nat)
    (k : Execution → α)
    (cont : (Bytes 16 × (Fin 1 → Bytes 16) × Bytes 16) → OracleComp HashSpec α)
    (hpc : s.pc = pcAt IDX_procForsTree)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = posW0Base pos)
    (hs9 : s.getReg s9 = BitVec.ofNat 64 t.val)
    (ha0 : s.getReg a0 = 0#64)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 startPair)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hsk : SkLoaded sk s)
    (hmtgt : s.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf)
    (hcont : ∀ (res : Bytes 16 × (Fin 1 → Bytes 16) × Bytes 16) (s' : MachineState)
        (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_FORS_BASE_MAX →
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 res.1 →
      s'.getReg a1 = hi64 res.1 →
      CalleeSavedEq s s' →
      (ForsInSubtree targetLeaf 0 startPair →
        ForsHarvestLoaded 0 res.2.1 res.2.2 s' ∧
        (∀ a : Word, OutsideForsHit (s.getReg sp).toNat 0 a → s'.getMem a = s.getMem a)) →
      (¬ ForsInSubtree targetLeaf 0 startPair →
        ∀ a : Word, OutsideForsMiss (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
      (fun r => k (r.charge cyc 4)) <$> Riscv.execute signImage fuel' s' = cont res) :
    k <$> Riscv.execute signImage (fuel + S_FORS_BASE_MAX) s =
      (forsTree pos t sk targetLeaf 0 startPair >>= cont) := by
  -- 198: bne a0 zero -> NOT taken -> 214
  have hf213 : fetch signImage s = some (.base (.BNE a0 zero 0x17c#13)) :=
    fetch_sign (i := 198) hpc rfl
  have hbr0 : Steps signImage s 1 1 (s.setPC (pcAt 199)) :=
    (step_bne_not_taken hf213 (by rw [ha0, getReg_zero])).of_state_eq (by rw [hpc]; rfl)
  set st1 := s.setPC (pcAt 199)
  -- blkForsBasePrf (203..222 -> 223)
  have hblkPrf := (pathRun_sound cfgNA signImage (pcAt 212) st1 30 (pcAt 199)
    stGpS11 blkForsBasePrf.res blkForsBasePrf (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st1 (pcAt 199) rfl hgp hs11] at hblkPrf
  set st2 := blkForsBasePrf.res.toState st1
  have h2o := blkForsBasePrf_out st1
  have h2_cs : CalleeSavedEq s st2 := blkForsBasePrf_cs st1 hgp hs11
  have h2_t5 : st2.getReg t5 = BitVec.ofNat 64 startPair := h2o.2.2.2.1.trans ha1
  have h2_ra : st2.getReg ra = s.getReg ra := h2o.2.2.2.2.1
  -- 219: ecall -> qPrf2Fors
  have hf234 : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := 212) h2o.1 rfl
  have hv2 : hashArgumentsValid st2 = true := by
    unfold hashArgumentsValid
    rw [show st2.getReg .x10 = 0x2000#64 from h2o.2.2.2.2.2.2.1,
      show st2.getReg .x11 = 64#64 from h2o.2.2.2.2.2.2.2.1,
      show st2.getReg .x12 = 0x2180#64 from h2o.2.2.2.2.2.2.2.2.1]; decide
  have hqPrf : hashInput st2 = qPrf2Fors (pos48 pos) (addr16 t.val) (addr16 startPair) sk := by
    have h10 : (st2.getReg .x10).toNat % 8 = 0 := by rw [h2o.2.2.2.2.2.2.1]; decide
    rw [hashInput_eq_words st2 0 h2o.2.2.2.2.2.2.2.1 (by decide) h10, h2o.2.2.2.2.2.2.1]
    have hrw : st2.readWords 0x2000#64 8 =
        [ hdrW0 TAG_PRF2_FORS 0 (pos48 pos), hdrW1 (addr16 t.val) (addr16 startPair) 0 0,
          sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
          0#64, 0#64 ] := by
      simp only [MachineState.readWords]
      refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
      · rw [h2o.2.2.2.2.2.2.2.2.2.1, show st1.getReg s10 = posW0Base pos from hs10]
        exact posW0Base_or_tag pos TAG_PRF2_FORS
      refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
      · change st2.getMem 0x2008#64 = _
        rw [h2o.2.2.2.2.2.2.2.2.2.2.1, show st1.getReg a1 = BitVec.ofNat 64 startPair from ha1,
          show st1.getReg s9 = BitVec.ofNat 64 t.val from hs9]
        exact w1_2_eq t.val startPair (by have := t.isLt; omega) (by omega)
      refine (List.cons.injEq ..).mpr ⟨h2o.2.2.2.2.2.2.2.2.2.2.2.1.trans hsk.1, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h2o.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsk.2.1, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h2o.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsk.2.2.1, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h2o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsk.2.2.2, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h2o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      exact (List.cons.injEq ..).mpr ⟨h2o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
    rw [hrw]; exact queryOfWords_qPrf2Fors (pos48 pos) (addr16 t.val) (addr16 startPair) sk
  have hprePrf := hbr0.trans hblkPrf
  have hfs1 : fuel + S_FORS_BASE_MAX =
      ((fuel + (blkForsBaseL0.res.steps + 1 + blkForsBaseL1.res.steps + 1 +
        blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps +
        blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1)) + 1) +
      (1 + blkForsBasePrf.res.steps) := by
    unfold S_FORS_BASE_MAX; ring
  rw [hfs1, map_execute_steps hprePrf _ k, map_execute_hash _ hf234 h2o.2.2.2.2.2.1 hv2, hqPrf]
  unfold forsTree hashPrf2Fors
  rw [bind_assoc, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun prfAns => ?_
  simp only [Function.comp_def, pure_bind]
  rw [show (qPrf2Fors (pos48 pos) (addr16 t.val) (addr16 startPair) sk).blocks = 1 from
    blocks_qPrf2Fors .., Nat.mul_one]
  set sec0 := (splitPrf2 prfAns).1
  set sec1 := (splitPrf2 prfAns).2
  set st3 := writeHash st2 prfAns
  have h3_args : ForsHashArgs st3 :=
    ⟨(getReg_writeHash _ _ a0).trans h2o.2.2.2.2.2.2.1,
     (getReg_writeHash _ _ a1).trans h2o.2.2.2.2.2.2.2.1,
     (getReg_writeHash _ _ a2).trans h2o.2.2.2.2.2.2.2.2.1⟩
  have h3_pc : st3.pc = pcAt 213 := by rw [pc_writeHash, h2o.1]; decide
  have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash _ _ _).trans h2o.2.1
  have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash _ _ _).trans h2o.2.2.1
  have h3_t5 : st3.getReg t5 = BitVec.ofNat 64 startPair := (getReg_writeHash _ _ _).trans h2_t5
  have h3_ra : st3.getReg ra = s.getReg ra := (getReg_writeHash _ _ _).trans h2_ra
  have h3_cs : CalleeSavedEq s st3 := calleeSaved_trans h2_cs (calleeSaved_writeHash st2 prfAns)
  have h3_w := getMem_writeHash_2180 st2 prfAns h2o.2.2.2.2.2.2.2.2.1
  have h3_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → st3.getMem a = s.getMem a := by
    intro a ha
    rw [getMem_writeHash_2180_frame st2 prfAns a h2o.2.2.2.2.2.2.2.2.1 (by omega),
      blkForsBasePrf_frame st1 a (by omega)]
    rfl
  have h3_z0 : st3.getMem 0x2030#64 = 0#64 :=
    (getMem_writeHash_2180_frame st2 prfAns 0x2030#64 h2o.2.2.2.2.2.2.2.2.1
      (Or.inl (by decide))).trans h2o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3_z1 : st3.getMem 0x2038#64 = 0#64 :=
    (getMem_writeHash_2180_frame st2 prfAns 0x2038#64 h2o.2.2.2.2.2.2.2.2.1
      (Or.inl (by decide))).trans h2o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- blkForsBaseL0 (224..243 -> 244)
  have hblkL0 := (pathRun_sound cfgNA signImage (pcAt 233) st3 35 (pcAt 213)
    stForsHashZeros blkForsBaseL0.res blkForsBaseL0 (by intro _ h; cases h)).1
  rw [stForsHashZeros_toState_eq st3 (pcAt 213) h3_pc h3_gp h3_s11 h3_args h3_z0 h3_z1] at hblkL0
  set st4 := blkForsBaseL0.res.toState st3
  have h4o := blkForsBaseL0_out st3
  have h4_cs : CalleeSavedEq s st4 := calleeSaved_trans h3_cs (blkForsBaseL0_cs st3 h3_gp h3_s11)
  have h4_t5 : st4.getReg t5 = BitVec.ofNat 64 startPair := h4o.2.2.2.1.trans h3_t5
  have h4_ra : st4.getReg ra = s.getReg ra := h4o.2.2.2.2.1.trans h3_ra
  have h4_s0_lo : st4.getMem 0x21A0#64 = lo64 sec0 :=
    h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3_w.1.trans (lo64_splitPrf2_fst prfAns).symm)
  have h4_s0_hi : st4.getMem 0x21A8#64 = hi64 sec0 :=
    h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3_w.2.1.trans (hi64_splitPrf2_fst prfAns).symm)
  have h4_s1_lo : st4.getMem 0x21E0#64 = lo64 sec1 :=
    h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3_w.2.2.1.trans (lo64_splitPrf2_snd prfAns).symm)
  have h4_s1_hi : st4.getMem 0x21E8#64 = hi64 sec1 :=
    h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (h3_w.2.2.2.trans (hi64_splitPrf2_snd prfAns).symm)
  have h4_m0 : st4.getMem 0x2000#64 = hdrW0 TAG_FORS_LEAF 0 (pos48 pos) := by
    rw [h4o.2.2.2.2.2.2.2.2.2.1, h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs10]
    exact posW0Base_or_tag pos TAG_FORS_LEAF
  have h4_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → st4.getMem a = s.getMem a := by
    intro a ha; rw [blkForsBaseL0_frame st3 a ha, h3_frame a ha]
  -- 240: ecall -> qForsLeaf (2 * startPair) sec0
  have hf260 : fetch signImage st4 = some (.base .ECALL) := fetch_sign (i := 233) h4o.1 rfl
  have hv4 : hashArgumentsValid st4 = true := by
    unfold hashArgumentsValid
    rw [show st4.getReg .x10 = 0x2000#64 from h4o.2.2.2.2.2.2.1,
      show st4.getReg .x11 = 64#64 from h4o.2.2.2.2.2.2.2.1,
      show st4.getReg .x12 = 0x2180#64 from h4o.2.2.2.2.2.2.2.2.1]; decide
  have hqL0 : hashInput st4 = qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair)) sec0 := by
    have h10 : (st4.getReg .x10).toNat % 8 = 0 := by rw [h4o.2.2.2.2.2.2.1]; decide
    rw [hashInput_eq_words st4 0 h4o.2.2.2.2.2.2.2.1 (by decide) h10, h4o.2.2.2.2.2.2.1]
    have hrw : st4.readWords 0x2000#64 8 =
        [ hdrW0 TAG_FORS_LEAF 0 (pos48 pos), hdrW1 (addr16 t.val) (addr16 (2 * startPair)) 0 0,
          lo64 sec0, hi64 sec0, 0#64, 0#64, 0#64, 0#64 ] := by
      simp only [MachineState.readWords]
      refine (List.cons.injEq ..).mpr ⟨h4_m0, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
      · change st4.getMem 0x2008#64 = _
        rw [h4o.2.2.2.2.2.2.2.2.2.2.1, h3_t5, h3_cs.2.2.2.2.2.2.2.2.2.2.2.1, hs9]
        exact fors_w1_leaf0 t startPair hsp
      refine (List.cons.injEq ..).mpr ⟨h4o.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3_w.1.trans (lo64_splitPrf2_fst prfAns).symm), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h4o.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3_w.2.1.trans (hi64_splitPrf2_fst prfAns).symm), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      exact (List.cons.injEq ..).mpr ⟨h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
    rw [hrw]; exact queryOfWords_qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair)) sec0
  have hfs2 : fuel + (blkForsBaseL0.res.steps + 1 + blkForsBaseL1.res.steps + 1 +
      blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps +
      blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) =
      ((fuel + (blkForsBaseL1.res.steps + 1 + blkForsBaseChk.res.steps + 1 + 1 + 1 +
        blkForsBaseHarvL.res.steps + blkForsBaseHash.res.steps + 1 +
        blkForsBaseExit.res.steps + 1)) + 1) + blkForsBaseL0.res.steps := by ring
  rw [hfs2, map_execute_steps hblkL0, map_execute_hash _ hf260 h4o.2.2.2.2.2.1 hv4, hqL0]
  unfold hashForsLeaf
  rw [bind_assoc, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun l0Ans => ?_
  simp only [Function.comp_def, pure_bind]
  rw [show (qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair)) sec0).blocks = 1 from
    blocks_qForsLeaf .., Nat.mul_one]
  set l0 := trunc128 l0Ans
  set st5 := writeHash st4 l0Ans
  have h5_args : ForsHashArgs st5 :=
    ⟨(getReg_writeHash _ _ a0).trans h4o.2.2.2.2.2.2.1,
     (getReg_writeHash _ _ a1).trans h4o.2.2.2.2.2.2.2.1,
     (getReg_writeHash _ _ a2).trans h4o.2.2.2.2.2.2.2.2.1⟩
  have h5_pc : st5.pc = pcAt 234 := by rw [pc_writeHash, h4o.1]; decide
  have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash _ _ _).trans h4o.2.1
  have h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash _ _ _).trans h4o.2.2.1
  have h5_t5 : st5.getReg t5 = BitVec.ofNat 64 startPair := (getReg_writeHash _ _ _).trans h4_t5
  have h5_ra : st5.getReg ra = s.getReg ra := (getReg_writeHash _ _ _).trans h4_ra
  have h5_cs : CalleeSavedEq s st5 := calleeSaved_trans h4_cs (calleeSaved_writeHash st4 l0Ans)
  have h5_w := getMem_writeHash_2180 st4 l0Ans h4o.2.2.2.2.2.2.2.2.1
  have h5_wh_frame : ∀ a : Word, (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) → st5.getMem a = st4.getMem a :=
    fun a ha => getMem_writeHash_2180_frame st4 l0Ans a h4o.2.2.2.2.2.2.2.2.1 ha
  have h5_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → st5.getMem a = s.getMem a := by
    intro a ha; rw [h5_wh_frame a (by omega), h4_frame a ha]
  -- blkForsBaseL1 (245..258 -> 259)
  have hblkL1 := (pathRun_sound cfgNA signImage (pcAt 248) st5 25 (pcAt 234)
    stForsHashArgs blkForsBaseL1.res blkForsBaseL1 (by intro _ h; cases h)).1
  rw [stForsHashArgs_toState_eq st5 (pcAt 234) h5_pc h5_gp h5_s11 h5_args] at hblkL1
  set st6 := blkForsBaseL1.res.toState st5
  have h6o := blkForsBaseL1_out st5
  have h6_cs : CalleeSavedEq s st6 := calleeSaved_trans h5_cs (blkForsBaseL1_cs st5 h5_gp h5_s11)
  have h6_t5 : st6.getReg t5 = BitVec.ofNat 64 startPair := h6o.2.2.2.1.trans h5_t5
  have h6_ra : st6.getReg ra = s.getReg ra := h6o.2.2.2.2.1.trans h5_ra
  have h6_s0_lo : st6.getMem 0x21A0#64 = lo64 sec0 :=
    h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x21A0#64 (Or.inr (by decide))).trans h4_s0_lo)
  have h6_s0_hi : st6.getMem 0x21A8#64 = hi64 sec0 :=
    h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x21A8#64 (Or.inr (by decide))).trans h4_s0_hi)
  have h6_l0_lo : st6.getMem 0x21C0#64 = lo64 l0 :=
    h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h5_w.1.trans (lo64_trunc128 l0Ans).symm)
  have h6_l0_hi : st6.getMem 0x21C8#64 = hi64 l0 :=
    h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h5_w.2.1.trans (hi64_trunc128 l0Ans).symm)
  have h6_s1_lo : st6.getMem 0x21E0#64 = lo64 sec1 :=
    h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x21E0#64 (Or.inr (by decide))).trans h4_s1_lo)
  have h6_s1_hi : st6.getMem 0x21E8#64 = hi64 sec1 :=
    h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans ((h5_wh_frame 0x21E8#64 (Or.inr (by decide))).trans h4_s1_hi)
  have h6_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → st6.getMem a = s.getMem a := by
    intro a ha; rw [blkForsBaseL1_frame st5 a ha, h5_frame a ha]
  -- 255: ecall -> qForsLeaf (2 * startPair + 1) sec1
  have hf278 : fetch signImage st6 = some (.base .ECALL) := fetch_sign (i := 248) h6o.1 rfl
  have hv6 : hashArgumentsValid st6 = true := by
    unfold hashArgumentsValid
    rw [show st6.getReg .x10 = 0x2000#64 from h6o.2.2.2.2.2.2.1,
      show st6.getReg .x11 = 64#64 from h6o.2.2.2.2.2.2.2.1,
      show st6.getReg .x12 = 0x2180#64 from h6o.2.2.2.2.2.2.2.2.1]; decide
  have hqL1 : hashInput st6 = qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair + 1)) sec1 := by
    have h10 : (st6.getReg .x10).toNat % 8 = 0 := by rw [h6o.2.2.2.2.2.2.1]; decide
    rw [hashInput_eq_words st6 0 h6o.2.2.2.2.2.2.2.1 (by decide) h10, h6o.2.2.2.2.2.2.1]
    have hrw : st6.readWords 0x2000#64 8 =
        [ hdrW0 TAG_FORS_LEAF 0 (pos48 pos), hdrW1 (addr16 t.val) (addr16 (2 * startPair + 1)) 0 0,
          lo64 sec1, hi64 sec1, 0#64, 0#64, 0#64, 0#64 ] := by
      simp only [MachineState.readWords]
      refine (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x2000#64 (Or.inl (by decide))).trans h4_m0), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
      · change st6.getMem 0x2008#64 = _
        rw [h6o.2.2.2.2.2.2.2.2.2.2.1, h5_t5, h5_cs.2.2.2.2.2.2.2.2.2.2.2.1, hs9]
        exact fors_w1_leaf1 t startPair hsp
      refine (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x21E0#64 (Or.inr (by decide))).trans h4_s1_lo), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x21E8#64 (Or.inr (by decide))).trans h4_s1_hi), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x2020#64 (Or.inl (by decide))).trans h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.1), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x2028#64 (Or.inl (by decide))).trans h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), ?_⟩
      refine (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x2030#64 (Or.inl (by decide))).trans h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), ?_⟩
      exact (List.cons.injEq ..).mpr ⟨h6o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h5_wh_frame 0x2038#64 (Or.inl (by decide))).trans h4o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), rfl⟩
    rw [hrw]; exact queryOfWords_qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair + 1)) sec1
  have hfs3 : fuel + (blkForsBaseL1.res.steps + 1 + blkForsBaseChk.res.steps + 1 + 1 + 1 +
      blkForsBaseHarvL.res.steps + blkForsBaseHash.res.steps + 1 +
      blkForsBaseExit.res.steps + 1) =
      ((fuel + (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps +
        blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1)) + 1) +
      blkForsBaseL1.res.steps := by ring
  rw [hfs3, map_execute_steps hblkL1, map_execute_hash _ hf278 h6o.2.2.2.2.2.1 hv6, hqL1]
  rw [bind_assoc, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun l1Ans => ?_
  simp only [Function.comp_def, pure_bind]
  rw [show (qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair + 1)) sec1).blocks = 1 from
    blocks_qForsLeaf .., Nat.mul_one]
  set l1 := trunc128 l1Ans
  set st7 := writeHash st6 l1Ans
  have h7_args : ForsHashArgs st7 :=
    ⟨(getReg_writeHash _ _ a0).trans h6o.2.2.2.2.2.2.1,
     (getReg_writeHash _ _ a1).trans h6o.2.2.2.2.2.2.2.1,
     (getReg_writeHash _ _ a2).trans h6o.2.2.2.2.2.2.2.2.1⟩
  have h7_pc : st7.pc = pcAt 249 := by rw [pc_writeHash, h6o.1]; decide
  have h7_gp : st7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash _ _ _).trans h6o.2.1
  have h7_s11 : st7.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash _ _ _).trans h6o.2.2.1
  have h7_t5 : st7.getReg t5 = BitVec.ofNat 64 startPair := (getReg_writeHash _ _ _).trans h6_t5
  have h7_ra : st7.getReg ra = s.getReg ra := (getReg_writeHash _ _ _).trans h6_ra
  have h7_cs : CalleeSavedEq s st7 := calleeSaved_trans h6_cs (calleeSaved_writeHash st6 l1Ans)
  have h7_w := getMem_writeHash_2180 st6 l1Ans h6o.2.2.2.2.2.2.2.2.1
  have h7_wh_frame : ∀ a : Word, (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) → st7.getMem a = st6.getMem a :=
    fun a ha => getMem_writeHash_2180_frame st6 l1Ans a h6o.2.2.2.2.2.2.2.2.1 ha
  have h7_s0_lo : st7.getMem 0x21A0#64 = lo64 sec0 := (h7_wh_frame 0x21A0#64 (Or.inr (by decide))).trans h6_s0_lo
  have h7_s0_hi : st7.getMem 0x21A8#64 = hi64 sec0 := (h7_wh_frame 0x21A8#64 (Or.inr (by decide))).trans h6_s0_hi
  have h7_l0_lo : st7.getMem 0x21C0#64 = lo64 l0 := (h7_wh_frame 0x21C0#64 (Or.inr (by decide))).trans h6_l0_lo
  have h7_l0_hi : st7.getMem 0x21C8#64 = hi64 l0 := (h7_wh_frame 0x21C8#64 (Or.inr (by decide))).trans h6_l0_hi
  have h7_s1_lo : st7.getMem 0x21E0#64 = lo64 sec1 := (h7_wh_frame 0x21E0#64 (Or.inr (by decide))).trans h6_s1_lo
  have h7_s1_hi : st7.getMem 0x21E8#64 = hi64 sec1 := (h7_wh_frame 0x21E8#64 (Or.inr (by decide))).trans h6_s1_hi
  have h7_l1_lo : st7.getMem 0x2180#64 = lo64 l1 := h7_w.1.trans (lo64_trunc128 l1Ans).symm
  have h7_l1_hi : st7.getMem 0x2188#64 = hi64 l1 := h7_w.2.1.trans (hi64_trunc128 l1Ans).symm
  have h7_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → st7.getMem a = s.getMem a := by
    intro a ha; rw [h7_wh_frame a (by omega), h6_frame a ha]
  have h7_tgt : st7.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf :=
    (h7_frame 0x3368#64 (Or.inr (by decide))).trans hmtgt
  -- Shared join at `IDX_forsBaseHash` (301) for all 3 harvest branches (miss / left / right)
  have hjoin : ∀ (stJ : MachineState) (fuelJ cycHarv : Nat),
      stJ.pc = pcAt IDX_forsBaseHash →
      stJ.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      stJ.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      stJ.getReg t5 = BitVec.ofNat 64 startPair →
      stJ.getReg ra = s.getReg ra →
      CalleeSavedEq s stJ →
      ForsHashArgs stJ →
      stJ.getMem 0x21C0#64 = lo64 l0 →
      stJ.getMem 0x21C8#64 = hi64 l0 →
      stJ.getMem 0x2180#64 = lo64 l1 →
      stJ.getMem 0x2188#64 = hi64 l1 →
      (ForsInSubtree targetLeaf 0 startPair →
        ForsHarvestLoaded 0
          (fun _ => if (targetLeaf == 2 * startPair) then l1 else l0)
          (if (targetLeaf == 2 * startPair) then sec0 else sec1) stJ ∧
        (∀ a : Word, OutsideForsHit (s.getReg sp).toNat 0 a → stJ.getMem a = s.getMem a)) →
      (¬ ForsInSubtree targetLeaf 0 startPair →
        ∀ a : Word, OutsideForsMiss (s.getReg sp).toNat a → stJ.getMem a = s.getMem a) →
      fuel + (blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) ≤ fuelJ →
      cycHarv ≤ blkForsBaseChk.res.cycles + 1 + 1 + 1 + blkForsBaseHarvL.res.cycles →
      (fun r => k (((((((r.charge cycHarv 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          blkForsBaseL1.res.cycles 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          blkForsBaseL0.res.cycles 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          (1 + blkForsBasePrf.res.cycles) 0)) <$> Riscv.execute signImage fuelJ stJ =
        ((do
          let parent ← hashForsNode pos t 1 startPair l0 l1
          let inLeft := targetLeaf == 2 * startPair
          let auth : Fin 1 → Bytes 16 := fun _ => if inLeft then l1 else l0
          let skVal := if inLeft then sec0 else sec1
          pure (parent, auth, skVal)) >>= cont) := by
    intro stJ fuelJ cycHarv hJ_pc hJ_gp hJ_s11 hJ_t5 hJ_ra hJ_cs hJ_args
      hJ_l0lo hJ_l0hi hJ_l1lo hJ_l1hi hJ_hit hJ_miss hJ_f hJ_c
    have hblkH := (pathRun_sound cfgNA signImage (pcAt 289) stJ 30 (pcAt IDX_forsBaseHash)
      stForsHashArgs blkForsBaseHash.res blkForsBaseHash (by intro _ h; cases h)).1
    rw [stForsHashArgs_toState_eq stJ (pcAt IDX_forsBaseHash) hJ_pc hJ_gp hJ_s11 hJ_args] at hblkH
    set stH := blkForsBaseHash.res.toState stJ
    have hHo := blkForsBaseHash_out stJ
    have hH_cs : CalleeSavedEq s stH := calleeSaved_trans hJ_cs (blkForsBaseHash_cs stJ hJ_gp hJ_s11)
    have hH_ra : stH.getReg ra = s.getReg ra := hHo.2.2.2.1.trans hJ_ra
    have hf322 : fetch signImage stH = some (.base .ECALL) := fetch_sign (i := 289) hHo.1 rfl
    have hvH : hashArgumentsValid stH = true := by
      unfold hashArgumentsValid
      rw [show stH.getReg .x10 = 0x2000#64 from hHo.2.2.2.2.2.1,
        show stH.getReg .x11 = 64#64 from hHo.2.2.2.2.2.2.1,
        show stH.getReg .x12 = 0x2180#64 from hHo.2.2.2.2.2.2.2.1]; decide
    have hqN : hashInput stH = qForsNode (pos48 pos) (addr16 t.val) (addr16 1) (addr16 startPair) l0 l1 := by
      have h10 : (stH.getReg .x10).toNat % 8 = 0 := by rw [hHo.2.2.2.2.2.1]; decide
      rw [hashInput_eq_words stH 0 hHo.2.2.2.2.2.2.1 (by decide) h10, hHo.2.2.2.2.2.1]
      have hrw : stH.readWords 0x2000#64 8 =
          [ hdrW0 TAG_FORS_NODE 0 (pos48 pos), hdrW1 (addr16 t.val) (addr16 1) (addr16 startPair) 0,
            lo64 l0, hi64 l0, lo64 l1, hi64 l1, 0#64, 0#64 ] := by
        simp only [MachineState.readWords]
        refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
        · rw [hHo.2.2.2.2.2.2.2.2.1, hJ_cs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs10]
          exact posW0Base_or_tag pos TAG_FORS_NODE
        refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
        · change stH.getMem 0x2008#64 = _
          rw [hHo.2.2.2.2.2.2.2.2.2.1, hJ_t5, hJ_cs.2.2.2.2.2.2.2.2.2.2.2.1, hs9]
          exact fors_w1_baseNode t startPair hsp
        refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.1.trans hJ_l0lo, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.1.trans hJ_l0hi, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hJ_l1lo, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hJ_l1hi, ?_⟩
        refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        exact (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
      rw [hrw]; exact queryOfWords_qForsNode (pos48 pos) (addr16 t.val) (addr16 1) (addr16 startPair) l0 l1
    have hfuelJ_eq : fuelJ = ((fuelJ - blkForsBaseHash.res.steps - 1) + 1) + blkForsBaseHash.res.steps := by
      omega
    rw [hfuelJ_eq, map_execute_steps hblkH, map_execute_hash _ hf322 hHo.2.2.2.2.1 hvH, hqN]
    unfold hashForsNode
    rw [bind_assoc, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun pAns => ?_
    simp only [Function.comp_def, pure_bind]
    rw [show (qForsNode (pos48 pos) (addr16 t.val) (addr16 1) (addr16 startPair) l0 l1).blocks = 1 from
      blocks_qForsNode .., Nat.mul_one]
    set parent := trunc128 pAns
    set stP := writeHash stH pAns
    have hP_pc : stP.pc = pcAt 290 := by rw [pc_writeHash, hHo.1]; decide
    have hP_gp : stP.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash _ _ _).trans hHo.2.1
    have hP_s11 : stP.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash _ _ _).trans hHo.2.2.1
    have hP_ra : stP.getReg ra = s.getReg ra := (getReg_writeHash _ _ _).trans hH_ra
    have hP_cs : CalleeSavedEq s stP := calleeSaved_trans hH_cs (calleeSaved_writeHash stH pAns)
    have hP_w := getMem_writeHash_2180 stH pAns hHo.2.2.2.2.2.2.2.1
    have hP_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → stP.getMem a = stJ.getMem a := by
      intro a ha
      rw [getMem_writeHash_2180_frame stH pAns a hHo.2.2.2.2.2.2.2.1 (by omega),
        blkForsBaseHash_frame stJ a (by omega)]
    have hblkE := (pathRun_sound cfgNA signImage (pcAt 292) stP 10 (pcAt 290)
      stGpS11 blkForsBaseExit.res blkForsBaseExit (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq stP (pcAt 290) hP_pc hP_gp hP_s11] at hblkE
    set stE := blkForsBaseExit.res.toState stP
    have hEo := blkForsBaseExit_out stP
    have hE_ra : stE.getReg ra = s.getReg ra := hEo.2.2.2.trans hP_ra
    have hf325 : fetch signImage stE = some (.base (.JALR zero ra 0#12)) := fetch_sign (i := 292) hEo.1 rfl
    have hret : Steps signImage stE 1 1 (stE.setPC (s.getReg ra)) :=
      (step_jalr hf325).of_state_eq (by simp only [setReg_zero, hE_ra, mask_even_ra _ hra])
    have hexit := hblkE.trans hret
    have hfuelE : fuelJ - blkForsBaseHash.res.steps - 1 =
        (fuelJ - blkForsBaseHash.res.steps - 1 - (blkForsBaseExit.res.steps + 1)) +
        (blkForsBaseExit.res.steps + 1) := by omega
    rw [hfuelE, map_execute_steps hexit]
    set cycTot := (1 + blkForsBasePrf.res.cycles) + ORACLE_QUERY_RISCV_CYCLES +
      blkForsBaseL0.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkForsBaseL1.res.cycles +
      ORACLE_QUERY_RISCV_CYCLES + cycHarv + blkForsBaseHash.res.cycles +
      ORACLE_QUERY_RISCV_CYCLES + (blkForsBaseExit.res.cycles + 1)
    have hch : (fun r : Execution =>
        k ((((((((((r.charge (blkForsBaseExit.res.cycles + 1) 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          blkForsBaseHash.res.cycles 0).charge cycHarv 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          blkForsBaseL1.res.cycles 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          blkForsBaseL0.res.cycles 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
          (1 + blkForsBasePrf.res.cycles) 0)) =
        (fun r : Execution => k (r.charge cycTot 4)) := by
      funext r; simp only [charge_charge, cycTot, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
    rw [hch]
    have hE_mem_eq : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) →
        (stE.setPC (s.getReg ra)).getMem a = stJ.getMem a := fun a ha => by
      rw [getMem_setPC, blkForsBaseExit_getMem, hP_frame a ha]
    exact hcont
      (parent, (fun _ => if (targetLeaf == 2 * startPair) then l1 else l0),
        if (targetLeaf == 2 * startPair) then sec0 else sec1)
      (stE.setPC (s.getReg ra))
      (fuelJ - blkForsBaseHash.res.steps - 1 - (blkForsBaseExit.res.steps + 1)) cycTot
      (by omega) (by unfold C_FORS_BASE_MAX; omega) rfl
      (hEo.2.1.trans (hP_w.1.trans (lo64_trunc128 pAns).symm))
      (hEo.2.2.1.trans (hP_w.2.1.trans (hi64_trunc128 pAns).symm))
      (calleeSaved_trans hP_cs (blkForsBaseExit_cs stP hP_gp hP_s11))
      (fun hin => by
        obtain ⟨hhv, hfr⟩ := hJ_hit hin
        refine ⟨⟨?_, ?_, ?_⟩, fun a ha => (hE_mem_eq a ha.1.1).trans (hfr a ha)⟩
        · rw [hE_mem_eq 0x3200#64 (Or.inr (by decide))]; exact hhv.1
        · rw [hE_mem_eq 0x3208#64 (Or.inr (by decide))]; exact hhv.2.1
        · intro j
          have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
          have hlo : (0x3210#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat ≥ 0x2200 := by
            rw [hj0]; decide
          have hhi : (0x3218#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat ≥ 0x2200 := by
            rw [hj0]; decide
          exact ⟨(hE_mem_eq _ (Or.inr hlo)).trans (hhv.2.2 j).1,
                 (hE_mem_eq _ (Or.inr hhi)).trans (hhv.2.2 j).2⟩)
      (fun hnot a ha => (hE_mem_eq a ha.1).trans (hJ_miss hnot a ha))
  -- Execute blkForsBaseChk (260..261 -> 262)
  have hblkC := (pathRun_sound cfgNA signImage (pcAt 251) st7 10 (pcAt 249)
    stGpS11 blkForsBaseChk.res blkForsBaseChk (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st7 (pcAt 249) h7_pc h7_gp h7_s11] at hblkC
  set st8 := blkForsBaseChk.res.toState st7
  have h8o := blkForsBaseChk_out st7
  have h8_cs : CalleeSavedEq s st8 := calleeSaved_trans h7_cs (blkForsBaseChk_cs st7 h7_gp h7_s11)
  have h8_t0 : st8.getReg t0 = BitVec.ofNat 64 targetLeaf := h8o.2.2.2.1.trans h7_tgt
  have h8_t1 : st8.getReg t1 = BitVec.ofNat 64 targetLeaf >>> 1 := by
    rw [h8o.2.2.2.2.1, h7_tgt]
  have h8_t5 : st8.getReg t5 = BitVec.ofNat 64 startPair := h8o.2.2.2.2.2.1.trans h7_t5
  have h8_ra : st8.getReg ra = s.getReg ra := h8o.2.2.2.2.2.2.trans h7_ra
  have hf281 : fetch signImage st8 = some (.base (.BNE t1 t5 0x50#13)) := fetch_sign (i := 251) h8o.1 rfl
  by_cases hin : ForsInSubtree targetLeaf 0 startPair
  · -- IN SUBTREE: 281 not taken -> 282: andi t2 t0 1 -> 283: bne t2 zero -> HarvL or HarvR
    have heq_sub : st8.getReg t1 = st8.getReg t5 := by
      rw [h8_t1, h8_t5]; exact (base_inSubtree_iff targetLeaf startPair htgt hsp).mpr hin
    have hbr1 : Steps signImage st8 1 1 (st8.setPC (pcAt 252)) :=
      (step_bne_not_taken hf281 heq_sub).of_state_eq (by rw [h8o.1]; rfl)
    set st9 := st8.setPC (pcAt 252)
    have hf282 : fetch signImage st9 = some (.base (.ANDI t2 t0 0x1#12)) := fetch_sign (i := 252) rfl rfl
    set st10 := (st9.setReg t2 (BitVec.ofNat 64 targetLeaf &&& 1#64)).setPC (pcAt 253)
    have hst282 : Steps signImage st9 1 1 st10 :=
      (step_andi hf282).of_state_eq (by
        rw [show st9.getReg t0 = BitVec.ofNat 64 targetLeaf from h8_t0,
          show signExtend12 0x1#12 = 1#64 by decide]; rfl)
    have h10_t2 : st10.getReg t2 = BitVec.ofNat 64 targetLeaf &&& 1#64 := by
      rw [show st10.getReg t2 = (st9.setReg t2 _).getReg t2 from getReg_setPC]
      exact getReg_setReg_eq (by decide)
    have h10_gp : st10.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      rw [show st10.getReg gp = (st9.setReg t2 _).getReg gp from getReg_setPC,
        getReg_setReg_ne' (by decide)]; exact h8o.2.1
    have h10_s11 : st10.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := by
      rw [show st10.getReg s11 = (st9.setReg t2 _).getReg s11 from getReg_setPC,
        getReg_setReg_ne' (by decide)]; exact h8o.2.2.1
    have h10_t5 : st10.getReg t5 = BitVec.ofNat 64 startPair := by
      rw [show st10.getReg t5 = (st9.setReg t2 _).getReg t5 from getReg_setPC,
        getReg_setReg_ne' (by decide)]; exact h8_t5
    have h10_ra : st10.getReg ra = s.getReg ra := by
      rw [show st10.getReg ra = (st9.setReg t2 _).getReg ra from getReg_setPC,
        getReg_setReg_ne' (by decide)]; exact h8_ra
    have h10_cs_step : CalleeSavedEq st8 st10 :=
      ⟨by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl,
       by rw [getReg_setPC, getReg_setReg_ne' (by decide)]; rfl⟩
    have h10_cs : CalleeSavedEq s st10 := calleeSaved_trans h8_cs h10_cs_step
    have h10_mem : ∀ a : Word, st10.getMem a = st7.getMem a := fun a => by
      simp only [st10, st9, st8, getMem_setPC, getMem_setReg, blkForsBaseChk_getMem]
    have hf283 : fetch signImage st10 = some (.base (.BNE t2 zero 0x28#13)) := fetch_sign (i := 253) rfl rfl
    by_cases hL : targetLeaf = 2 * startPair
    · -- LEFT LEAF (`HarvL`, 284 -> 301)
      have h10_z : st10.getReg t2 = st10.getReg zero := by
        rw [h10_t2, getReg_zero]; exact (base_inLeft_iff targetLeaf startPair hin htgt).mpr hL
      have hbr2 : Steps signImage st10 1 1 (st10.setPC (pcAt 254)) :=
        (step_bne_not_taken hf283 h10_z).of_state_eq rfl
      set st11 := st10.setPC (pcAt 254)
      have hblkHL := (pathRun_sound cfgNA signImage (pcAt IDX_forsBaseHash) st11 15 (pcAt 254)
        stGpS11 blkForsBaseHarvL.res blkForsBaseHarvL (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq st11 (pcAt 254) rfl h10_gp h10_s11] at hblkHL
      set st12 := blkForsBaseHarvL.res.toState st11
      have h12o := blkForsBaseHarvL_out st11
      have hstepsHL : Steps signImage st7
          (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps)
          (blkForsBaseChk.res.cycles + 1 + 1 + 1 + blkForsBaseHarvL.res.cycles) st12 :=
        Steps.of_eq (hblkC.trans (hbr1.trans (hst282.trans (hbr2.trans hblkHL)))) (by ring) (by ring)
      have hfsL : fuel + (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps +
          blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) =
          (fuel + (blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1)) +
          (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps) := by ring
      rw [hfsL, map_execute_steps hstepsHL]
      have hbeqT : (targetLeaf == 2 * startPair) = true := beq_iff_eq.mpr hL
      exact hjoin st12 _ _ h12o.1 h12o.2.1 h12o.2.2.1 (h12o.2.2.2.1.trans h10_t5)
        (h12o.2.2.2.2.1.trans h10_ra) (calleeSaved_trans h10_cs (blkForsBaseHarvL_cs st11 h10_gp h10_s11))
        (by exact h7_args)
        ((blkForsBaseHarvL_frame st11 0x21C0#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l0_lo))
        ((blkForsBaseHarvL_frame st11 0x21C8#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l0_hi))
        ((blkForsBaseHarvL_frame st11 0x2180#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l1_lo))
        ((blkForsBaseHarvL_frame st11 0x2188#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l1_hi))
        (fun _ => by
          simp only [hbeqT, ↓reduceIte]
          refine ⟨⟨h12o.2.2.2.2.2.1.trans ((h10_mem _).trans h7_s0_lo),
                   h12o.2.2.2.2.2.2.1.trans ((h10_mem _).trans h7_s0_hi), fun j => ?_⟩, ?_⟩
          · have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            simp only [hj0, Nat.mul_zero, BitVec.add_zero]
            exact ⟨h12o.2.2.2.2.2.2.2.1.trans ((h10_mem _).trans h7_l1_lo),
                   h12o.2.2.2.2.2.2.2.2.trans ((h10_mem _).trans h7_l1_hi)⟩
          · intro a ha
            rw [blkForsBaseHarvL_frame st11 a ha.2, getMem_setPC, h10_mem a, h7_frame a ha.1.1])
        (fun hnot => absurd hin hnot) le_rfl le_rfl
    · -- RIGHT LEAF (`HarvR`, 293 -> 301)
      have h10_nz : st10.getReg t2 ≠ st10.getReg zero := by
        rw [h10_t2, getReg_zero]; intro h0; exact hL ((base_inLeft_iff targetLeaf startPair hin htgt).mp h0)
      have hpcR : pcAt 253 + signExtend13 0x28#13 = pcAt IDX_forsBaseRight := by decide
      have hbr2 : Steps signImage st10 1 1 (st10.setPC (pcAt IDX_forsBaseRight)) :=
        (step_bne_taken hf283 h10_nz).of_state_eq (by
          change st10.setPC (pcAt 253 + signExtend13 0x28#13) = _; rw [hpcR])
      set st11 := st10.setPC (pcAt IDX_forsBaseRight)
      have hblkHR := (pathRun_sound cfgNA signImage (pcAt IDX_forsBaseHash) st11 15 (pcAt IDX_forsBaseRight)
        stGpS11 blkForsBaseHarvR.res blkForsBaseHarvR (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq st11 (pcAt IDX_forsBaseRight) rfl h10_gp h10_s11] at hblkHR
      set st12 := blkForsBaseHarvR.res.toState st11
      have h12o := blkForsBaseHarvR_out st11
      have hstepsHR : Steps signImage st7
          (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvR.res.steps)
          (blkForsBaseChk.res.cycles + 1 + 1 + 1 + blkForsBaseHarvR.res.cycles) st12 :=
        Steps.of_eq (hblkC.trans (hbr1.trans (hst282.trans (hbr2.trans hblkHR)))) (by ring) (by ring)
      have hfsR : fuel + (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps +
          blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) =
          (fuel + (blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) + 1) +
          (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvR.res.steps) := by
        simp only [show blkForsBaseHarvL.res.steps = 9 from rfl, show blkForsBaseHarvR.res.steps = 8 from rfl]
        ring
      rw [hfsR, map_execute_steps hstepsHR]
      have hbeqF : (targetLeaf == 2 * startPair) = false := beq_false_of_ne hL
      exact hjoin st12 _ _ h12o.1 h12o.2.1 h12o.2.2.1 (h12o.2.2.2.1.trans h10_t5)
        (h12o.2.2.2.2.1.trans h10_ra) (calleeSaved_trans h10_cs (blkForsBaseHarvR_cs st11 h10_gp h10_s11))
        (by exact h7_args)
        ((blkForsBaseHarvR_frame st11 0x21C0#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l0_lo))
        ((blkForsBaseHarvR_frame st11 0x21C8#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l0_hi))
        ((blkForsBaseHarvR_frame st11 0x2180#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l1_lo))
        ((blkForsBaseHarvR_frame st11 0x2188#64 (Or.inl (by decide))).trans ((h10_mem _).trans h7_l1_hi))
        (fun _ => by
          simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨h12o.2.2.2.2.2.1.trans ((h10_mem _).trans h7_s1_lo),
                   h12o.2.2.2.2.2.2.1.trans ((h10_mem _).trans h7_s1_hi), fun j => ?_⟩, ?_⟩
          · have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            simp only [hj0, Nat.mul_zero, BitVec.add_zero]
            exact ⟨h12o.2.2.2.2.2.2.2.1.trans ((h10_mem _).trans h7_l0_lo),
                   h12o.2.2.2.2.2.2.2.2.trans ((h10_mem _).trans h7_l0_hi)⟩
          · intro a ha
            rw [blkForsBaseHarvR_frame st11 a ha.2, getMem_setPC, h10_mem a, h7_frame a ha.1.1])
        (fun hnot => absurd hin hnot) (Nat.le_succ _)
        (by
          simp only [show blkForsBaseHarvL.res.cycles = 9 from rfl, show blkForsBaseHarvR.res.cycles = 8 from rfl]
          exact Nat.add_le_add_left (by decide) _)
  · -- MISS: 281 taken -> 301 (`IDX_forsBaseHash`), harvest buffer untouched!
    have hne_sub : st8.getReg t1 ≠ st8.getReg t5 := by
      rw [h8_t1, h8_t5]; intro h0; exact hin ((base_inSubtree_iff targetLeaf startPair htgt hsp).mp h0)
    have hpcH : pcAt 251 + signExtend13 0x50#13 = pcAt IDX_forsBaseHash := by decide
    have hbrM : Steps signImage st8 1 1 (st8.setPC (pcAt IDX_forsBaseHash)) :=
      (step_bne_taken hf281 hne_sub).of_state_eq (by rw [h8o.1, hpcH])
    have hstepsM := hblkC.trans hbrM
    have hfsM : fuel + (blkForsBaseChk.res.steps + 1 + 1 + 1 + blkForsBaseHarvL.res.steps +
        blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) =
        (fuel + (blkForsBaseHash.res.steps + 1 + blkForsBaseExit.res.steps + 1) +
          (1 + 1 + blkForsBaseHarvL.res.steps)) + (blkForsBaseChk.res.steps + 1) := by ring
    rw [hfsM, map_execute_steps hstepsM]
    exact hjoin (st8.setPC (pcAt IDX_forsBaseHash)) _ _ rfl h8o.2.1 h8o.2.2.1 h8_t5 h8_ra h8_cs
      (by exact h7_args)
      h7_l0_lo h7_l0_hi h7_l1_lo h7_l1_hi
      (fun h => absurd h hin)
      (fun _ a ha => h7_frame a ha.1)
      (Nat.le_add_right _ _)
      ((Nat.le_add_right _ 1).trans ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ _)))

/-! #### Top-level symbolic height `h ≤ 13` refinement of `procForsTree` (`idx 198..360`) to `W2.Spec.forsTree` -/

theorem exec_forsTree {α : Type} (pos : BitVec 43) (t : Fin 8) (sk : SecretKey)
    (targetLeaf : Nat) (htgt : targetLeaf < 2 ^ 14) (h : Nat) :
    ∀ (startPair : Nat) (s : MachineState) (fuel : Nat)
      (k : Execution → α)
      (cont : (Bytes 16 × (Fin (h + 1) → Bytes 16) × Bytes 16) → OracleComp HashSpec α),
      h ≤ 13 →
      startPair % 2 ^ h = 0 →
      startPair + 2 ^ h ≤ 2 ^ 13 →
      s.pc = pcAt IDX_procForsTree →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s10 = posW0Base pos →
      s.getReg s9 = BitVec.ofNat 64 t.val →
      s.getReg a0 = BitVec.ofNat 64 h →
      s.getReg a1 = BitVec.ofNat 64 startPair →
      0xF00000 + 48 * h ≤ (s.getReg sp).toNat →
      (s.getReg sp).toNat ≤ MEMORY_BYTES →
      (s.getReg sp).toNat % 16 = 0 →
      (s.getReg ra).toNat % 2 = 0 →
      SkLoaded sk s →
      s.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf →
      (∀ (res : Bytes 16 × (Fin (h + 1) → Bytes 16) × Bytes 16) (s' : MachineState)
          (fuel' cyc : Nat),
        fuel ≤ fuel' →
        cyc ≤ C_FORS_MAX h →
        s'.pc = s.getReg ra →
        s'.getReg a0 = lo64 res.1 →
        s'.getReg a1 = hi64 res.1 →
        CalleeSavedEq s s' →
        (ForsInSubtree targetLeaf h startPair →
          ForsHarvestLoaded h res.2.1 res.2.2 s' ∧
          (∀ a : Word, OutsideForsHit (s.getReg sp).toNat h a → s'.getMem a = s.getMem a)) →
        (¬ ForsInSubtree targetLeaf h startPair →
          ∀ a : Word, OutsideForsMiss (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge cyc (forsTreeCompressions h))) <$>
          Riscv.execute signImage fuel' s' = cont res) →
      k <$> Riscv.execute signImage (fuel + S_FORS_MAX h) s =
        (forsTree pos t sk targetLeaf h startPair >>= cont) := by
  induction h with
  | zero =>
    intro startPair s fuel k cont _ _ hsp hpc hgp hs11 hs10 hs9 ha0 ha1 _ _ _ hra hsk hmtgt hcont
    exact exec_forsTree_base pos t sk targetLeaf htgt startPair (by simp at hsp; omega)
      s fuel k cont hpc hgp hs11 hs10 hs9 ha0 ha1 hra hsk hmtgt hcont
  | succ h ih =>
    intro startPair s fuel k cont hh hdiv hsp hpc hgp hs11 hs10 hs9 ha0 ha1
      hsp_lo hsp_hi hsp_al hra hsk hmtgt hcont
    have hpow_succ : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
    have hsp_lt : startPair < 2 ^ 13 := by
      have hpos : 0 < 2 ^ (h + 1) := Nat.pos_of_ne_zero (by positivity)
      omega
    have hdiv_h : startPair % 2 ^ h = 0 := by
      have hdvd : 2 ^ h ∣ startPair := dvd_trans ⟨2, by rw [Nat.pow_succ]⟩ (Nat.dvd_of_mod_eq_zero hdiv)
      exact Nat.mod_eq_zero_of_dvd hdvd
    -- Stack offset validity helper on initial `s.getReg sp`
    have hsp_sub_valid : ∀ (m : Nat), m ∈ [32, 40, 48] →
        accessValid (s.getReg sp + BitVec.ofNat 64 (2 ^ 64 - m)) 8 = true := by
      intro m hm
      have hm_b : 0 < m ∧ m ≤ 48 ∧ m % 8 = 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide
      have hnat := sp_sub_toNat (s.getReg sp) m hm_b.1 (by omega)
      exact accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)
    -- 198: bne a0 zero -> TAKEN -> forsRec (326)
    have hf213 : fetch signImage s = some (.base (.BNE a0 zero 0x17c#13)) :=
      fetch_sign (i := 198) hpc rfl
    have ha0_ne : s.getReg a0 ≠ s.getReg zero := by
      rw [ha0, getReg_zero]; intro h0; have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega)] at this
      omega
    have hpcRec : pcAt 198 + signExtend13 0x17c#13 = pcAt IDX_forsRec := by decide
    have hbrRec : Steps signImage s 1 1 (s.setPC (pcAt IDX_forsRec)) :=
      (step_bne_taken hf213 ha0_ne).of_state_eq (by rw [hpc]; change s.setPC (pcAt 198 + signExtend13 0x17c#13) = _; rw [hpcRec])
    set st1 := s.setPC (pcAt IDX_forsRec)
    -- blkForsRecEnter (304..311 -> 202)
    have hoblE : ∀ o ∈ blkForsRecEnter.res.st.obl, o.holds st1 := by
      intro o ho; simp only [blkForsRecEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact hsp_sub_valid 32 (by decide)
      · exact hsp_sub_valid 40 (by decide)
      · exact hsp_sub_valid 48 (by decide)
    have hblkE := (pathRun_sound cfgNA signImage (pcAt IDX_procForsTree) st1 15 (pcAt IDX_forsRec)
      stGpS11 blkForsRecEnter.res blkForsRecEnter hoblE).1
    rw [stGpS11_toState_eq st1 (pcAt IDX_forsRec) rfl hgp hs11] at hblkE
    set st2 := blkForsRecEnter.res.toState st1
    have h2o := blkForsRecEnter_out st1
    have h2_s2_11 := blkForsRecEnter_s2_11 st1
    have h2_sp_nat : (st2.getReg sp).toNat = (s.getReg sp).toNat - 48 := by
      rw [h2o.2.1]; exact sp_sub_toNat (s.getReg sp) 48 (by omega) (by omega)
    have h2_a0 : st2.getReg a0 = BitVec.ofNat 64 h := by
      rw [h2o.2.2.2.2.2.2.2.2.2.1, show st1.getReg a0 = BitVec.ofNat 64 (h + 1) from ha0]
      exact bv64_add_neg1 h (by omega)
    have hsp32 : (s.getReg sp + 18446744073709551584#64).toNat = (s.getReg sp).toNat - 32 :=
      sp_sub_toNat (s.getReg sp) 32 (by omega) (by omega)
    have hsp40 : (s.getReg sp + 18446744073709551576#64).toNat = (s.getReg sp).toNat - 40 :=
      sp_sub_toNat (s.getReg sp) 40 (by omega) (by omega)
    have hsp48 : (s.getReg sp + 18446744073709551568#64).toNat = (s.getReg sp).toNat - 48 :=
      sp_sub_toNat (s.getReg sp) 48 (by omega) (by omega)
    have h2_frame : ∀ a : Word, OutsideForsMiss (s.getReg sp).toNat a → st2.getMem a = s.getMem a := by
      intro a ha
      refine Result.toState_getMem_frame blkForsRecEnter.res st1 a ?_
      intro p hp; simp only [blkForsRecEnter.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · intro heq; have hto := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at hto
        rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp32] at hto
        rcases ha.2 with h1 | h2 <;> omega
      · intro heq; have hto := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at hto
        rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp40] at hto
        rcases ha.2 with h1 | h2 <;> omega
      · intro heq; have hto := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at hto
        rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp48] at hto
        rcases ha.2 with h1 | h2 <;> omega
    have h2_saved_ra : st2.getMem (st2.getReg sp) = s.getReg ra := by
      rw [h2o.2.1, Result_toState_getMem]; dsimp only [blkForsRecEnter.res]
      rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp48, hsp32]; omega),
          memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp48, hsp40]; omega),
          memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]
      rfl
    have h2_saved_s0 : st2.getMem (st2.getReg sp + 8#64) = s.getReg s0 := by
      rw [h2o.2.1, Result_toState_getMem]; dsimp only [blkForsRecEnter.res]
      have hsp8a := sp48_off_toNat (s.getReg sp) 8 (by omega) (by omega)
      rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp8a, hsp32]; omega),
          memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp8a, hsp40])]
      rfl
    have h2_saved_s1 : st2.getMem (st2.getReg sp + 16#64) = s.getReg s1 := by
      rw [h2o.2.1, Result_toState_getMem]; dsimp only [blkForsRecEnter.res]
      have hsp16a := sp48_off_toNat (s.getReg sp) 16 (by omega) (by omega)
      rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st1.getReg Reg.x2 = s.getReg sp from rfl, hsp16a, hsp32])]
      rfl
    have h2_sk : SkLoaded sk st2 :=
      ⟨(h2_frame 0x20#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.1,
       (h2_frame 0x28#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.1,
       (h2_frame 0x30#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.2.1,
       (h2_frame 0x38#64 ⟨Or.inl (by decide), Or.inl (by decide)⟩).trans hsk.2.2.2⟩
    have h2_tgt : st2.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf :=
      (h2_frame 0x3368#64 ⟨Or.inr (by decide), Or.inl (by decide)⟩).trans hmtgt
    -- Helper for stack offsets from `st2.getReg sp = sp - 48`
    have h2_sp_off : ∀ (off : Nat), off ≤ 40 → off % 8 = 0 →
        (st2.getReg sp + BitVec.ofNat 64 off).toNat = (s.getReg sp).toNat - (48 - off) ∧
        accessValid (st2.getReg sp + BitVec.ofNat 64 off) 8 = true := by
      intro off hoff1 hoff8
      have hnat : (st2.getReg sp + BitVec.ofNat 64 off).toNat = (s.getReg sp).toNat - (48 - off) := by
        rw [h2o.2.1]; exact sp48_off_toNat (s.getReg sp) off (by omega) (by omega)
      exact ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩
    have hpreE := hbrRec.trans hblkE
    have hfsRec1 : fuel + S_FORS_MAX (h + 1) =
        ((fuel + S_FORS_MAX h + (S_FORS_REC_MAX - (1 + blkForsRecEnter.res.steps))) + S_FORS_MAX h) +
        (1 + blkForsRecEnter.res.steps) := by
      simp only [S_FORS_MAX, S_FORS_REC_MAX,
        show blkForsRecEnter.res.steps = 8 from rfl,
        show blkForsRecMid.res.steps = 7 from rfl,
        show blkForsRecChk.res.steps = 4 from rfl,
        show blkForsRecDir.res.steps = 4 from rfl,
        show blkForsRecPickL.res.steps = 4 from rfl,
        show blkForsRecPreHash.res.steps = 21 from rfl,
        show blkForsRecPostHash.res.steps = 6 from rfl]
      ring
    rw [hfsRec1, map_execute_steps hpreE _ k]
    unfold forsTree
    rw [bind_assoc]
    -- LEFT RECURSIVE CALL: `ih startPair`
    exact ih startPair st2
      (fuel + S_FORS_MAX h + (S_FORS_REC_MAX - (1 + blkForsRecEnter.res.steps)))
      (fun r => k (r.charge (1 + blkForsRecEnter.res.cycles) 0)) _
      (by omega) hdiv_h (by omega) h2o.1 h2o.2.2.1 h2o.2.2.2.1
      (h2o.2.2.2.2.1.trans hs10) (h2o.2.2.2.2.2.1.trans hs9) h2_a0
      (h2o.2.2.2.2.2.2.2.2.2.2.trans ha1)
      (by rw [h2_sp_nat]; omega) (by rw [h2_sp_nat]; omega) (by rw [h2_sp_nat]; omega)
      (by rw [h2o.2.2.2.2.2.2.2.2.1]; decide) h2_sk h2_tgt
      (fun leftRes st3 fuel3 cyc3 hf3 hcyc3 h3_pc h3_a0 h3_a1 h3_cs h3_hit h3_miss => by
        rw [bind_assoc]
        have h3_sp_eq : st3.getReg sp = st2.getReg sp := h3_cs.1
        have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h3_cs.2.1.trans h2o.2.2.1
        have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
          h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2o.2.2.2.1
        have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 (h + 1) := h3_cs.2.2.1.trans (h2o.2.2.2.2.2.2.1.trans ha0)
        have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 startPair := h3_cs.2.2.2.1.trans (h2o.2.2.2.2.2.2.2.1.trans ha1)
        have h3_s10 : st3.getReg s10 = posW0Base pos := h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2o.2.2.2.2.1.trans hs10)
        have h3_s9 : st3.getReg s9 = BitVec.ofNat 64 t.val := h3_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2o.2.2.2.2.2.1.trans hs9)
        have h3_out_any : ∀ a : Word, OutsideForsHit (st2.getReg sp).toNat h a → st3.getMem a = st2.getMem a := by
          intro a ha
          by_cases hinL : ForsInSubtree targetLeaf h startPair
          · exact (h3_hit hinL).2 a ha
          · exact h3_miss hinL a ha.1
        -- blkForsRecMid (312..318 -> 202)
        have hoblM : ∀ o ∈ blkForsRecMid.res.st.obl, o.holds st3 := by
          intro o ho; simp only [blkForsRecMid.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · change accessValid (st3.getReg sp + 32#64) 8 = true
            rw [h3_sp_eq]; exact (h2_sp_off 32 (by omega) (by decide)).2
          · change accessValid (st3.getReg sp + 24#64) 8 = true
            rw [h3_sp_eq]; exact (h2_sp_off 24 (by omega) (by decide)).2
        have hblkM := (pathRun_sound cfgNA signImage (pcAt IDX_procForsTree) st3 15 (pcAt 301)
          stGpS11 blkForsRecMid.res blkForsRecMid hoblM).1
        rw [stGpS11_toState_eq st3 (pcAt 301) (h3_pc.trans h2o.2.2.2.2.2.2.2.2.1) h3_gp h3_s11] at hblkM
        set st4 := blkForsRecMid.res.toState st3
        have h4o := blkForsRecMid_out st3
        have h4_cs : CalleeSavedEq st2 st4 := calleeSaved_trans h3_cs (blkForsRecMid_cs st3 h3_gp h3_s11)
        have h4_sp_eq : st4.getReg sp = st2.getReg sp := h4o.2.1.trans h3_sp_eq
        have h4_a0 : st4.getReg a0 = BitVec.ofNat 64 h := by
          rw [h4o.2.2.2.2.2.2.2.2.2.1, h3_s0]
          exact bv64_add_neg1 h (by omega)
        have h4_a1 : st4.getReg a1 = BitVec.ofNat 64 (startPair + 2 ^ h) := by
          rw [h4o.2.2.2.2.2.2.2.2.2.2, h3_s1]
          have hsub_eq : BitVec.ofNat 64 (h + 1) + 18446744073709551615#64 = BitVec.ofNat 64 h := by
            rw [← h3_s0]; exact h4_a0
          rw [h3_s0, hsub_eq]
          have hm : (BitVec.ofNat 64 h).toNat % 64 = h := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 from rfl,
            Nat.shiftLeft_eq, Nat.one_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show 2 ^ h < 2 ^ 64 by
              exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : h < 13)) (by decide)),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have h4_frame_mid : ∀ a : Word,
            a ≠ st2.getReg sp + 24#64 → a ≠ st2.getReg sp + 32#64 → st4.getMem a = st3.getMem a := by
          intro a hne24 hne32
          refine Result.toState_getMem_frame blkForsRecMid.res st3 a ?_
          intro p hp; simp only [blkForsRecMid.res, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · change a ≠ st3.getReg sp + 32#64; rw [h3_sp_eq]; exact hne32
          · change a ≠ st3.getReg sp + 24#64; rw [h3_sp_eq]; exact hne24
        have h4_left_lo : st4.getMem (st2.getReg sp + 24#64) = lo64 leftRes.1 := by
          rw [Result_toState_getMem]; dsimp only [blkForsRecMid.res]
          have h24 := (h2_sp_off 24 (by omega) (by decide)).1
          have h32 := (h2_sp_off 32 (by omega) (by decide)).1
          rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st3.getReg Reg.x2 = st2.getReg sp from h3_sp_eq, h24, h32]; omega),
              memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st3.getReg Reg.x2 = st2.getReg sp from h3_sp_eq])]
          exact h3_a0
        have h4_left_hi : st4.getMem (st2.getReg sp + 32#64) = hi64 leftRes.1 := by
          rw [Result_toState_getMem]; dsimp only [blkForsRecMid.res]
          rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st3.getReg Reg.x2 = st2.getReg sp from h3_sp_eq])]
          exact h3_a1
        have h4_low_eq : ∀ a : Word, a.toNat < 0xF00000 → st4.getMem a = st3.getMem a := by
          intro a ha
          apply h4_frame_mid a
          · intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 24 (by omega) (by decide)).1] at this; omega
          · intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 32 (by omega) (by decide)).1] at this; omega
        have h4_sk : SkLoaded sk st4 :=
          ⟨(h4_low_eq 0x20#64 (by decide)).trans ((h3_out_any 0x20#64 ⟨⟨Or.inl (by decide), Or.inl (by decide)⟩, Or.inl (by decide)⟩).trans h2_sk.1),
           (h4_low_eq 0x28#64 (by decide)).trans ((h3_out_any 0x28#64 ⟨⟨Or.inl (by decide), Or.inl (by decide)⟩, Or.inl (by decide)⟩).trans h2_sk.2.1),
           (h4_low_eq 0x30#64 (by decide)).trans ((h3_out_any 0x30#64 ⟨⟨Or.inl (by decide), Or.inl (by decide)⟩, Or.inl (by decide)⟩).trans h2_sk.2.2.1),
           (h4_low_eq 0x38#64 (by decide)).trans ((h3_out_any 0x38#64 ⟨⟨Or.inl (by decide), Or.inl (by decide)⟩, Or.inl (by decide)⟩).trans h2_sk.2.2.2)⟩
        have h4_tgt : st4.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf :=
          (h4_low_eq 0x3368#64 (by decide)).trans
            ((h3_out_any 0x3368#64 ⟨⟨Or.inr (by decide), Or.inl (by decide)⟩, Or.inr (by simp only [BitVec.toNat_ofNat]; omega)⟩).trans h2_tgt)
        have hfuel3_split : fuel3 =
            ((fuel3 - blkForsRecMid.res.steps - S_FORS_MAX h) + S_FORS_MAX h) + blkForsRecMid.res.steps := by
          have : blkForsRecMid.res.steps ≤ S_FORS_REC_MAX - (1 + blkForsRecEnter.res.steps) := by
            simp only [S_FORS_REC_MAX,
              show blkForsRecEnter.res.steps = 8 from rfl,
              show blkForsRecMid.res.steps = 7 from rfl,
              show blkForsRecChk.res.steps = 4 from rfl,
              show blkForsRecDir.res.steps = 4 from rfl,
              show blkForsRecPickL.res.steps = 4 from rfl,
              show blkForsRecPreHash.res.steps = 21 from rfl,
              show blkForsRecPostHash.res.steps = 6 from rfl]; decide
          omega
        rw [hfuel3_split, map_execute_steps hblkM]
        -- RIGHT RECURSIVE CALL: `ih (startPair + 2 ^ h)`
        exact ih (startPair + 2 ^ h) st4 (fuel3 - blkForsRecMid.res.steps - S_FORS_MAX h)
          (fun r => k (((r.charge blkForsRecMid.res.cycles 0).charge cyc3 (forsTreeCompressions h)).charge
            (1 + blkForsRecEnter.res.cycles) 0)) _
          (by omega) (by rw [Nat.add_mod, hdiv_h, Nat.mod_self]; simp) (by omega)
          h4o.1 h4o.2.2.1 h4o.2.2.2.1 (h4o.2.2.2.2.1.trans h3_s10) (h4o.2.2.2.2.2.1.trans h3_s9)
          h4_a0 h4_a1
          (by rw [h4_sp_eq, h2_sp_nat]; omega) (by rw [h4_sp_eq, h2_sp_nat]; omega)
          (by rw [h4_sp_eq, h2_sp_nat]; omega)
          (by rw [h4o.2.2.2.2.2.2.2.2.1]; decide) h4_sk h4_tgt
          (fun rightRes st5 fuel5 cyc5 hf5 hcyc5 h5_pc h5_a0 h5_a1 h5_cs h5_hit h5_miss => by
            rw [bind_assoc]
            have h5_sp_eq : st5.getReg sp = st2.getReg sp := h5_cs.1.trans h4_sp_eq
            have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1.trans h4o.2.2.1
            have h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
              h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h4o.2.2.2.1
            have h5_s0 : st5.getReg s0 = BitVec.ofNat 64 (h + 1) := h5_cs.2.2.1.trans (h4o.2.2.2.2.2.2.1.trans h3_s0)
            have h5_s1 : st5.getReg s1 = BitVec.ofNat 64 startPair := h5_cs.2.2.2.1.trans (h4o.2.2.2.2.2.2.2.1.trans h3_s1)
            have h5_s10 : st5.getReg s10 = posW0Base pos := h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4o.2.2.2.2.1.trans h3_s10)
            have h5_s9 : st5.getReg s9 = BitVec.ofNat 64 t.val := h5_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4o.2.2.2.2.2.1.trans h3_s9)
            have h5_cs_2 : CalleeSavedEq st2 st5 := calleeSaved_trans h4_cs h5_cs
            have h5_out_any : ∀ a : Word, OutsideForsHit (st2.getReg sp).toNat h a → st5.getMem a = st4.getMem a := by
              intro a ha
              rw [← h4_sp_eq] at ha
              by_cases hinR : ForsInSubtree targetLeaf h (startPair + 2 ^ h)
              · exact (h5_hit hinR).2 a ha
              · exact h5_miss hinR a ha.1
            -- Stack frame `[sp - 48, sp)` preserved across BOTH recursive calls!
            have h5_stack_eq : ∀ (off : Nat), off ≤ 40 → off % 8 = 0 →
                st5.getMem (st2.getReg sp + BitVec.ofNat 64 off) = st4.getMem (st2.getReg sp + BitVec.ofNat 64 off) := by
              intro off ho1 ho8
              have hnat := (h2_sp_off off ho1 ho8).1
              apply h5_out_any
              exact ⟨⟨Or.inr (by omega), Or.inr (by rw [h2_sp_nat]; omega)⟩, Or.inr (by omega)⟩
            have h5_saved_ra : st5.getMem (st2.getReg sp) = s.getReg ra := by
              have h0 := h5_stack_eq 0 (by omega) (by decide)
              simp only [BitVec.add_zero] at h0
              rw [h0, h4_frame_mid (st2.getReg sp)
                (by intro heq; have := congrArg BitVec.toNat heq; rw [h2_sp_nat, (h2_sp_off 24 (by omega) (by decide)).1] at this; omega)
                (by intro heq; have := congrArg BitVec.toNat heq; rw [h2_sp_nat, (h2_sp_off 32 (by omega) (by decide)).1] at this; omega),
                h3_out_any (st2.getReg sp) ⟨⟨Or.inr (by rw [h2_sp_nat]; omega), Or.inr le_rfl⟩, Or.inr (by rw [h2_sp_nat]; omega)⟩,
                h2_saved_ra]
            have h5_saved_s0 : st5.getMem (st2.getReg sp + 8#64) = s.getReg s0 := by
              have h8 := h5_stack_eq 8 (by omega) (by decide)
              rw [h8, h4_frame_mid _
                (by intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 8 (by omega) (by decide)).1, (h2_sp_off 24 (by omega) (by decide)).1] at this; omega)
                (by intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 8 (by omega) (by decide)).1, (h2_sp_off 32 (by omega) (by decide)).1] at this; omega),
                h3_out_any _ ⟨⟨Or.inr (by rw [(h2_sp_off 8 (by omega) (by decide)).1]; omega), Or.inr (by rw [(h2_sp_off 8 (by omega) (by decide)).1, h2_sp_nat]; omega)⟩,
                  Or.inr (by rw [(h2_sp_off 8 (by omega) (by decide)).1]; omega)⟩,
                h2_saved_s0]
            have h5_saved_s1 : st5.getMem (st2.getReg sp + 16#64) = s.getReg s1 := by
              have h16 := h5_stack_eq 16 (by omega) (by decide)
              rw [h16, h4_frame_mid _
                (by intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 16 (by omega) (by decide)).1, (h2_sp_off 24 (by omega) (by decide)).1] at this; omega)
                (by intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 16 (by omega) (by decide)).1, (h2_sp_off 32 (by omega) (by decide)).1] at this; omega),
                h3_out_any _ ⟨⟨Or.inr (by rw [(h2_sp_off 16 (by omega) (by decide)).1]; omega), Or.inr (by rw [(h2_sp_off 16 (by omega) (by decide)).1, h2_sp_nat]; omega)⟩,
                  Or.inr (by rw [(h2_sp_off 16 (by omega) (by decide)).1]; omega)⟩,
                h2_saved_s1]
            have h5_left_lo : st5.getMem (st2.getReg sp + 24#64) = lo64 leftRes.1 :=
              (h5_stack_eq 24 (by omega) (by decide)).trans h4_left_lo
            have h5_left_hi : st5.getMem (st2.getReg sp + 32#64) = hi64 leftRes.1 :=
              (h5_stack_eq 32 (by omega) (by decide)).trans h4_left_hi
            have h5_tgt : st5.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf :=
              (h5_out_any 0x3368#64 ⟨⟨Or.inr (by decide), Or.inl (by decide)⟩, Or.inr (by simp only [BitVec.toNat_ofNat]; omega)⟩).trans h4_tgt
            have h5_out_s : ∀ a : Word, OutsideForsHit (s.getReg sp).toNat h a → st5.getMem a = s.getMem a := by
              intro a ha
              have ha2 : OutsideForsHit (st2.getReg sp).toNat h a :=
                ⟨⟨ha.1.1, by rcases ha.1.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by rw [h2_sp_nat]; omega)⟩, ha.2⟩
              have hne24 : a ≠ st2.getReg sp + 24#64 := by
                intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 24 (by omega) (by decide)).1] at this
                rcases ha.1.2 with h1 | h2 <;> omega
              have hne32 : a ≠ st2.getReg sp + 32#64 := by
                intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 32 (by omega) (by decide)).1] at this
                rcases ha.1.2 with h1 | h2 <;> omega
              rw [h5_out_any a ha2, h4_frame_mid a hne24 hne32, h3_out_any a ha2, h2_frame a ha.1]
            -- Shared join at `IDX_forsRecHash` (358) for all 3 branches (miss / pickR / pickL)
            let authTop : Fin (h + 2) → Bytes 16 := fun j =>
              if hj : j.val < h + 1 then
                (if targetLeaf < 2 * (startPair + 2 ^ h) then leftRes.2.1 else rightRes.2.1) ⟨j.val, hj⟩
              else
                if targetLeaf < 2 * (startPair + 2 ^ h) then rightRes.1 else leftRes.1
            let skTop : Bytes 16 := if targetLeaf < 2 * (startPair + 2 ^ h) then leftRes.2.2 else rightRes.2.2
            have hjoinR : ∀ (stJ : MachineState) (fuelJ cycHarv : Nat),
                stJ.pc = pcAt IDX_forsRecHash →
                stJ.getReg sp = st2.getReg sp →
                stJ.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
                stJ.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
                stJ.getReg s10 = posW0Base pos →
                stJ.getReg s9 = BitVec.ofNat 64 t.val →
                stJ.getReg s0 = BitVec.ofNat 64 (h + 1) →
                stJ.getReg s1 = BitVec.ofNat 64 startPair →
                stJ.getReg a0 = lo64 rightRes.1 →
                stJ.getReg a1 = hi64 rightRes.1 →
                CalleeSavedEq st5 stJ →
                stJ.getMem (st2.getReg sp) = s.getReg ra →
                stJ.getMem (st2.getReg sp + 8#64) = s.getReg s0 →
                stJ.getMem (st2.getReg sp + 16#64) = s.getReg s1 →
                stJ.getMem (st2.getReg sp + 24#64) = lo64 leftRes.1 →
                stJ.getMem (st2.getReg sp + 32#64) = hi64 leftRes.1 →
                (ForsInSubtree targetLeaf (h + 1) startPair →
                  ForsHarvestLoaded (h + 1) authTop skTop stJ ∧
                  (∀ a : Word, OutsideForsHit (s.getReg sp).toNat (h + 1) a → stJ.getMem a = s.getMem a)) →
                (¬ ForsInSubtree targetLeaf (h + 1) startPair →
                  ∀ a : Word, OutsideForsMiss (s.getReg sp).toNat a → stJ.getMem a = s.getMem a) →
                fuel + (blkForsRecPreHash.res.steps + 1 + blkForsRecPostHash.res.steps + 1) ≤ fuelJ →
                cycHarv ≤ blkForsRecChk.res.cycles + 1 + blkForsRecDir.res.cycles + 1 + blkForsRecPickL.res.cycles →
                (fun r => k (((((r.charge cycHarv 0).charge cyc5 (forsTreeCompressions h)).charge
                    blkForsRecMid.res.cycles 0).charge cyc3 (forsTreeCompressions h)).charge
                    (1 + blkForsRecEnter.res.cycles) 0)) <$> Riscv.execute signImage fuelJ stJ =
                  ((do
                    let parent ← hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) leftRes.1 rightRes.1
                    pure (parent, authTop, skTop)) >>= cont) := by
              intro stJ fuelJ cycHarv hJ_pc hJ_sp hJ_gp hJ_s11 hJ_s10 hJ_s9 hJ_s0 hJ_s1 hJ_a0 hJ_a1
                hJ_cs hJ_ra hJ_ss0 hJ_ss1 hJ_llo hJ_lhi hJ_hit hJ_miss hJ_f hJ_c
              have hoblH : ∀ o ∈ blkForsRecPreHash.res.st.obl, o.holds stJ := by
                intro o ho; simp only [blkForsRecPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
                rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
                · change (stJ.getReg sp + 32#64 : Word) ≠ 0x2000#64
                  rw [hJ_sp]; intro heq; have := congrArg BitVec.toNat heq
                  rw [(h2_sp_off 32 (by omega) (by decide)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
                · change (stJ.getReg sp + 32#64 : Word) ≠ 0x2008#64
                  rw [hJ_sp]; intro heq; have := congrArg BitVec.toNat heq
                  rw [(h2_sp_off 32 (by omega) (by decide)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
                · change accessValid (stJ.getReg sp + 32#64) 8 = true
                  rw [hJ_sp]; exact (h2_sp_off 32 (by omega) (by decide)).2
                · change (stJ.getReg sp + 24#64 : Word) ≠ 0x2000#64
                  rw [hJ_sp]; intro heq; have := congrArg BitVec.toNat heq
                  rw [(h2_sp_off 24 (by omega) (by decide)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
                · change (stJ.getReg sp + 24#64 : Word) ≠ 0x2008#64
                  rw [hJ_sp]; intro heq; have := congrArg BitVec.toNat heq
                  rw [(h2_sp_off 24 (by omega) (by decide)).1] at this; simp only [BitVec.toNat_ofNat] at this; omega
                · change accessValid (stJ.getReg sp + 24#64) 8 = true
                  rw [hJ_sp]; exact (h2_sp_off 24 (by omega) (by decide)).2
              have hblkH := (pathRun_sound cfgNA signImage (pcAt 346) stJ 30 (pcAt IDX_forsRecHash)
                stGpS11 blkForsRecPreHash.res blkForsRecPreHash hoblH).1
              rw [stGpS11_toState_eq stJ (pcAt IDX_forsRecHash) hJ_pc hJ_gp hJ_s11] at hblkH
              set stH := blkForsRecPreHash.res.toState stJ
              have hHo := blkForsRecPreHash_out stJ
              have hH_cs : CalleeSavedEq st5 stH := calleeSaved_trans hJ_cs (blkForsRecPreHash_cs stJ hJ_gp hJ_s11)
              have hf379 : fetch signImage stH = some (.base .ECALL) := fetch_sign (i := 346) hHo.1 rfl
              have hvH : hashArgumentsValid stH = true := by
                unfold hashArgumentsValid
                rw [show stH.getReg .x10 = 0x2000#64 from hHo.2.2.2.2.1,
                  show stH.getReg .x11 = 64#64 from hHo.2.2.2.2.2.1,
                  show stH.getReg .x12 = 0x2180#64 from hHo.2.2.2.2.2.2.1]; decide
              have hqN : hashInput stH =
                  qForsNode (pos48 pos) (addr16 t.val) (addr16 (h + 2)) (addr16 (startPair / 2 ^ (h + 1))) leftRes.1 rightRes.1 := by
                have h10 : (stH.getReg .x10).toNat % 8 = 0 := by rw [hHo.2.2.2.2.1]; decide
                rw [hashInput_eq_words stH 0 hHo.2.2.2.2.2.1 (by decide) h10, hHo.2.2.2.2.1]
                have hrw : stH.readWords 0x2000#64 8 =
                    [ hdrW0 TAG_FORS_NODE 0 (pos48 pos),
                      hdrW1 (addr16 t.val) (addr16 (h + 2)) (addr16 (startPair / 2 ^ (h + 1))) 0,
                      lo64 leftRes.1, hi64 leftRes.1, lo64 rightRes.1, hi64 rightRes.1, 0#64, 0#64 ] := by
                  simp only [MachineState.readWords]
                  refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
                  · rw [hHo.2.2.2.2.2.2.2.1, hJ_s10]; exact posW0Base_or_tag pos TAG_FORS_NODE
                  refine (List.cons.injEq ..).mpr ⟨?_, ?_⟩
                  · change stH.getMem 0x2008#64 = _
                    rw [hHo.2.2.2.2.2.2.2.2.1, hJ_s1, hJ_s0, hJ_s9]
                    exact fors_w1_recNode t h startPair hh hsp_lt
                  refine (List.cons.injEq ..).mpr ⟨by change stH.getMem 0x2010#64 = _; rw [hHo.2.2.2.2.2.2.2.2.2.1, hJ_sp, hJ_llo], ?_⟩
                  refine (List.cons.injEq ..).mpr ⟨by change stH.getMem 0x2018#64 = _; rw [hHo.2.2.2.2.2.2.2.2.2.2.1, hJ_sp, hJ_lhi], ?_⟩
                  refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.1.trans hJ_a0, ?_⟩
                  refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hJ_a1, ?_⟩
                  refine (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
                  exact (List.cons.injEq ..).mpr ⟨hHo.2.2.2.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
                rw [hrw]
                exact queryOfWords_qForsNode (pos48 pos) (addr16 t.val) (addr16 (h + 2))
                  (addr16 (startPair / 2 ^ (h + 1))) leftRes.1 rightRes.1
              have hfuelJ_eq : fuelJ = ((fuelJ - blkForsRecPreHash.res.steps - 1) + 1) + blkForsRecPreHash.res.steps := by
                omega
              rw [hfuelJ_eq, map_execute_steps hblkH, map_execute_hash _ hf379 hHo.2.2.2.1 hvH, hqN]
              unfold hashForsNode
              rw [bind_assoc, map_eq_bind_pure_comp, bind_assoc]
              refine bind_congr fun pAns => ?_
              simp only [Function.comp_def, pure_bind]
              rw [show (qForsNode (pos48 pos) (addr16 t.val) (addr16 (h + 2))
                (addr16 (startPair / 2 ^ (h + 1))) leftRes.1 rightRes.1).blocks = 1 from blocks_qForsNode .., Nat.mul_one]
              set parent := trunc128 pAns
              set stP := writeHash stH pAns
              have hP_pc : stP.pc = pcAt 347 := by rw [pc_writeHash, hHo.1]; decide
              have hP_gp : stP.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (getReg_writeHash _ _ _).trans hHo.2.1
              have hP_s11 : stP.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (getReg_writeHash _ _ _).trans hHo.2.2.1
              have hP_sp : stP.getReg sp = st2.getReg sp := (getReg_writeHash _ _ _).trans (hH_cs.1.trans h5_sp_eq)
              have hP_cs : CalleeSavedEq st5 stP := calleeSaved_trans hH_cs (calleeSaved_writeHash stH pAns)
              have hP_w := getMem_writeHash_2180 stH pAns hHo.2.2.2.2.2.2.1
              have hP_frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) → stP.getMem a = stJ.getMem a := by
                intro a ha
                rw [getMem_writeHash_2180_frame stH pAns a hHo.2.2.2.2.2.2.1 (by omega),
                  blkForsRecPreHash_frame stJ a (by omega)]
              have hoblP : ∀ o ∈ blkForsRecPostHash.res.st.obl, o.holds stP := by
                intro o ho; simp only [blkForsRecPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
                rcases ho with rfl | rfl | rfl
                · change accessValid (stP.getReg sp + 16#64) 8 = true
                  rw [hP_sp]; exact (h2_sp_off 16 (by omega) (by decide)).2
                · change accessValid (stP.getReg sp + 8#64) 8 = true
                  rw [hP_sp]; exact (h2_sp_off 8 (by omega) (by decide)).2
                · change accessValid (stP.getReg sp + 0#64) 8 = true
                  rw [hP_sp]; exact (h2_sp_off 0 (by omega) (by decide)).2
              have hblkP := (pathRun_sound cfgNA signImage (pcAt 353) stP 15 (pcAt 347)
                stGpS11 blkForsRecPostHash.res blkForsRecPostHash hoblP).1
              rw [stGpS11_toState_eq stP (pcAt 347) hP_pc hP_gp hP_s11] at hblkP
              set stE := blkForsRecPostHash.res.toState stP
              have hEo := blkForsRecPostHash_out stP
              have hEs2 := blkForsRecPostHash_s2_10 stP
              have hE_ra : stE.getReg ra = s.getReg ra := by
                rw [hEo.2.2.2.1, hP_sp, hP_frame _ (Or.inr (by rw [h2_sp_nat]; omega)), hJ_ra]
              have hE_s0 : stE.getReg s0 = s.getReg s0 := by
                rw [hEo.2.2.2.2.1, hP_sp, hP_frame _ (Or.inr (by rw [(h2_sp_off 8 (by omega) (by decide)).1]; omega)), hJ_ss0]
              have hE_s1 : stE.getReg s1 = s.getReg s1 := by
                rw [hEo.2.2.2.2.2.1, hP_sp, hP_frame _ (Or.inr (by rw [(h2_sp_off 16 (by omega) (by decide)).1]; omega)), hJ_ss1]
              have hE_sp : stE.getReg sp = s.getReg sp := by
                rw [hEo.2.2.2.2.2.2.1, hP_sp, h2o.2.1]; exact sp48_add_48 (s.getReg sp)
              have hE_cs : CalleeSavedEq s (stE.setPC (s.getReg ra)) := by
                have hP_2 := calleeSaved_trans h5_cs_2 hP_cs
                exact ⟨hE_sp, hEo.2.2.2.2.2.2.2.1.trans hgp.symm, hE_s0, hE_s1,
                  hEs2.1.trans (hP_2.2.2.2.2.1.trans h2_s2_11.1),
                  hEs2.2.1.trans (hP_2.2.2.2.2.2.1.trans h2_s2_11.2.1),
                  hEs2.2.2.1.trans (hP_2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.1),
                  hEs2.2.2.2.1.trans (hP_2.2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.2.1),
                  hEs2.2.2.2.2.1.trans (hP_2.2.2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.2.2.1),
                  hEs2.2.2.2.2.2.1.trans (hP_2.2.2.2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.2.2.2.1),
                  hEs2.2.2.2.2.2.2.1.trans (hP_2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.2.2.2.2.1),
                  hEs2.2.2.2.2.2.2.2.1.trans (hP_2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.2.2.2.2.2.1),
                  hEs2.2.2.2.2.2.2.2.2.trans (hP_2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s2_11.2.2.2.2.2.2.2.2.1),
                  hEo.2.2.2.2.2.2.2.2.trans hs11.symm⟩
              have hf386 : fetch signImage stE = some (.base (.JALR zero ra 0#12)) := fetch_sign (i := 353) hEo.1 rfl
              have hret : Steps signImage stE 1 1 (stE.setPC (s.getReg ra)) :=
                (step_jalr hf386).of_state_eq (by simp only [setReg_zero, hE_ra, mask_even_ra _ hra])
              have hexit := hblkP.trans hret
              have hfuelE : fuelJ - blkForsRecPreHash.res.steps - 1 =
                  (fuelJ - blkForsRecPreHash.res.steps - 1 - (blkForsRecPostHash.res.steps + 1)) +
                  (blkForsRecPostHash.res.steps + 1) := by omega
              rw [hfuelE, map_execute_steps hexit]
              set cycTot := (1 + blkForsRecEnter.res.cycles) + cyc3 + blkForsRecMid.res.cycles +
                cyc5 + cycHarv + blkForsRecPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
                (blkForsRecPostHash.res.cycles + 1)
              have hch : (fun r : Execution =>
                  k ((((((((r.charge (blkForsRecPostHash.res.cycles + 1) 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
                    blkForsRecPreHash.res.cycles 0).charge cycHarv 0).charge cyc5 (forsTreeCompressions h)).charge
                    blkForsRecMid.res.cycles 0).charge cyc3 (forsTreeCompressions h)).charge
                    (1 + blkForsRecEnter.res.cycles) 0)) =
                  (fun r : Execution => k (r.charge cycTot (forsTreeCompressions (h + 1)))) := by
                funext r; simp only [charge_charge, forsTreeCompressions, cycTot, Nat.two_mul, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
              rw [hch]
              have hE_mem_eq : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) →
                  (stE.setPC (s.getReg ra)).getMem a = stJ.getMem a := fun a ha => by
                rw [getMem_setPC, blkForsRecPostHash_getMem, hP_frame a ha]
              exact hcont (parent, authTop, skTop) (stE.setPC (s.getReg ra))
                (fuelJ - blkForsRecPreHash.res.steps - 1 - (blkForsRecPostHash.res.steps + 1)) cycTot
                (by omega) (by simp only [C_FORS_MAX, C_FORS_REC_MAX]; omega) rfl
                (hEo.2.1.trans (hP_w.1.trans (lo64_trunc128 pAns).symm))
                (hEo.2.2.1.trans (hP_w.2.1.trans (hi64_trunc128 pAns).symm))
                hE_cs
                (fun hin => by
                  obtain ⟨hhv, hfr⟩ := hJ_hit hin
                  refine ⟨⟨?_, ?_, ?_⟩, fun a ha => (hE_mem_eq a ha.1.1).trans (hfr a ha)⟩
                  · rw [hE_mem_eq 0x3200#64 (Or.inr (by decide))]; exact hhv.1
                  · rw [hE_mem_eq 0x3208#64 (Or.inr (by decide))]; exact hhv.2.1
                  · intro j
                    have hj_lt : j.val < h + 2 := j.isLt
                    have hlo : (0x3210#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat ≥ 0x2200 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                      have : (0x3210 : Nat) % 2 ^ 64 = 0x3210 := by decide
                      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                    have hhi : (0x3218#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat ≥ 0x2200 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                      have : (0x3218 : Nat) % 2 ^ 64 = 0x3218 := by decide
                      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                    exact ⟨(hE_mem_eq _ (Or.inr hlo)).trans (hhv.2.2 j).1,
                           (hE_mem_eq _ (Or.inr hhi)).trans (hhv.2.2 j).2⟩)
                (fun hnot a ha => (hE_mem_eq a ha.1).trans (hJ_miss hnot a ha))
            -- Execute blkForsRecChk (319..322 -> 323)
            have hblkC := (pathRun_sound cfgNA signImage (pcAt 312) st5 10 (pcAt 308)
              stGpS11 blkForsRecChk.res blkForsRecChk (by intro _ h; cases h)).1
            rw [stGpS11_toState_eq st5 (pcAt 308) (h5_pc.trans h4o.2.2.2.2.2.2.2.2.1) h5_gp h5_s11] at hblkC
            set st6 := blkForsRecChk.res.toState st5
            have h6o := blkForsRecChk_out st5
            have h6_cs : CalleeSavedEq st5 st6 := blkForsRecChk_cs st5 h5_gp h5_s11
            have h6_t0 : st6.getReg t0 = BitVec.ofNat 64 targetLeaf := h6o.2.2.2.2.2.1.trans h5_tgt
            have h6_t2 : st6.getReg t2 =
                BitVec.ofNat 64 targetLeaf >>> ((BitVec.ofNat 64 (h + 1) + 1#64).toNat % 64) := by
              rw [h6o.2.2.2.2.2.2.1, h5_tgt, h5_s0]
            have h6_t3 : st6.getReg t3 =
                BitVec.ofNat 64 startPair >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64) := by
              rw [h6o.2.2.2.2.2.2.2, h5_s1, h5_s0]
            have hf345 : fetch signImage st6 = some (.base (.BNE t2 t3 0x34#13)) := fetch_sign (i := 312) h6o.1 rfl
            have hfuel5_min : fuel + (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 +
                blkForsRecPickL.res.steps + blkForsRecPreHash.res.steps + 1 +
                blkForsRecPostHash.res.steps + 1) ≤ fuel5 := by
              have hrem_eq : S_FORS_REC_MAX - (1 + blkForsRecEnter.res.steps) - blkForsRecMid.res.steps =
                  blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 +
                  blkForsRecPickL.res.steps + blkForsRecPreHash.res.steps + 1 +
                  blkForsRecPostHash.res.steps + 1 := by
                simp only [S_FORS_REC_MAX,
                  show blkForsRecEnter.res.steps = 8 from rfl,
                  show blkForsRecMid.res.steps = 7 from rfl,
                  show blkForsRecChk.res.steps = 4 from rfl,
                  show blkForsRecDir.res.steps = 4 from rfl,
                  show blkForsRecPickL.res.steps = 4 from rfl,
                  show blkForsRecPreHash.res.steps = 21 from rfl,
                  show blkForsRecPostHash.res.steps = 6 from rfl]
              omega
            by_cases hin : ForsInSubtree targetLeaf (h + 1) startPair
            · -- IN SUBTREE: 345 not taken -> blkForsRecDir (324..327 -> 328) -> PickR or PickL
              have heq_sub : st6.getReg t2 = st6.getReg t3 := by
                rw [h6_t2, h6_t3]; exact (rec_inSubtree_iff targetLeaf h startPair hh htgt hsp_lt hdiv).mpr hin
              have hbr1 : Steps signImage st6 1 1 (st6.setPC (pcAt 313)) :=
                (step_bne_not_taken hf345 heq_sub).of_state_eq (by rw [h6o.1]; rfl)
              set st7 := st6.setPC (pcAt 313)
              have hblkD := (pathRun_sound cfgNA signImage (pcAt 317) st7 10 (pcAt 313)
                stGpS11 blkForsRecDir.res blkForsRecDir (by intro _ h; cases h)).1
              rw [stGpS11_toState_eq st7 (pcAt 313) rfl h6o.2.1 h6o.2.2.1] at hblkD
              set st8 := blkForsRecDir.res.toState st7
              have h8o := blkForsRecDir_out st7
              have h8_cs : CalleeSavedEq st5 st8 := calleeSaved_trans h6_cs (blkForsRecDir_cs st7 h6o.2.1 h6o.2.2.1)
              have h8_t2 : st8.getReg t2 =
                  ((BitVec.ofNat 64 targetLeaf >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64)) &&& 1#64) := by
                rw [h8o.2.2.2.2.2.1, show st7.getReg t0 = BitVec.ofNat 64 targetLeaf from h6_t0,
                  show st7.getReg s0 = BitVec.ofNat 64 (h + 1) from h6_cs.2.2.1.trans h5_s0]
              have h8_t4 : st8.getReg t4 = (BitVec.ofNat 64 (h + 1) <<< 4) + 12288#64 := by
                rw [h8o.2.2.2.2.2.2, show st7.getReg s0 = BitVec.ofNat 64 (h + 1) from h6_cs.2.2.1.trans h5_s0]
              have ht4_eq := t4_harv_addr h hh
              have ht4_val0 : accessValid (st8.getReg t4 + 528#64) 8 = true := by
                rw [h8_t4, ht4_eq.1]
                exact accessValid_8_of_bounds (by rw [ht4_eq.2.2.1]; omega) (by rw [ht4_eq.2.2.1]; unfold MEMORY_BYTES; omega)
              have ht4_val8 : accessValid (st8.getReg t4 + 536#64) 8 = true := by
                rw [h8_t4, ht4_eq.2.1]
                exact accessValid_8_of_bounds (by rw [ht4_eq.2.2.2]; omega) (by rw [ht4_eq.2.2.2]; unfold MEMORY_BYTES; omega)
              have h8_mem_eq : ∀ a : Word, st8.getMem a = st5.getMem a := fun a => by
                rw [blkForsRecDir_getMem, getMem_setPC, blkForsRecChk_getMem]
              have hf350 : fetch signImage st8 = some (.base (.BNE t2 zero 0x10#13)) := fetch_sign (i := 317) h8o.1 rfl
              by_cases hL : targetLeaf < 2 * (startPair + 2 ^ h)
              · -- TARGET IN LEFT SUBTREE: store `rightRoot` at `auth[h+1]` (`blkForsRecPickR`, 351..353 -> 358)
                have hinL : ForsInSubtree targetLeaf h startPair := ⟨hin.1, hL⟩
                have hnotR : ¬ ForsInSubtree targetLeaf h (startPair + 2 ^ h) := fun ⟨hloR, _⟩ => by omega
                have h8_z : st8.getReg t2 = st8.getReg zero := by
                  rw [h8_t2, getReg_zero]; exact (rec_inLeft_iff targetLeaf h startPair hh htgt hdiv hin).mpr hL
                have hbr2 : Steps signImage st8 1 1 (st8.setPC (pcAt 318)) :=
                  (step_bne_not_taken hf350 h8_z).of_state_eq (by rw [h8o.1]; rfl)
                set st9 := st8.setPC (pcAt 318)
                have hoblR : ∀ o ∈ blkForsRecPickR.res.st.obl, o.holds st9 := by
                  intro o ho; simp only [blkForsRecPickR.res, List.mem_cons, List.not_mem_nil, or_false] at ho
                  rcases ho with rfl | rfl
                  · exact ht4_val8
                  · exact ht4_val0
                have hblkPR := (pathRun_sound cfgNA signImage (pcAt IDX_forsRecHash) st9 10 (pcAt 318)
                  stGpS11 blkForsRecPickR.res blkForsRecPickR hoblR).1
                rw [stGpS11_toState_eq st9 (pcAt 318) rfl h8o.2.1 h8o.2.2.1] at hblkPR
                set st10 := blkForsRecPickR.res.toState st9
                have h10o := blkForsRecPickR_out st9
                have h10_cs : CalleeSavedEq st5 st10 := calleeSaved_trans h8_cs (blkForsRecPickR_cs st9 h8o.2.1 h8o.2.2.1)
                have h10_frame : ∀ a : Word,
                    a ≠ 0x3210#64 + BitVec.ofNat 64 (16 * (h + 1)) →
                    a ≠ 0x3218#64 + BitVec.ofNat 64 (16 * (h + 1)) →
                    st10.getMem a = st5.getMem a := by
                  intro a hne0 hne8
                  rw [← h8_mem_eq a]
                  refine Result.toState_getMem_frame blkForsRecPickR.res st9 a ?_
                  intro p hp; simp only [blkForsRecPickR.res, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · change a ≠ st8.getReg t4 + 536#64; rw [h8_t4, ht4_eq.2.1]; exact hne8
                  · change a ≠ st8.getReg t4 + 528#64; rw [h8_t4, ht4_eq.1]; exact hne0
                have h10_top_lo : st10.getMem (0x3210#64 + BitVec.ofNat 64 (16 * (h + 1))) = lo64 rightRes.1 := by
                  rw [Result_toState_getMem]; dsimp only [blkForsRecPickR.res]
                  rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st9.getReg Reg.x29 = st8.getReg t4 from rfl, h8_t4, ht4_eq.2.1, ht4_eq.2.2.1, ht4_eq.2.2.2]; omega),
                      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st9.getReg Reg.x29 = st8.getReg t4 from rfl, h8_t4, ht4_eq.1])]
                  exact h8o.2.2.2.1.trans (h6o.2.2.2.1.trans h5_a0)
                have h10_top_hi : st10.getMem (0x3218#64 + BitVec.ofNat 64 (16 * (h + 1))) = hi64 rightRes.1 := by
                  rw [Result_toState_getMem]; dsimp only [blkForsRecPickR.res]
                  rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st9.getReg Reg.x29 = st8.getReg t4 from rfl, h8_t4, ht4_eq.2.1])]
                  exact h8o.2.2.2.2.1.trans (h6o.2.2.2.2.1.trans h5_a1)
                have hstepsPR : Steps signImage st5
                    (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 + blkForsRecPickR.res.steps)
                    (blkForsRecChk.res.cycles + 1 + blkForsRecDir.res.cycles + 1 + blkForsRecPickR.res.cycles) st10 :=
                  Steps.of_eq (hblkC.trans (hbr1.trans (hblkD.trans (hbr2.trans hblkPR)))) (by ring) (by ring)
                have hfuelPR : fuel5 =
                    (fuel5 - (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 + blkForsRecPickR.res.steps)) +
                    (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 + blkForsRecPickR.res.steps) := by
                  simp only [show blkForsRecPickR.res.steps = 3 from rfl, show blkForsRecPickL.res.steps = 4 from rfl] at hfuel5_min ⊢; omega
                rw [hfuelPR, map_execute_steps hstepsPR]
                have h10_stack_ne : ∀ (off : Nat), off ≤ 40 → off % 8 = 0 →
                    st10.getMem (st2.getReg sp + BitVec.ofNat 64 off) = st5.getMem (st2.getReg sp + BitVec.ofNat 64 off) := by
                  intro off ho1 ho8
                  apply h10_frame
                  · intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off off ho1 ho8).1, ht4_eq.2.2.1] at this; omega
                  · intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off off ho1 ho8).1, ht4_eq.2.2.2] at this; omega
                exact hjoinR st10 _ _ h10o.1 (h10_cs.1.trans h5_sp_eq) h10o.2.1 h10o.2.2.1
                  (h10_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s10)
                  (h10_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s9)
                  (h10_cs.2.2.1.trans h5_s0) (h10_cs.2.2.2.1.trans h5_s1)
                  (h10o.2.2.2.1.trans (h8o.2.2.2.1.trans (h6o.2.2.2.1.trans h5_a0)))
                  (h10o.2.2.2.2.trans (h8o.2.2.2.2.1.trans (h6o.2.2.2.2.1.trans h5_a1)))
                  h10_cs
                  (by have := h10_stack_ne 0 (by omega) (by decide); simp only [BitVec.add_zero] at this; exact this.trans h5_saved_ra)
                  ((h10_stack_ne 8 (by omega) (by decide)).trans h5_saved_s0)
                  ((h10_stack_ne 16 (by omega) (by decide)).trans h5_saved_s1)
                  ((h10_stack_ne 24 (by omega) (by decide)).trans h5_left_lo)
                  ((h10_stack_ne 32 (by omega) (by decide)).trans h5_left_hi)
                  (fun _ => by
                    obtain ⟨hL_hv, _⟩ := h3_hit hinL
                    have h5_harv_eq : ∀ a : Word, 0x3200 ≤ a.toNat → a.toNat < 0x3210 + 16 * (h + 1) →
                        st10.getMem a = st3.getMem a := by
                      intro a ha1 ha2
                      rw [h10_frame a
                          (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.1] at this; omega)
                          (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.2] at this; omega),
                        h5_miss hnotR a ⟨Or.inr (by omega), Or.inl (by omega)⟩,
                        h4_low_eq a (by omega)]
                    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
                    · simp only [skTop, hL, ↓reduceIte]
                      rw [h5_harv_eq 0x3200#64 (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]
                      exact hL_hv.1
                    · simp only [skTop, hL, ↓reduceIte]
                      rw [h5_harv_eq 0x3208#64 (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]
                      exact hL_hv.2.1
                    · intro j
                      by_cases hj : j.val < h + 1
                      · simp only [authTop, hj, ↓reduceDIte, hL, ↓reduceIte]
                        have hlo_n : (0x3210#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat = 0x3210 + 16 * j.val := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                          have : (0x3210 : Nat) % 2 ^ 64 = 0x3210 := by decide
                          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        have hhi_n : (0x3218#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat = 0x3218 + 16 * j.val := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                          have : (0x3218 : Nat) % 2 ^ 64 = 0x3218 := by decide
                          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        exact ⟨(h5_harv_eq _ (by omega) (by omega)).trans (hL_hv.2.2 ⟨j.val, hj⟩).1,
                               (h5_harv_eq _ (by omega) (by omega)).trans (hL_hv.2.2 ⟨j.val, hj⟩).2⟩
                      · have hj_eq : j.val = h + 1 := by have := j.isLt; omega
                        simp only [authTop, hj, ↓reduceDIte, hL, ↓reduceIte]
                        rw [hj_eq]
                        exact ⟨h10_top_lo, h10_top_hi⟩
                    · intro a ha
                      have ha_h : OutsideForsHit (s.getReg sp).toNat h a :=
                        ⟨ha.1, by rcases ha.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)⟩
                      rw [h10_frame a
                          (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.1] at this; rcases ha.2 with h1 | h2 <;> omega)
                          (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.2] at this; rcases ha.2 with h1 | h2 <;> omega),
                        h5_out_s a ha_h])
                  (fun hnot => absurd hin hnot)
                  (by simp only [show blkForsRecPickR.res.steps = 3 from rfl, show blkForsRecPickL.res.steps = 4 from rfl] at hfuel5_min ⊢; omega)
                  (by simp only [show blkForsRecPickR.res.cycles = 3 from rfl, show blkForsRecPickL.res.cycles = 4 from rfl]; omega)
              · -- TARGET IN RIGHT SUBTREE: store `leftRoot` at `auth[h+1]` (`blkForsRecPickL`, 354..357 -> 358)
                have hinR : ForsInSubtree targetLeaf h (startPair + 2 ^ h) := ⟨by omega, by have := hin.2; omega⟩
                have h8_nz : st8.getReg t2 ≠ st8.getReg zero := by
                  rw [h8_t2, getReg_zero]; intro h0; exact hL ((rec_inLeft_iff targetLeaf h startPair hh htgt hdiv hin).mp h0)
                have hpcPL : pcAt 317 + signExtend13 0x10#13 = pcAt IDX_forsRecPickLeft := by decide
                have hbr2 : Steps signImage st8 1 1 (st8.setPC (pcAt IDX_forsRecPickLeft)) :=
                  (step_bne_taken hf350 h8_nz).of_state_eq (by rw [h8o.1, hpcPL])
                set st9 := st8.setPC (pcAt IDX_forsRecPickLeft)
                have h9_sp : st9.getReg sp = st2.getReg sp := h8_cs.1.trans h5_sp_eq
                have hoblL : ∀ o ∈ blkForsRecPickL.res.st.obl, o.holds st9 := by
                  intro o ho; simp only [blkForsRecPickL.res, List.mem_cons, List.not_mem_nil, or_false] at ho
                  rcases ho with rfl | rfl | rfl | rfl
                  · exact ht4_val8
                  · exact ht4_val0
                  · change accessValid (st9.getReg sp + 32#64) 8 = true
                    rw [h9_sp]; exact (h2_sp_off 32 (by omega) (by decide)).2
                  · change accessValid (st9.getReg sp + 24#64) 8 = true
                    rw [h9_sp]; exact (h2_sp_off 24 (by omega) (by decide)).2
                have hblkPL := (pathRun_sound cfgNA signImage (pcAt IDX_forsRecHash) st9 10 (pcAt IDX_forsRecPickLeft)
                  stGpS11 blkForsRecPickL.res blkForsRecPickL hoblL).1
                rw [stGpS11_toState_eq st9 (pcAt IDX_forsRecPickLeft) rfl h8o.2.1 h8o.2.2.1] at hblkPL
                set st10 := blkForsRecPickL.res.toState st9
                have h10o := blkForsRecPickL_out st9
                have h10_cs : CalleeSavedEq st5 st10 := calleeSaved_trans h8_cs (blkForsRecPickL_cs st9 h8o.2.1 h8o.2.2.1)
                have h10_frame : ∀ a : Word,
                    a ≠ 0x3210#64 + BitVec.ofNat 64 (16 * (h + 1)) →
                    a ≠ 0x3218#64 + BitVec.ofNat 64 (16 * (h + 1)) →
                    st10.getMem a = st5.getMem a := by
                  intro a hne0 hne8
                  rw [← h8_mem_eq a]
                  refine Result.toState_getMem_frame blkForsRecPickL.res st9 a ?_
                  intro p hp; simp only [blkForsRecPickL.res, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · change a ≠ st8.getReg t4 + 536#64; rw [h8_t4, ht4_eq.2.1]; exact hne8
                  · change a ≠ st8.getReg t4 + 528#64; rw [h8_t4, ht4_eq.1]; exact hne0
                have h10_top_lo : st10.getMem (0x3210#64 + BitVec.ofNat 64 (16 * (h + 1))) = lo64 leftRes.1 := by
                  rw [Result_toState_getMem]; dsimp only [blkForsRecPickL.res]
                  rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st9.getReg Reg.x29 = st8.getReg t4 from rfl, h8_t4, ht4_eq.2.1, ht4_eq.2.2.1, ht4_eq.2.2.2]; omega),
                      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st9.getReg Reg.x29 = st8.getReg t4 from rfl, h8_t4, ht4_eq.1])]
                  change st9.getMem (st9.getReg sp + 24#64) = _
                  rw [h9_sp, getMem_setPC, h8_mem_eq, h5_left_lo]
                have h10_top_hi : st10.getMem (0x3218#64 + BitVec.ofNat 64 (16 * (h + 1))) = hi64 leftRes.1 := by
                  rw [Result_toState_getMem]; dsimp only [blkForsRecPickL.res]
                  rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show st9.getReg Reg.x29 = st8.getReg t4 from rfl, h8_t4, ht4_eq.2.1])]
                  change st9.getMem (st9.getReg sp + 32#64) = _
                  rw [h9_sp, getMem_setPC, h8_mem_eq, h5_left_hi]
                have hstepsPL : Steps signImage st5
                    (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 + blkForsRecPickL.res.steps)
                    (blkForsRecChk.res.cycles + 1 + blkForsRecDir.res.cycles + 1 + blkForsRecPickL.res.cycles) st10 :=
                  Steps.of_eq (hblkC.trans (hbr1.trans (hblkD.trans (hbr2.trans hblkPL)))) (by ring) (by ring)
                have hfuelPL : fuel5 =
                    (fuel5 - (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 + blkForsRecPickL.res.steps)) +
                    (blkForsRecChk.res.steps + 1 + blkForsRecDir.res.steps + 1 + blkForsRecPickL.res.steps) := by
                  omega
                rw [hfuelPL, map_execute_steps hstepsPL]
                have h10_stack_ne : ∀ (off : Nat), off ≤ 40 → off % 8 = 0 →
                    st10.getMem (st2.getReg sp + BitVec.ofNat 64 off) = st5.getMem (st2.getReg sp + BitVec.ofNat 64 off) := by
                  intro off ho1 ho8
                  apply h10_frame
                  · intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off off ho1 ho8).1, ht4_eq.2.2.1] at this; omega
                  · intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off off ho1 ho8).1, ht4_eq.2.2.2] at this; omega
                exact hjoinR st10 _ _ h10o.1 (h10_cs.1.trans h5_sp_eq) h10o.2.1 h10o.2.2.1
                  (h10_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s10)
                  (h10_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s9)
                  (h10_cs.2.2.1.trans h5_s0) (h10_cs.2.2.2.1.trans h5_s1)
                  (h10o.2.2.2.1.trans (h8o.2.2.2.1.trans (h6o.2.2.2.1.trans h5_a0)))
                  (h10o.2.2.2.2.trans (h8o.2.2.2.2.1.trans (h6o.2.2.2.2.1.trans h5_a1)))
                  h10_cs
                  (by have := h10_stack_ne 0 (by omega) (by decide); simp only [BitVec.add_zero] at this; exact this.trans h5_saved_ra)
                  ((h10_stack_ne 8 (by omega) (by decide)).trans h5_saved_s0)
                  ((h10_stack_ne 16 (by omega) (by decide)).trans h5_saved_s1)
                  ((h10_stack_ne 24 (by omega) (by decide)).trans h5_left_lo)
                  ((h10_stack_ne 32 (by omega) (by decide)).trans h5_left_hi)
                  (fun _ => by
                    obtain ⟨hR_hv, _⟩ := h5_hit hinR
                    have h10_harv_eq : ∀ a : Word, 0x3200 ≤ a.toNat → a.toNat < 0x3210 + 16 * (h + 1) →
                        st10.getMem a = st5.getMem a := by
                      intro a ha1 ha2
                      exact h10_frame a
                        (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.1] at this; omega)
                        (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.2] at this; omega)
                    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
                    · simp only [skTop, hL, ↓reduceIte]
                      rw [h10_harv_eq 0x3200#64 (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]
                      exact hR_hv.1
                    · simp only [skTop, hL, ↓reduceIte]
                      rw [h10_harv_eq 0x3208#64 (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]
                      exact hR_hv.2.1
                    · intro j
                      by_cases hj : j.val < h + 1
                      · simp only [authTop, hj, ↓reduceDIte, hL, ↓reduceIte]
                        have hlo_n : (0x3210#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat = 0x3210 + 16 * j.val := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                          have : (0x3210 : Nat) % 2 ^ 64 = 0x3210 := by decide
                          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        have hhi_n : (0x3218#64 + BitVec.ofNat 64 (16 * j.val) : Word).toNat = 0x3218 + 16 * j.val := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                          have : (0x3218 : Nat) % 2 ^ 64 = 0x3218 := by decide
                          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        exact ⟨(h10_harv_eq _ (by omega) (by omega)).trans (hR_hv.2.2 ⟨j.val, hj⟩).1,
                               (h10_harv_eq _ (by omega) (by omega)).trans (hR_hv.2.2 ⟨j.val, hj⟩).2⟩
                      · have hj_eq : j.val = h + 1 := by have := j.isLt; omega
                        simp only [authTop, hj, ↓reduceDIte, hL, ↓reduceIte]
                        rw [hj_eq]
                        exact ⟨h10_top_lo, h10_top_hi⟩
                    · intro a ha
                      have ha_h : OutsideForsHit (s.getReg sp).toNat h a :=
                        ⟨ha.1, by rcases ha.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)⟩
                      rw [h10_frame a
                          (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.1] at this; rcases ha.2 with h1 | h2 <;> omega)
                          (by intro heq; have := congrArg BitVec.toNat heq; rw [ht4_eq.2.2.2] at this; rcases ha.2 with h1 | h2 <;> omega),
                        h5_out_s a ha_h])
                  (fun hnot => absurd hin hnot) (by omega) le_rfl
            · -- MISS: 345 taken -> 358 (`IDX_forsRecHash`), harvest buffer completely untouched!
              have hnotL : ¬ ForsInSubtree targetLeaf h startPair := fun ⟨h1, h2⟩ => hin ⟨h1, by omega⟩
              have hnotR : ¬ ForsInSubtree targetLeaf h (startPair + 2 ^ h) := fun ⟨h1, h2⟩ => hin ⟨by omega, by omega⟩
              have hne_sub : st6.getReg t2 ≠ st6.getReg t3 := by
                rw [h6_t2, h6_t3]; intro h0; exact hin ((rec_inSubtree_iff targetLeaf h startPair hh htgt hsp_lt hdiv).mp h0)
              have hpcH : pcAt 312 + signExtend13 0x34#13 = pcAt IDX_forsRecHash := by decide
              have hbrM : Steps signImage st6 1 1 (st6.setPC (pcAt IDX_forsRecHash)) :=
                (step_bne_taken hf345 hne_sub).of_state_eq (by rw [h6o.1, hpcH])
              have hstepsM := hblkC.trans hbrM
              have hfuelM : fuel5 =
                  (fuel5 - (blkForsRecChk.res.steps + 1)) + (blkForsRecChk.res.steps + 1) := by omega
              rw [hfuelM, map_execute_steps hstepsM]
              exact hjoinR (st6.setPC (pcAt IDX_forsRecHash)) _ _ rfl (h6_cs.1.trans h5_sp_eq)
                h6o.2.1 h6o.2.2.1
                (h6_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s10)
                (h6_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans h5_s9)
                (h6_cs.2.2.1.trans h5_s0) (h6_cs.2.2.2.1.trans h5_s1)
                (h6o.2.2.2.1.trans h5_a0) (h6o.2.2.2.2.1.trans h5_a1)
                h6_cs h5_saved_ra h5_saved_s0 h5_saved_s1 h5_left_lo h5_left_hi
                (fun h => absurd h hin)
                (fun _ a ha => by
                  have ha2 : OutsideForsMiss (st2.getReg sp).toNat a :=
                    ⟨ha.1, by rcases ha.2 with h1 | h2; exact Or.inl h1; exact Or.inr (by rw [h2_sp_nat]; omega)⟩
                  have hne24 : a ≠ st2.getReg sp + 24#64 := by
                    intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 24 (by omega) (by decide)).1] at this
                    rcases ha.2 with h1 | h2 <;> omega
                  have hne32 : a ≠ st2.getReg sp + 32#64 := by
                    intro heq; have := congrArg BitVec.toNat heq; rw [(h2_sp_off 32 (by omega) (by decide)).1] at this
                    rcases ha.2 with h1 | h2 <;> omega
                  rw [getMem_setPC, blkForsRecChk_getMem,
                    h5_miss hnotR a (by rw [h4_sp_eq]; exact ha2),
                    h4_frame_mid a hne24 hne32, h3_miss hnotL a ha2, h2_frame a ha])
                (by omega) (by omega)))

end ShrincsGolfCandidate.W2.Ref.SignFors
