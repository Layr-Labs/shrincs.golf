import ShrincsGolfCandidate.Bgs4.Machine.GcTable
import ShrincsGolfCandidate.Bgs4.Machine.SignMemo

/-!
# Gate carry (`S = 2,881 B`): the signer's `H_msg` gate stub `gx` (`GcGate.lean`)

Port of ercument's (c681a42f) `GcGate.lean` onto the `9L5` machine (same `DIG = 0x1240`, same `TBL` layout).
Sign word `55` calls `gx` (sign words `1538..1555`, pc `0x2808`) instead of `memo_hmsg`: with `b = DIG.W0 >> 63` (`= pos >> 36`),
`gx` loads the low `16` bits `t` of `TBL[3 - b]` (`= tblW 8 (b ^^^ 1)`, the level-`8` sibling of the top leaf), XORs
`t` into the `16` gate-carry bits of `DIG` (`W0` bits `24..26`, `W1` bits `51..63`) and tail-calls `memo_hmsg`. So the
digest `memo_hmsg` tests is `gxAns tbl ans = gateXor (gateTgt tbl pos) ans`, and `decodeHMsg (gxAns tbl ans) =
decodeHMsgT tbl ans` by definition.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.GcTable

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

/-- The digest `memo_hmsg` sees after `gx`. -/
def gxAns (tbl : Nat → Nat → BitVec 256) (ans : BitVec 256) : BitVec 256 :=
  gateXor (gateTgt tbl (extractPos ans).toNat) ans

theorem decodeHMsg_gxAns (tbl : Nat → Nat → BitVec 256) (ans : BitVec 256) :
    decodeHMsg (gxAns tbl ans) = decodeHMsgT tbl ans := rfl

/-! ### Word-level facts -/

theorem gx_getLsbD_hMsgW0 (a : BitVec 256) {i : Nat} (hi : i < 64) : (hMsgW0 a).getLsbD i = a.getLsbD i := by
  simp [hMsgW0, BitVec.getLsbD_extractLsb', hi]

theorem gx_getLsbD_hMsgW1 (a : BitVec 256) {i : Nat} (hi : i < 64) :
    (hMsgW1 a).getLsbD i = a.getLsbD (64 + i) := by
  simp [hMsgW1, BitVec.getLsbD_extractLsb', hi]

theorem gx_getLsbD_seven (j : Nat) : (7#64 : BitVec 64).getLsbD j = decide (j < 3) := by
  by_cases hj : j < 3
  · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with h | h | h <;> subst h <;> decide
  · rw [decide_eq_false hj, BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.and_false]

theorem hMsgW0_gateXor_t (t : Nat) (a : BitVec 256) (ht : t < 2 ^ 16) :
    hMsgW0 (gateXor t a) = hMsgW0 a ^^^ ((BitVec.ofNat 64 t &&& 7#64) <<< 24) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [gx_getLsbD_hMsgW0 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_xor, gx_getLsbD_hMsgW0 _ hi,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, gx_getLsbD_seven, BitVec.getLsbD_ofNat]
  congr 1
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (115 ≤ i ∧ i < 128))]
  by_cases h1 : 24 ≤ i ∧ i < 27
  · rw [if_pos h1]
    simp only [decide_eq_true hi, decide_eq_false (by omega : ¬ i < 24), decide_eq_true (by omega : i - 24 < 64),
      decide_eq_true (by omega : i - 24 < 3), Bool.true_and, Bool.not_false, Bool.and_true]
  · rw [if_neg h1]
    by_cases h24 : i < 24
    · simp only [decide_eq_true h24, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [decide_eq_false h24, decide_eq_false (by omega : ¬ (i - 24 < 3)), Bool.and_false]

theorem hMsgW1_gateXor_t (t : Nat) (a : BitVec 256) (ht : t < 2 ^ 16) :
    hMsgW1 (gateXor t a) = hMsgW1 a ^^^ ((BitVec.ofNat 64 t >>> 3) <<< 51) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [gx_getLsbD_hMsgW1 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_xor, gx_getLsbD_hMsgW1 _ hi,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  congr 1
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (24 ≤ 64 + i ∧ 64 + i < 27))]
  by_cases h1 : 115 ≤ 64 + i ∧ 64 + i < 128
  · rw [if_pos h1, show 64 + i - 112 = 3 + (i - 51) by omega]
    simp only [decide_eq_true hi, decide_eq_false (by omega : ¬ i < 51), decide_eq_true (by omega : 3 + (i - 51) < 64),
      Bool.true_and, Bool.not_false]
  · rw [if_neg h1]
    simp only [decide_eq_true (by omega : i < 51), Bool.not_true, Bool.and_false, Bool.false_and]

theorem getHalfword_aligned (s : MachineState) (a : Word) (h : a.toNat % 8 = 0) :
    ((s.getHalfword a).zeroExtend 64 : Word) = BitVec.ofNat 64 ((s.getMem a).toNat % 2 ^ 16) := by
  unfold MachineState.getHalfword
  rw [alignToDword_of_aligned a h, show byteOffset a = 0 from by rw [byteOffset_eq]; omega]
  apply BitVec.eq_of_toNat_eq
  (simp [extractHalfword, BitVec.toNat_setWidth, BitVec.toNat_ofNat]) <;> omega

theorem tblW_toNat (k j off : Nat) (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hoff : off < 32) :
    (tblW k j off).toNat = 0x20000 + 32 * (2 ^ (9 - k) + j) + off := by
  unfold tblW TBL_BASE
  have : 2 ^ (9 - k) ≤ 512 := by
    calc 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The low `16` bits of the table's level-`8` node `j` is its gate target. -/
theorem tbl8_low16 {s : MachineState} {tbl : Nat → Nat → BitVec 256} (h : TblAt s tbl) {j : Nat} (hj : j < 2) :
    ((s.getHalfword (tblW 8 j 0)).zeroExtend 64 : Word) = BitVec.ofNat 64 (gcLow (merkleNodeOf (tbl 8 j))) := by
  rw [getHalfword_aligned _ _ (by rw [tblW_toNat 8 j 0 (by decide) (by simpa using hj) (by decide)]; omega),
    (h 8 j (by decide) (by simpa using hj)).1, nodeLo0_toNat]
  unfold gcLow GC_BITS
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 16 ∣ 2 ^ 64)]

/-- `W0 >> 63` is bit `36` of the position (`pos >> 36`, `0` or `1`). -/
theorem w0_shr63 (a : BitVec 256) : (hMsgW0 a >>> 63).toNat = (extractPos a).toNat / 2 ^ 36 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := a.isLt
  generalize a.toNat = A at *
  omega

theorem gateTgt_eq (tbl : Nat → Nat → BitVec 256) (a : BitVec 256) :
    gateTgt tbl (extractPos a).toNat =
      gcLow (merkleNodeOf (tbl 8 ((hMsgW0 a >>> 63).toNat ^^^ 1))) := by
  unfold gateTgt
  rw [w0_shr63, Nat.div_div_eq_div_mul, ← pow_add]
  rfl

theorem ld_hu0_eval (w : Word) : (UnOp.ld LoadKind.hu 0).eval w = BitVec.ofNat 64 (w.toNat % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.eval, LoadKind.fromWord, extractHalfword]
  (simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]) <;> omega

/-- The low `16` bits of the table's level-`8` node `j`, as a word. -/
theorem tbl8_low16w {s : MachineState} {tbl : Nat → Nat → BitVec 256} (h : TblAt s tbl) {j : Nat} (hj : j < 2) :
    BitVec.ofNat 64 ((s.getMem (tblW 8 j 0)).toNat % 2 ^ 16) = BitVec.ofNat 64 (gcLow (merkleNodeOf (tbl 8 j))) := by
  rw [(h 8 j (by decide) (by simpa using hj)).1, nodeLo0_toNat]
  unfold gcLow GC_BITS
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 16 ∣ 2 ^ 64)]

theorem sh63 : (63#64 : Word).toNat % 64 = 63 := rfl
theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
theorem sh24 : (24#64 : Word).toNat % 64 = 24 := rfl
theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh51 : (51#64 : Word).toNat % 64 = 51 := rfl

/-! ### The `gx` stub -/

def gxLit : List (BitVec 32) := (signCode.drop 1398).take 18

theorem codeAt_gx : CodeAt signImage 0x25d8#64 gxLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

shrincs_block gxSym := symRun {} gxLit 0x1000#64 26
theorem gxIndep : allPcIndep gxLit = true := rfl
theorem gxPres : regFilePreserved [.x5, .x6, .x7, .x11] gxSym.res.st.regs = true := rfl

set_option maxHeartbeats 1000000 in
/-- `gx` (`18` steps): from `0x2808` with `ans` in `DIG` and the table in `TBL`, reaches `memo_hmsg` with
    `gxAns tbl ans` in `DIG`, `ra` unchanged, only `t0..t2`, `a1` and `DIG.W0/W1` written. -/
theorem gx_spec (tbl : Nat → Nat → BitVec 256) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = 0x25d8#64)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans) (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans) (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (htbl : TblAt s tbl) :
    ∃ t, Steps signImage s 18 18 t ∧ t.pc = AutoLayout.SG_PC_memo_hmsg ∧
      t.getMem ADDR_DIG = hMsgW0 (gxAns tbl ans) ∧ t.getMem (ADDR_DIG + 8#64) = hMsgW1 (gxAns tbl ans) ∧
      t.getMem (ADDR_DIG + 16#64) = hMsgW2 (gxAns tbl ans) ∧ t.getMem (ADDR_DIG + 24#64) = hMsgW3 (gxAns tbl ans) ∧
      RegsPreserved [.x5, .x6, .x7, .x11] s t ∧ MemEqOutside [(0x1240, 0x1250)] s t := by
  have hb2 : (hMsgW0 ans >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (hMsgW0 ans).isLt; omega
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hobl : gxSym.res.obligs s := by
    simp only [Result.obligs, gxSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hm0']
    have : (hMsgW0 ans >>> 63) = 0#64 ∨ (hMsgW0 ans >>> 63) = 1#64 := by
      rcases (show (hMsgW0 ans >>> 63).toNat = 0 ∨ (hMsgW0 ans >>> 63).toNat = 1 by omega) with h | h
      · left; exact BitVec.eq_of_toNat_eq h
      · right; exact BitVec.eq_of_toNat_eq h
    rw [show (63#64 : Word).toNat % 64 = 63 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl]
    rcases this with h | h <;> rw [h] <;> decide
  have hst := symRun_reloc gxSym gxIndep codeAt_gx s hpc hobl
  set t := gxSym.res.st.toState s (gxSym.res.pc.eval s + (0x25d8#64 - 0x1000#64)) with ht
  have hregs : RegsPreserved [.x5, .x6, .x7, .x11] s t := SymState.regsPreserved gxPres s _
  have hm : MemEqOutside [(0x1240, 0x1250)] s t := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha1 := ha (0x1240, 0x1250) (by simp)
    simp only [gxSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at ha1; revert ha1; decide)
  -- the gate target as loaded
  set b := (hMsgW0 ans >>> 63).toNat with hbdef
  have hsel : (0x20000#64 - ((hMsgW0 ans >>> 63) <<< 5) + 96#64 : Word) = tblW 8 (b ^^^ 1) 0 := by
    rcases (show b = 0 ∨ b = 1 by omega) with h | h
    · have h' : hMsgW0 ans >>> 63 = 0#64 := BitVec.eq_of_toNat_eq h
      rw [h', show b ^^^ 1 = 1 by rw [h]; rfl]; rfl
    · have h' : hMsgW0 ans >>> 63 = 1#64 := BitVec.eq_of_toNat_eq h
      rw [h', show b ^^^ 1 = 0 by rw [h]; rfl]; rfl
  have htg := tbl8_low16w htbl (j := b ^^^ 1) (by rcases (show b = 0 ∨ b = 1 by omega) with h | h <;> rw [h] <;> decide)
  have htgE : gateTgt tbl (extractPos ans).toNat = gcLow (merkleNodeOf (tbl 8 (b ^^^ 1))) := gateTgt_eq tbl ans
  have htlt : gateTgt tbl (extractPos ans).toNat < 2 ^ 16 := gcLow_lt _
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, hregs, hm⟩
  · simp only [ht, SymState.toState_pc, gxSym.res, E.eval]; decide
  · show t.getMem 0x1240#64 = _
    simp only [ht, SymState.toState_getMem, gxSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hm0', sh63, sh5, sh24, hsel, ld_hu0_eval, htg]
    unfold gxAns
    rw [hMsgW0_gateXor_t _ _ htlt, htgE]
  · show t.getMem 0x1248#64 = _
    simp only [ht, SymState.toState_getMem, gxSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hm0', hm1', sh63, sh5, sh3, sh51, hsel, ld_hu0_eval, htg]
    unfold gxAns
    rw [hMsgW1_gateXor_t _ _ htlt, htgE]
  · rw [show ADDR_DIG + 16#64 = 0x1250#64 by decide,
      hm 0x1250#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide),
      show (0x1250#64 : Word) = ADDR_DIG + 16#64 by decide, hm2]
    unfold gxAns; rw [hMsgW2_gateXor]
  · rw [show ADDR_DIG + 24#64 = 0x1258#64 by decide,
      hm 0x1258#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide),
      show (0x1258#64 : Word) = ADDR_DIG + 24#64 by decide, hm3]
    unfold gxAns; rw [hMsgW3_gateXor]

end ShrincsGolfCandidate.Bgs4.Machine.GcGate
