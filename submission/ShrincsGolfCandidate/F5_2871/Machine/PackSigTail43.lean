import ShrincsGolfCandidate.F5_2871.Machine.PackSigStub
import ShrincsGolfCandidate.F5_2871.Machine.PackSigJoint
import ShrincsGolfCandidate.F5d.DenseAt

/-!
# S 2843 `pack_sig`: the tail stub `ps43_tail` (`SG_CODE_s43[34..138]`, `0x2d0c`, [joint])

`pack_sig` word `117` calls `ps43_tail` with `t0 = remMid` (10 bits). The stub reads the JS word of the counters'
high parts, fails to `sg_fail` (`0x1100`) when `k3 ≥ col`, and otherwise writes the 179-bit top
(`remMid ++ salt ++ c0..c3 mod 2^18`, low bits first) as six 32-bit limbs at `ADDR_TAIL` (limbs `6..35` zero) and
folds `j`, `r23`, `r01` in with `muladd_u32` (`NA = 15290`, `D23 = 1273*1553`, `D01 = 1275*1371`).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000

/-! ### `lwu` and the JS word -/

theorem ptStep_lwu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LWU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LWU rd rs1 off)) =
      some ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem getWord32_getLsbD (s : MachineState) (a : Word) (ha : a.toNat % 4 = 0) (ha2 : a.toNat + 4 ≤ 2 ^ 64)
    (i : Nat) (hi : i < 32) :
    (s.getWord32 a).getLsbD i = (s.getByte (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
  have hi8 : i / 8 < 4 := by omega
  have hadd : (a + BitVec.ofNat 64 (i / 8)).toNat = a.toNat + i / 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i / 8 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hal : alignToDword (a + BitVec.ofNat 64 (i / 8)) = alignToDword a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, alignToDword_toNat, hadd]; omega
  have hbo : byteOffset (a + BitVec.ofNat 64 (i / 8)) = a.toNat % 8 + i / 8 := by
    rw [byteOffset_eq, hadd]; omega
  unfold MachineState.getWord32 MachineState.getByte extractWord32 extractByte
  rw [hal, hbo, byteOffset_eq]
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
    show i % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1
  omega

theorem flatMap_leBytes_getD (L : List Nat) (rest : List (BitVec 8)) (idx b x : Nat) (hx : L[idx]? = some x)
    (hb : b < 4) :
    ((L.flatMap fun w => leBytes 4 w) ++ rest).getD (4 * idx + b) 0#8 = BitVec.ofNat 8 (x / 2 ^ (8 * b)) := by
  induction L generalizing idx with
  | nil => simp at hx
  | cons y ys ih =>
    have hlen : (leBytes 4 y).length = 4 := by simp [leBytes]
    rw [List.flatMap_cons, List.append_assoc]
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega)]
      simp [leBytes, hb]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show 4 * (k + 1) + b - 4 = 4 * k + b by omega, ← List.getD_eq_getElem?_getD]
      exact ih k hx

theorem JointAt.word {s : MachineState} (h : F5d.JointAt s) (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    (s.getWord32 (BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex a b c))).zeroExtend 64 =
      BitVec.ofNat 64 (PackSigJoint.jsWord a b c) := by
  have hidx : JointCover.jsIndex a b c < 32768 := by unfold JointCover.jsIndex; omega
  have hDL : DENSE_LO = 16349696 := by decide
  have hw := JointCover.jsWords_get a b c ha hb hc
  have hwl := PackSigJoint.jsWord_lt a b c ha hb hc
  rw [← PackSigJoint.jsWord_eq a b c ha hb hc] at hw
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hX : DENSE_LO + 4 * JointCover.jsIndex a b c < 2 ^ 64 := by omega
  have hXv : (BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex a b c)).toNat = DENSE_LO + 4 * JointCover.jsIndex a b c :=
    bv_ofNat_toNat_of_lt hX
  by_cases h32 : i < 32
  · have hal4 : (BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex a b c)).toNat % 4 = 0 := by rw [hXv]; omega
    have hbd4 : (BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex a b c)).toNat + 4 ≤ 2 ^ 64 := by rw [hXv]; omega
    rw [getWord32_getLsbD s _ hal4 hbd4 i h32]
    have haddr : BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex a b c) + BitVec.ofNat 64 (i / 8) =
        BitVec.ofNat 64 (DENSE_LO + (4 * JointCover.jsIndex a b c + i / 8)) := by
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hjb : 4 * JointCover.jsIndex a b c + i / 8 < JOINT_DATA_BYTES := by unfold JOINT_DATA_BYTES; omega
    rw [haddr, h (4 * JointCover.jsIndex a b c + i / 8) hjb]
    unfold jointData
    rw [List.append_assoc, flatMap_leBytes_getD _ _ _ (i / 8) _ hw (by omega)]
    rw [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
    have hi8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [decide_eq_true hi8, Bool.true_and]
    exact congrArg (Nat.testBit _) (by omega)
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hwl (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem JointAt.of_getMem_eq {s t : MachineState} (h : F5d.JointAt s)
    (heq : ∀ a : Word, DENSE_LO ≤ a.toNat → a.toNat < DENSE_LO + JOINT_DATA_BYTES → t.getMem a = s.getMem a) :
    F5d.JointAt t := by
  have hB := F5d.dense_bounds
  have hJ := F5d.dense_joint_le
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  · rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem JointAt.of_memEq {ranges : List (Nat × Nat)} {s t : MachineState} (h : F5d.JointAt s)
    (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ DENSE_LO ∨ DENSE_LO + JOINT_DATA_BYTES ≤ rng.1) :
    F5d.JointAt t :=
  JointAt.of_getMem_eq h fun a h1 h2 => hm a fun rng hrng => by
    rcases hr rng hrng with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

/-! ### Arithmetic of the stub -/

theorem bv_ofNat_shr (c n : Nat) (hc : c < 2 ^ 64) : BitVec.ofNat 64 c >>> n = BitVec.ofNat 64 (c / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hc,
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hc)]

theorem bv_or_add (a b k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hab]
  obtain ⟨m, rfl⟩ : ∃ m, a = 2 ^ k * m := ⟨a / 2 ^ k, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)).symm⟩
  rw [show 2 ^ k * m = m <<< k by rw [Nat.shiftLeft_eq, Nat.mul_comm], ← Nat.shiftLeft_add_eq_or_of_lt hb]

theorem js_addr (c0 c1 c2 : Nat) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23) :
    ((((BitVec.ofNat 64 c0 >>> 18) <<< 10 ||| (BitVec.ofNat 64 c1 >>> 18) <<< 5) ||| BitVec.ofNat 64 c2 >>> 18)
        <<< 2) + 16349696#64 =
      BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex (c0 / 2 ^ 18) (c1 / 2 ^ 18) (c2 / 2 ^ 18)) := by
  have hk0 := PackSigJoint.k_lt c0 h0
  have hk1 := PackSigJoint.k_lt c1 h1
  have hk2 := PackSigJoint.k_lt c2 h2
  have hDL : DENSE_LO = 16349696 := by decide
  rw [bv_ofNat_shr c0 18 (by omega), bv_ofNat_shr c1 18 (by omega), bv_ofNat_shr c2 18 (by omega),
    ofNat_shl_small _ 10 1024 rfl (by omega), ofNat_shl_small _ 5 32 rfl (by omega),
    bv_or_add _ _ 10 (by omega) (by omega) (by omega), bv_or_add _ _ 5 (by omega) (by omega) (by omega),
    ofNat_shl_small _ 2 4 rfl (by omega), ← BitVec.ofNat_add, hDL]
  congr 1; unfold JointCover.jsIndex; omega

theorem bv_low16 (w : Nat) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w <<< 48) >>> 48 = BitVec.ofNat 64 (w % 65536) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 48 (by decide), bv_ofNat_toNat_of_lt hw,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  rfl

theorem top_testBit (rm S a0 a1 a2 a3 : Nat) (hrm : rm < 2 ^ 10) (hS : S < 2 ^ 97) (h0 : a0 < 2 ^ 18)
    (h1 : a1 < 2 ^ 18) (h2 : a2 < 2 ^ 18) (i : Nat) :
    (rm + 2 ^ 10 * S + 2 ^ 107 * a0 + 2 ^ 125 * a1 + 2 ^ 143 * a2 + 2 ^ 161 * a3).testBit i =
      if i < 10 then rm.testBit i else if i < 107 then S.testBit (i - 10) else if i < 125 then a0.testBit (i - 107)
      else if i < 143 then a1.testBit (i - 125) else if i < 161 then a2.testBit (i - 143)
      else a3.testBit (i - 161) := by
  have he : rm + 2 ^ 10 * S + 2 ^ 107 * a0 + 2 ^ 125 * a1 + 2 ^ 143 * a2 + 2 ^ 161 * a3 =
      2 ^ 10 * (2 ^ 97 * (2 ^ 18 * (2 ^ 18 * (2 ^ 18 * a3 + a2) + a1) + a0) + S) + rm := by ring
  rw [he, Nat.testBit_two_pow_mul_add _ hrm, Nat.testBit_two_pow_mul_add _ hS, Nat.testBit_two_pow_mul_add _ h0,
    Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem testBit_ge {x n : Nat} (hx : x < 2 ^ n) (j : Nat) (hj : n ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))

/-- The low 64 bits of the top. -/
theorem top_w0 (rm S a0 a1 a2 a3 : Nat) (hrm : rm < 2 ^ 10) (hS : S < 2 ^ 97) (h0 : a0 < 2 ^ 18)
    (h1 : a1 < 2 ^ 18) (h2 : a2 < 2 ^ 18) :
    (BitVec.ofNat 64 (S % 2 ^ 64) <<< 10) ||| BitVec.ofNat 64 rm =
      BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * a0 + 2 ^ 125 * a1 + 2 ^ 143 * a2 + 2 ^ 161 * a3) / 2 ^ 0 %
        2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    top_testBit _ _ _ _ _ _ hrm hS h0 h1 h2]
  have hrmb := testBit_ge hrm
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  by_cases c1 : i < 10
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Nat.add_zero]
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Nat.add_zero, hrmb]

theorem top_w1 (rm S c0 c1 c2 c3 : Nat) (hrm : rm < 2 ^ 10) (hS : S < 2 ^ 97) :
    (((BitVec.ofNat 64 (S % 2 ^ 64) >>> 54 ||| BitVec.ofNat 64 (S / 2 ^ 64) <<< 10) |||
        ((BitVec.ofNat 64 c0 <<< 46) >>> 46) <<< 43) ||| ((BitVec.ofNat 64 c1 <<< 46) >>> 46) <<< 61) =
      BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) / 2 ^ 64 % 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    top_testBit _ _ _ _ _ _ hrm hS (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  have hSb := testBit_ge hS
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c1 : i < 10
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
    congr 1; omega
  by_cases c2 : i < 43
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
    congr 1; omega
  by_cases c3 : i < 61
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, hSb]
    congr 1; omega
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, hSb]
    congr 1; omega

theorem top_w2 (rm S c0 c1 c2 c3 : Nat) (hrm : rm < 2 ^ 10) (hS : S < 2 ^ 97) :
    (((BitVec.ofNat 64 c1 <<< 46) >>> 46) >>> 3 ||| ((BitVec.ofNat 64 c2 <<< 46) >>> 46) <<< 15) |||
        ((BitVec.ofNat 64 c3 <<< 46) >>> 46) <<< 33 =
      BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) / 2 ^ 128 % 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    top_testBit _ _ _ _ _ _ hrm hS (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c1 : i < 15
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
    congr 1; omega
  by_cases c2 : i < 33
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
    congr 1; omega
  by_cases c3 : i < 51
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
    congr 1; omega
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

theorem limb_lo (T e : Nat) :
    (BitVec.ofNat 64 (T / 2 ^ e % 2 ^ 64) <<< 32) >>> 32 = BitVec.ofNat 64 (T / 2 ^ e % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 32 (by decide), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (by decide))]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem limb_hi (T e : Nat) :
    BitVec.ofNat 64 (T / 2 ^ e % 2 ^ 64) >>> 32 = BitVec.ofNat 64 (T / 2 ^ (e + 32) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (by decide))]
  rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul,
    ← pow_add]

/-! ### Blocks of `ps43_tail` (`SG_CODE_s43[34..138]`) -/

private def ptBlk1 : List (BitVec 32) := (SG_CODE_s43.drop 34).take 3
private def ptBlk2 : List (BitVec 32) := (SG_CODE_s43.drop 37).take 18
private def ptBlk3 : List (BitVec 32) := (SG_CODE_s43.drop 56).take 2
private def ptBlk4 : List (BitVec 32) := (SG_CODE_s43.drop 58).take 4
private def ptBlk5 : List (BitVec 32) := (SG_CODE_s43.drop 62).take 31
private def ptBlk6 : List (BitVec 32) := (SG_CODE_s43.drop 93).take 15
private def ptBlkZ : List (BitVec 32) := (SG_CODE_s43.drop 108).take 3
private def ptBlk8 : List (BitVec 32) := (SG_CODE_s43.drop 111).take 3
private def ptBlk9 : List (BitVec 32) := (SG_CODE_s43.drop 115).take 9
private def ptBlk10 : List (BitVec 32) := (SG_CODE_s43.drop 125).take 9
private def ptBlk11 : List (BitVec 32) := (SG_CODE_s43.drop 135).take 2
private def ptBlkF : List (BitVec 32) := (SG_CODE_s43.drop 138).take 1

shrincs_block ptSym1 := symRun {} ptBlk1 0x1000#64 6
shrincs_block ptSym2 := symRun {} ptBlk2 0x1000#64 21
shrincs_block ptSym3 := symRun {} ptBlk3 0x1000#64 5
shrincs_block ptSym4 := symRun {} ptBlk4 0x1000#64 7
shrincs_block ptSym5 := symRun {} ptBlk5 0x1000#64 34
shrincs_block ptSym6 := symRun {} ptBlk6 0x1000#64 18
shrincs_block ptSymZ := symRun {} ptBlkZ 0x1000#64 6
shrincs_block ptSym8 := symRun {} ptBlk8 0x1000#64 6
shrincs_block ptSym9 := symRun {} ptBlk9 0x1000#64 12
shrincs_block ptSym10 := symRun {} ptBlk10 0x1000#64 12
shrincs_block ptSym11 := symRun {} ptBlk11 0x1000#64 5
shrincs_block ptSymF := symRun {} ptBlkF 0x1000#64 4

private theorem ptIndep1 : allPcIndep ptBlk1 = true := by decide
private theorem ptIndep2 : allPcIndep ptBlk2 = true := by decide
private theorem ptIndep3 : allPcIndep ptBlk3 = true := by decide
private theorem ptIndep4 : allPcIndep ptBlk4 = true := by decide
private theorem ptIndep5 : allPcIndep ptBlk5 = true := by decide
private theorem ptIndep6 : allPcIndep ptBlk6 = true := by decide
private theorem ptIndepZ : allPcIndep ptBlkZ = true := by decide
private theorem ptIndep8 : allPcIndep ptBlk8 = true := by decide
private theorem ptIndep9 : allPcIndep ptBlk9 = true := by decide
private theorem ptIndep10 : allPcIndep ptBlk10 = true := by decide
private theorem ptIndep11 : allPcIndep ptBlk11 = true := by decide
private theorem ptIndepF : allPcIndep ptBlkF = true := by decide
private theorem ptMemNil2 : ptSym2.res.st.mem = [] := rfl
private theorem ptMemNil3 : ptSym3.res.st.mem = [] := rfl
private theorem ptMemNil5 : ptSym5.res.st.mem = [] := rfl
private theorem ptMemNil8 : ptSym8.res.st.mem = [] := rfl
private theorem ptMemNil9 : ptSym9.res.st.mem = [] := rfl
private theorem ptMemNil10 : ptSym10.res.st.mem = [] := rfl
private theorem ptMemNil11 : ptSym11.res.st.mem = [] := rfl


/-! ### `[34..57]`: frame, the JS address, `lwu`, the joint branch -/

private theorem pt_pre (s : MachineState) (hpc : s.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 34))
    (hsp : s.getReg .x2 = PS_SP_FRAME) (rm : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 rm)
    (c : Fin 4 → Nat) (hcl : ∀ l : Fin 4, c l < 2 ^ 23)
    (hcm : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l))
    (hjt : F5d.JointAt s) :
    ∃ u, Steps signImage s 24 24 u ∧
      u.pc = (if c 3 / 2 ^ 18 < PackSigJoint.jsWord (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18) / 65536 then
        0x2c84#64 + BitVec.ofNat 64 (4 * 58) else 0x2c84#64 + BitVec.ofNat 64 (4 * 138)) ∧
      u.getReg .x2 = 16775920#64 ∧
      u.getReg .x7 = BitVec.ofNat 64 (PackSigJoint.jsWord (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18)) ∧
      u.getReg .x30 = BitVec.ofNat 64 (c 3 / 2 ^ 18) ∧
      u.getReg .x10 = BitVec.ofNat 64 (c 0) ∧ u.getReg .x11 = BitVec.ofNat 64 (c 1) ∧
      u.getReg .x12 = BitVec.ofNat 64 (c 2) ∧ u.getReg .x13 = BitVec.ofNat 64 (c 3) ∧
      u.getMem 16775928#64 = BitVec.ofNat 64 rm ∧ u.getMem 16775920#64 = s.getReg .x1 ∧
      RegsPreserved [.x2, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s u ∧
      MemEqOutside [(16775920, 16775952)] s u := by
  have hm0 : s.getMem 4288#64 = BitVec.ofNat 64 (c 0) := hcm 0
  have hm1 : s.getMem 4296#64 = BitVec.ofNat 64 (c 1) := hcm 1
  have hm2 : s.getMem 4304#64 = BitVec.ofNat 64 (c 2) := hcm 2
  have hm3 : s.getMem 4312#64 = BitVec.ofNat 64 (c 3) := hcm 3
  have hc0 := hcl 0
  have hc1 := hcl 1
  have hc2 := hcl 2
  have hc3 := hcl 3
  have hk0 := PackSigJoint.k_lt _ hc0
  have hk1 := PackSigJoint.k_lt _ hc1
  have hk2 := PackSigJoint.k_lt _ hc2
  -- `[34..36]` frame
  have hst1 := symRun_reloc ptSym1 ptIndep1 (s43Sub 34 3 ptBlk1 rfl (by decide)) s hpc (by
    simp only [Result.obligs, ptSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]; decide)
  set s1 := ptSym1.res.st.toState s (ptSym1.res.pc.eval s + ((0x2c84#64 + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
    with hs1
  have hs1_pc : s1.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 37) := by
    rw [hs1, SymState.toState_pc]; simp only [ptSym1.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x2] s s1 := SymState.regsPreserved (by decide) s _
  have hs1_2 : s1.getReg .x2 = 16775920#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [ptSym1.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hmem1 : MemEqOutside [(16775920, 16775952)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (16775920, 16775952) (by simp)
    simp only [ptSym1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> intro heq <;> simp only [Addr.eval, E.eval, hsp] at heq <;> subst heq <;>
      revert h0 <;> decide
  have hs1_m8 : s1.getMem 16775928#64 = BitVec.ofNat 64 rm := by
    rw [hs1, SymState.toState_getMem]
    simp only [ptSym1.res, memEval, Addr.eval, E.eval, hsp]
    rw [if_pos (by decide), h5]
  have hs1_m0 : s1.getMem 16775920#64 = s.getReg .x1 := by
    rw [hs1, SymState.toState_getMem]
    simp only [ptSym1.res, memEval, Addr.eval, E.eval, hsp]
    rw [if_neg (by decide), if_pos (by decide)]
  have hs1_c : ∀ a : Word, a.toNat < 16775920 → s1.getMem a = s.getMem a := fun a ha =>
    hmem1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; exact ha)
  have hjt1 : F5d.JointAt s1 := JointAt.of_memEq hjt hmem1 (by
    intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; decide)
  -- `[37..54]` the JS address and the counters
  have hst2 := symRun_reloc ptSym2 ptIndep2 (s43Sub 37 18 ptBlk2 rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, ptSym2.res, Oblig.all])
  set s2 := ptSym2.res.st.toState s1 (ptSym2.res.pc.eval s1 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 37)) - 0x1000#64))
    with hs2
  have hs2_pc : s2.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 55) := by
    rw [hs2, SymState.toState_pc]; simp only [ptSym2.res, E.eval]; decide
  have hreg2 : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s1 s2 :=
    SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil ptMemNil2 s1 _
  have hl0 : s1.getMem 4288#64 = BitVec.ofNat 64 (c 0) := by rw [hs1_c _ (by decide), hm0]
  have hl1 : s1.getMem 4296#64 = BitVec.ofNat 64 (c 1) := by rw [hs1_c _ (by decide), hm1]
  have hl2 : s1.getMem 4304#64 = BitVec.ofNat 64 (c 2) := by rw [hs1_c _ (by decide), hm2]
  have hl3 : s1.getMem 4312#64 = BitVec.ofNat 64 (c 3) := by rw [hs1_c _ (by decide), hm3]
  have hs2_7 : s2.getReg .x7 =
      BitVec.ofNat 64 (DENSE_LO + 4 * JointCover.jsIndex (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [ptSym2.res, RegFile.get, E.eval, BinOp.eval, hl0, hl1, hl2]
    exact js_addr _ _ _ hc0 hc1 hc2
  have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (c 3 / 2 ^ 18) := by
    rw [hs2, SymState.toState_getReg]
    simp only [ptSym2.res, RegFile.get, E.eval, BinOp.eval, hl3]
    exact bv_ofNat_shr _ 18 (by omega)
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 (c 0) := by
    rw [hs2, SymState.toState_getReg]; simp only [ptSym2.res, RegFile.get, E.eval, hl0]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (c 1) := by
    rw [hs2, SymState.toState_getReg]; simp only [ptSym2.res, RegFile.get, E.eval, hl1]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (c 2) := by
    rw [hs2, SymState.toState_getReg]; simp only [ptSym2.res, RegFile.get, E.eval, hl2]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 (c 3) := by
    rw [hs2, SymState.toState_getReg]; simp only [ptSym2.res, RegFile.get, E.eval, hl3]
  have hjt2 : F5d.JointAt s2 := JointAt.of_getMem_eq hjt1 (fun a _ _ => hmem2 a)
  -- `[55]` `lwu t2, 0(t2)`
  have hidx : JointCover.jsIndex (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18) < 32768 := by
    unfold JointCover.jsIndex; omega
  have hDL : DENSE_LO = 16349696 := by decide
  have hfl : fetch signImage s2 = some (.base (.LWU .x7 .x7 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_s43 55 0x0003e383#32 rfl s2 hs2_pc]; rfl
  have hse : signExtend12 0#12 = 0#64 := rfl
  have hstL := ptStep_lwu hfl (by
    rw [hs2_7, hse, BitVec.add_zero]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega), hDL]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega), hDL]; omega)
  set s3 := (s2.setReg .x7 ((s2.getWord32 (s2.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s2.pc + 4#64) with hs3
  have hs3_pc : s3.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 56) := by
    rw [hs3]; show s2.pc + 4#64 = _; rw [hs2_pc]; decide
  have hs3_7 : s3.getReg .x7 =
      BitVec.ofNat 64 (PackSigJoint.jsWord (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18)) := by
    rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2_7, hse, BitVec.add_zero]
    exact JointAt.word hjt2 _ _ _ hk0 hk1 hk2
  have hreg3 : RegsPreserved [.x7] s2 s3 := fun r hr => by
    have hne : r ≠ .x7 := fun h => hr (by subst h; decide)
    rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    rw [hs3, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[56..57]` `srli t3, t2, 16; bgeu t5, t3, fail`
  have hst3 := symRun_reloc ptSym3 ptIndep3 (s43Sub 56 2 ptBlk3 rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, ptSym3.res, Oblig.all])
  set u := ptSym3.res.st.toState s3 (ptSym3.res.pc.eval s3 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 56)) - 0x1000#64))
    with hu
  have hregU : RegsPreserved [.x28] s3 u := SymState.regsPreserved (by decide) s3 _
  have hmemU : ∀ a, u.getMem a = s3.getMem a := SymState.memEq_of_nil ptMemNil3 s3 _
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (c 3 / 2 ^ 18) := by
    rw [hreg3 .x30 (by decide), hs2_30]
  have hwl := PackSigJoint.jsWord_lt _ _ _ hk0 hk1 hk2
  refine ⟨u, Steps.of_eq (((hst1.trans hst2).trans hstL).trans hst3) (by simp [ptSym1.res, ptSym2.res, ptSym3.res])
    (by simp [ptSym1.res, ptSym2.res, ptSym3.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu, SymState.toState_pc]
    simp only [ptSym3.res, E.eval, BinOp.eval, CmpOp.eval, hs3_7, hs3_30]
    rw [show ((16#64 : Word).toNat % 64) = 16 from rfl, bv_ofNat_shr _ 16 (by omega), bv_uge_eq, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    by_cases hlt : c 3 / 2 ^ 18 < PackSigJoint.jsWord (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18) / 65536
    · rw [if_pos hlt, decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · rw [if_neg hlt, decide_eq_true (by omega)]; simp only [↓reduceIte]; decide
  · rw [hregU .x2 (by decide), hreg3 .x2 (by decide), hreg2 .x2 (by decide), hs1_2]
  · rw [hregU .x7 (by decide), hs3_7]
  · rw [hregU .x30 (by decide), hs3_30]
  · rw [hregU .x10 (by decide), hreg3 .x10 (by decide), hs2_10]
  · rw [hregU .x11 (by decide), hreg3 .x11 (by decide), hs2_11]
  · rw [hregU .x12 (by decide), hreg3 .x12 (by decide), hs2_12]
  · rw [hregU .x13 (by decide), hreg3 .x13 (by decide), hs2_13]
  · rw [hmemU, hmem3, hmem2, hs1_m8]
  · rw [hmemU, hmem3, hmem2, hs1_m0]
  · intro r hr
    rw [hregU r (fun h => hr (reg_mem_of_subset rfl h)), hreg3 r (fun h => hr (reg_mem_of_subset rfl h)),
      hreg2 r (fun h => hr (reg_mem_of_subset rfl h)), hreg1 r (fun h => hr (reg_mem_of_subset rfl h))]
  · intro a ha; rw [hmemU, hmem3, hmem2]; exact hmem1 a ha

/-! ### `[108..110]`: zero the limbs `6..35` -/

private theorem pt_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 30) (_hpos : 0 < rem) (s : MachineState),
      s.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 108) →
      s.getReg .x6 = ADDR_TAIL + BitVec.ofNat 64 (8 * (6 + i)) →
      s.getReg .x7 = ADDR_TAIL + 288#64 →
      ∃ t,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 111) ∧
        (∀ k : Nat, 6 + i ≤ k → k < 36 → t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x6] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * (6 + i), ADDR_TAIL.toNat + 288)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h6 h7
    have hi_lt : i < 30 := by omega
    have hobl : ptSymZ.res.obligs s := by
      simp only [Result.obligs, ptSymZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc ptSymZ ptIndepZ (s43Sub 108 3 ptBlkZ rfl (by decide)) s hpc hobl
    set s1 := ptSymZ.res.st.toState s (ptSymZ.res.pc.eval s + ((0x2c84#64 + BitVec.ofNat 64 (4 * 108)) - 0x1000#64))
      with hs1
    have hreg1 : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(ADDR_TAIL.toNat + 8 * (6 + i), ADDR_TAIL.toNat + 8 * (6 + i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * (6 + i), ADDR_TAIL.toNat + 8 * (6 + i + 1)) (by simp)
      simp only [ptSymZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h6, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_z : s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * (6 + i))) = 0#64 := by
      rw [hs1, SymState.toState_getMem]
      simp only [ptSymZ.res, memEval, Addr.eval, E.eval, h6, BitVec.add_zero, ↓reduceIte]
    have hnext : ADDR_TAIL + BitVec.ofNat 64 (8 * (6 + i)) + 8#64 = ADDR_TAIL + BitVec.ofNat 64 (8 * (6 + (i + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_TAIL, BitVec.toNat_add]; omega
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * (6 + i)) + 8#64).ult (ADDR_TAIL + 288#64) = decide (i + 1 < 30) := by
      rw [hnext, bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 30 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 111) := by
        rw [hs1, SymState.toState_pc]; simp only [ptSymZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show ¬ (i + 1 < 30) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst (by simp [ptSymZ.res]) (by simp [ptSymZ.res]), hs1_pc, ?_, hreg1, ?_⟩
      · intro k hk1 hk2; have hkEq : k = 6 + i := by omega
        subst hkEq; exact hs1_z
      · exact hmem1.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * (6 + i), ADDR_TAIL.toNat + 288) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 108) := by
        rw [hs1, SymState.toState_pc]; simp only [ptSymZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show i + 1 < 30 by omega, decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [ptSymZ.res, RegFile.get, E.eval, BinOp.eval, h6, hnext])
          (by rw [hreg1 .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [ptSymZ.res]; omega) (by simp [ptSymZ.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : 6 + (i + 1) ≤ k
        · exact htz k hgt hk2
        · have hkEq : k = 6 + i := by omega
          subst hkEq
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          exact hs1_z
      · refine (hmem1.mono ?_).trans (hmemT.mono ?_) <;>
          (intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
           have h0 := ha (ADDR_TAIL.toNat + 8 * (6 + i), ADDR_TAIL.toNat + 288) (by simp); omega)

/-! ### `[58..110]`: store `j`, compute and store the six top limbs, zero the rest -/

private theorem pt_store (u : MachineState) (hpc : u.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 58))
    (h2 : u.getReg .x2 = 16775920#64) (w k3 : Nat) (hw : w < 2 ^ 32) (hk3 : k3 < 16)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 w) (h30 : u.getReg .x30 = BitVec.ofNat 64 k3)
    (c0 c1 c2 c3 : Nat)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 c0) (h11 : u.getReg .x11 = BitVec.ofNat 64 c1)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 c2) (h13 : u.getReg .x13 = BitVec.ofNat 64 c3)
    (rm S : Nat) (hrm : rm < 2 ^ 10) (hS : S < 2 ^ 97)
    (hm8 : u.getMem 16775928#64 = BitVec.ofNat 64 rm)
    (hsl : u.getMem 4256#64 = BitVec.ofNat 64 (S % 2 ^ 64)) (hsh : u.getMem 4264#64 = BitVec.ofNat 64 (S / 2 ^ 64)) :
    ∃ v, Steps signImage u 140 140 v ∧ v.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 111) ∧
      TailLimbsHold v (rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) ∧
      v.getMem 16775936#64 = BitVec.ofNat 64 (w % 65536 + k3) ∧ v.getMem 16775920#64 = u.getMem 16775920#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] u v ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (16775920, 16775952)] u v := by
  -- `[58..61]` `j` to `16(sp)`
  have hst4 := symRun_reloc ptSym4 ptIndep4 (s43Sub 58 4 ptBlk4 rfl (by decide)) u hpc (by
    simp only [Result.obligs, ptSym4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2]; decide)
  set s4 := ptSym4.res.st.toState u (ptSym4.res.pc.eval u + ((0x2c84#64 + BitVec.ofNat 64 (4 * 58)) - 0x1000#64))
    with hs4
  have hs4_pc : s4.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 62) := by
    rw [hs4, SymState.toState_pc]; simp only [ptSym4.res, E.eval]; decide
  have hreg4 : RegsPreserved [.x7] u s4 := SymState.regsPreserved (by decide) u _
  have hmem4 : MemEqOutside [(16775920, 16775952)] u s4 := by
    rw [hs4]; apply SymState.memEqOutside u _
    intro kv hkv a ha
    have h0 := ha (16775920, 16775952) (by simp)
    simp only [ptSym4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h2] at heq; subst heq; revert h0; decide
  have hs4_j : s4.getMem 16775936#64 = BitVec.ofNat 64 (w % 65536 + k3) := by
    rw [hs4, SymState.toState_getMem]
    simp only [ptSym4.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, h7, h30]
    rw [if_pos (by decide), show ((48#64 : Word).toNat % 64) = 48 from rfl, bv_low16 _ (by omega),
      ← BitVec.ofNat_add]
  have hs4_m8 : s4.getMem 16775928#64 = BitVec.ofNat 64 rm := by
    rw [hs4, SymState.toState_getMem]
    simp only [ptSym4.res, memEval, Addr.eval, E.eval, h2]
    rw [if_neg (by decide), hm8]
  have hs4_sl : s4.getMem 4256#64 = BitVec.ofNat 64 (S % 2 ^ 64) := by
    rw [hmem4 _ (by decide), hsl]
  have hs4_sh : s4.getMem 4264#64 = BitVec.ofNat 64 (S / 2 ^ 64) := by
    rw [hmem4 _ (by decide), hsh]
  have hs4_2 : s4.getReg .x2 = 16775920#64 := by rw [hreg4 .x2 (by decide), h2]
  have hl8 : s4.getMem (s4.getReg .x2 + 8#64) = BitVec.ofNat 64 rm := by rw [hs4_2]; exact hs4_m8
  -- `[62..92]` the 64-bit top words
  have hst5 := symRun_reloc ptSym5 ptIndep5 (s43Sub 62 31 ptBlk5 rfl (by decide)) s4 hs4_pc (by
    simp only [Result.obligs, ptSym5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_2]; decide)
  set s5 := ptSym5.res.st.toState s4 (ptSym5.res.pc.eval s4 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 62)) - 0x1000#64))
    with hs5
  have hs5_pc : s5.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 93) := by
    rw [hs5, SymState.toState_pc]; simp only [ptSym5.res, E.eval]; decide
  have hreg5 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s4 s5 :=
    SymState.regsPreserved (by decide) s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil ptMemNil5 s4 _
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 c0 := by rw [hreg4 .x10 (by decide), h10]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 c1 := by rw [hreg4 .x11 (by decide), h11]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 c2 := by rw [hreg4 .x12 (by decide), h12]
  have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 c3 := by rw [hreg4 .x13 (by decide), h13]
  have ha0 : c0 % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt _ (by decide)
  have ha1 : c1 % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt _ (by decide)
  have ha2 : c2 % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt _ (by decide)
  have hs5_5 : s5.getReg .x5 = 6336#64 := by
    rw [hs5, SymState.toState_getReg]; simp only [ptSym5.res, RegFile.get, E.eval]
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) / 2 ^ 0 % 2 ^ 32) := by
    rw [hs5, SymState.toState_getReg]
    simp only [ptSym5.res, RegFile.get, E.eval, BinOp.eval, hs4_sl, hl8]
    rw [show ((10#64 : Word).toNat % 64) = 10 from rfl, show ((32#64 : Word).toNat % 64) = 32 from rfl]
    rw [top_w0 rm S (c0 % 2 ^ 18) (c1 % 2 ^ 18) (c2 % 2 ^ 18) (c3 % 2 ^ 18) hrm hS ha0 ha1 ha2, limb_lo]
  have hs5_30 : s5.getReg .x30 = BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) / 2 ^ 0 % 2 ^ 64) := by
    rw [hs5, SymState.toState_getReg]
    simp only [ptSym5.res, RegFile.get, E.eval, BinOp.eval, hs4_sl, hl8]
    rw [show ((10#64 : Word).toNat % 64) = 10 from rfl]
    rw [top_w0 rm S (c0 % 2 ^ 18) (c1 % 2 ^ 18) (c2 % 2 ^ 18) (c3 % 2 ^ 18) hrm hS ha0 ha1 ha2]
  have hs5_31 : s5.getReg .x31 = BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) / 2 ^ 64 % 2 ^ 64) := by
    rw [hs5, SymState.toState_getReg]
    simp only [ptSym5.res, RegFile.get, E.eval, BinOp.eval, hs4_sl, hs4_sh, hs4_10, hs4_11]
    rw [show ((54#64 : Word).toNat % 64) = 54 from rfl, show ((10#64 : Word).toNat % 64) = 10 from rfl, show ((46#64 : Word).toNat % 64) = 46 from rfl, show ((43#64 : Word).toNat % 64) = 43 from rfl, show ((61#64 : Word).toNat % 64) = 61 from rfl]
    rw [top_w1 rm S c0 c1 c2 c3 hrm hS]
  have hs5_14 : s5.getReg .x14 = BitVec.ofNat 64 ((rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) +
        2 ^ 143 * (c2 % 2 ^ 18) + 2 ^ 161 * (c3 % 2 ^ 18)) / 2 ^ 128 % 2 ^ 64) := by
    rw [hs5, SymState.toState_getReg]
    simp only [ptSym5.res, RegFile.get, E.eval, BinOp.eval, hs4_11, hs4_12, hs4_13]
    rw [show ((46#64 : Word).toNat % 64) = 46 from rfl, show ((3#64 : Word).toNat % 64) = 3 from rfl, show ((15#64 : Word).toNat % 64) = 15 from rfl, show ((33#64 : Word).toNat % 64) = 33 from rfl]
    rw [top_w2 rm S c0 c1 c2 c3 hrm hS]
  -- `[93..107]` six limb stores
  have hst6 := symRun_reloc ptSym6 ptIndep6 (s43Sub 93 15 ptBlk6 rfl (by decide)) s5 hs5_pc (by
    simp only [Result.obligs, ptSym6.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_5]; decide)
  set s6 := ptSym6.res.st.toState s5 (ptSym6.res.pc.eval s5 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 93)) - 0x1000#64))
    with hs6
  have hs6_pc : s6.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 108) := by
    rw [hs6, SymState.toState_pc]; simp only [ptSym6.res, E.eval]; decide
  have hreg6 : RegsPreserved [.x6, .x7] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmem6 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 48)] s5 s6 := by
    rw [hs6]; apply SymState.memEqOutside s5 _
    intro kv hkv a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 48) (by simp)
    simp only [ptSym6.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> intro heq <;> simp only [Addr.eval, E.eval, hs5_5] at heq <;>
      subst heq <;> revert h0 <;> decide
  set T := rm + 2 ^ 10 * S + 2 ^ 107 * (c0 % 2 ^ 18) + 2 ^ 125 * (c1 % 2 ^ 18) + 2 ^ 143 * (c2 % 2 ^ 18) +
    2 ^ 161 * (c3 % 2 ^ 18) with hT
  have hL0 : s6.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (T / 2 ^ (32 * 0) % 2 ^ 32) := by
    rw [hs6, SymState.toState_getMem]
    simp only [ptSym6.res, memEval, Addr.eval, E.eval, BinOp.eval, hs5_5]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos (by decide), hs5_6]
    all_goals rfl
  have hL1 : s6.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 (T / 2 ^ (32 * 1) % 2 ^ 32) := by
    rw [hs6, SymState.toState_getMem]
    simp only [ptSym6.res, memEval, Addr.eval, E.eval, BinOp.eval, hs5_5]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), hs5_30, show ((32#64 : Word).toNat % 64) = 32 from rfl, limb_hi]
    all_goals rfl
  have hL2 : s6.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * 2)) = BitVec.ofNat 64 (T / 2 ^ (32 * 2) % 2 ^ 32) := by
    rw [hs6, SymState.toState_getMem]
    simp only [ptSym6.res, memEval, Addr.eval, E.eval, BinOp.eval, hs5_5]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), hs5_31, show ((32#64 : Word).toNat % 64) = 32 from rfl, limb_lo]
    all_goals rfl
  have hL3 : s6.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 (T / 2 ^ (32 * 3) % 2 ^ 32) := by
    rw [hs6, SymState.toState_getMem]
    simp only [ptSym6.res, memEval, Addr.eval, E.eval, BinOp.eval, hs5_5]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), hs5_31, show ((32#64 : Word).toNat % 64) = 32 from rfl, limb_hi]
    all_goals rfl
  have hL4 : s6.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * 4)) = BitVec.ofNat 64 (T / 2 ^ (32 * 4) % 2 ^ 32) := by
    rw [hs6, SymState.toState_getMem]
    simp only [ptSym6.res, memEval, Addr.eval, E.eval, BinOp.eval, hs5_5]
    rw [if_neg (by decide), if_pos (by decide), hs5_14, show ((32#64 : Word).toNat % 64) = 32 from rfl, limb_lo]
    all_goals rfl
  have hL5 : s6.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * 5)) = BitVec.ofNat 64 (T / 2 ^ (32 * 5) % 2 ^ 32) := by
    rw [hs6, SymState.toState_getMem]
    simp only [ptSym6.res, memEval, Addr.eval, E.eval, BinOp.eval, hs5_5]
    rw [if_pos (by decide), hs5_14, show ((32#64 : Word).toNat % 64) = 32 from rfl, limb_hi]
    all_goals rfl
  -- `[108..110]`
  obtain ⟨v, hstZ, hvpc, hvz, hregZ, hmemZ⟩ := pt_zero_loop 30 0 (by omega) (by omega) s6 hs6_pc
    (by rw [hs6, SymState.toState_getReg]; simp only [ptSym6.res, RegFile.get, E.eval, BinOp.eval, hs5_5])
    (by rw [hs6, SymState.toState_getReg]; simp only [ptSym6.res, RegFile.get, E.eval, BinOp.eval, hs5_5])
  have hTlt : T < 2 ^ 179 := by
    have : c3 % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt _ (by decide)
    omega
  refine ⟨v, Steps.of_eq (((hst4.trans hst5).trans hst6).trans hstZ) (by simp [ptSym4.res, ptSym5.res, ptSym6.res])
    (by simp [ptSym4.res, ptSym5.res, ptSym6.res]), hvpc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i, hi⟩ := i
    by_cases h6 : 6 ≤ i
    · show v.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (T / 2 ^ (32 * i) % 2 ^ 32)
      rw [hvz i (by omega) hi, Nat.div_eq_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    · show v.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (T / 2 ^ (32 * i) % 2 ^ 32)
      rw [hmemZ _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      interval_cases i
      · exact hL0
      · exact hL1
      · exact hL2
      · exact hL3
      · exact hL4
      · exact hL5
  · rw [hmemZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide),
      hmem6 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide), hmem5, hs4_j]
  · rw [hmemZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide),
      hmem6 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide), hmem5,
      hs4, SymState.toState_getMem]
    simp only [ptSym4.res, memEval, Addr.eval, E.eval, h2]
    rw [if_neg (by decide)]
  · intro r hr
    rw [hregZ r (fun h => hr (reg_mem_of_subset rfl h)), hreg6 r (fun h => hr (reg_mem_of_subset rfl h)),
      hreg5 r (fun h => hr (reg_mem_of_subset rfl h)), hreg4 r (fun h => hr (reg_mem_of_subset rfl h))]
  · intro a ha
    have hA := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
    have hB := ha (16775920, 16775952) (by simp)
    rw [hmemZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only at hA ⊢; omega),
      hmem6 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only at hA ⊢; omega),
      hmem5, hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hB)]

/-! ### `[111..137]`: three `muladd_u32` calls, restore `ra`/`sp`, return -/

/-- One `jal ra, muladd_u32` (`0x166c`) with `a0 = D`, `a1 = addend`. -/
private theorem pt_call (s : MachineState) {off : BitVec 21}
    (hf : fetch signImage s = some (.base (.JAL .x1 off))) (hM : s.pc + signExtend21 off = 0x166c#64)
    (N D addend : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hadd : addend < D)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D) (h11 : s.getReg .x11 = BitVec.ofNat 64 addend)
    (htail : TailLimbsHold s N) :
    ∃ t, Steps signImage s (1 + 330) (1 + 438) t ∧ t.pc = (s.pc + 4#64) &&& ~~~1#64 ∧
      TailLimbsHold t (N * D + addend) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s t := by
  have hstJ := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hs1
  obtain ⟨t, hstM, htpc, httail, hreg, hmem⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 s1 (by rw [hs1]; exact hM) N D addend hD0 hD hadd
      (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h10]) (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h11])
      (fun k => by rw [hs1, jal_getMem]; exact htail k)
  refine ⟨t, hstJ.trans hstM, by rw [htpc, hs1, jal_getReg_x1], httail, ?_, ?_⟩
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hreg r (fun h => hr (reg_mem_of_subset rfl h)), hs1, jal_getReg_ne _ _ _ hr1]
  · intro a ha; rw [hmem a ha, hs1, jal_getMem]

private theorem pt_calls (v : MachineState) (hpc : v.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 111))
    (h2 : v.getReg .x2 = 16775920#64) (N j : Nat) (hj : j < 15290) (htail : TailLimbsHold v N)
    (hmj : v.getMem 16775936#64 = BitVec.ofNat 64 j)
    (q : Fin 4 → Nat) (hq : q 0 < 1275 ∧ q 1 < 1371 ∧ q 2 < 1273 ∧ q 3 < 1553)
    (hq0 : v.getMem 4320#64 = BitVec.ofNat 64 (q 0)) (hq1 : v.getMem 4328#64 = BitVec.ofNat 64 (q 1))
    (hq2 : v.getMem 4336#64 = BitVec.ofNat 64 (q 2)) (hq3 : v.getMem 4344#64 = BitVec.ofNat 64 (q 3)) :
    ∃ t, Steps signImage v 1017 1347 t ∧ t.pc = v.getMem 16775920#64 &&& ~~~1#64 ∧
      TailLimbsHold t (((N * 15290 + j) * 1976969 + (q 2 + 1273 * q 3)) * 1748025 + (q 0 + 1275 * q 1)) ∧
      t.getReg .x1 = v.getMem 16775920#64 ∧ t.getReg .x2 = PS_SP_FRAME ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] v t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] v t := by
  obtain ⟨hq0l, hq1l, hq2l, hq3l⟩ := hq
  have hTA : ∀ a : Word, a.toNat < 6336 → ∀ rng ∈ [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)],
      a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun a ha rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; left; exact ha
  have hTS : ∀ rng ∈ [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)],
      (16775920#64 : Word).toNat < rng.1 ∨ rng.2 ≤ (16775920#64 : Word).toNat := fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide
  -- `[111..113]` `a0 = NA`, `a1 = j`
  have hst8 := symRun_reloc ptSym8 ptIndep8 (s43Sub 111 3 ptBlk8 rfl (by decide)) v hpc (by
    simp only [Result.obligs, ptSym8.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2]; decide)
  set s8 := ptSym8.res.st.toState v (ptSym8.res.pc.eval v + ((0x2c84#64 + BitVec.ofNat 64 (4 * 111)) - 0x1000#64))
    with hs8
  have hs8_pc : s8.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 114) := by
    rw [hs8, SymState.toState_pc]; simp only [ptSym8.res, E.eval]; decide
  have hreg8 : RegsPreserved [.x10, .x11] v s8 := SymState.regsPreserved (by decide) v _
  have hmem8 : ∀ a, s8.getMem a = v.getMem a := SymState.memEq_of_nil ptMemNil8 v _
  have hf1 : fetch signImage s8 = some (.base (.JAL .x1 (-6112#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_s43 114 0x821fe0ef#32 rfl s8 hs8_pc]; rfl
  obtain ⟨t1, hstC1, ht1pc, ht1tail, hregC1, hmemC1⟩ := pt_call s8 hf1 (by rw [hs8_pc]; decide) N 15290 j
    (by decide) (by decide) hj
    (by rw [hs8, SymState.toState_getReg]; simp only [ptSym8.res, RegFile.get, E.eval])
    (by rw [hs8, SymState.toState_getReg]; simp only [ptSym8.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
        exact hmj)
    (fun k => by rw [hmem8]; exact htail k)
  have ht1pc' : t1.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 115) := by rw [ht1pc, hs8_pc]; decide
  have ht1m : ∀ a : Word, a.toNat < 6336 → t1.getMem a = v.getMem a := fun a ha => by
    rw [hmemC1 a (hTA a ha), hmem8]
  -- `[115..123]` `a0 = D23`, `a1 = q2 + 1273 q3`
  have hst9 := symRun_reloc ptSym9 ptIndep9 (s43Sub 115 9 ptBlk9 rfl (by decide)) t1 ht1pc'
    (by simp [Result.obligs, ptSym9.res, Oblig.all])
  set s9 := ptSym9.res.st.toState t1 (ptSym9.res.pc.eval t1 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 115)) - 0x1000#64))
    with hs9
  have hs9_pc : s9.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 124) := by
    rw [hs9, SymState.toState_pc]; simp only [ptSym9.res, E.eval]; decide
  have hreg9 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] t1 s9 := SymState.regsPreserved (by decide) t1 _
  have hmem9 : ∀ a, s9.getMem a = t1.getMem a := SymState.memEq_of_nil ptMemNil9 t1 _
  have hf2 : fetch signImage s9 = some (.base (.JAL .x1 (-6152#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_s43 124 0xff8fe0ef#32 rfl s9 hs9_pc]; rfl
  obtain ⟨t2, hstC2, ht2pc, ht2tail, hregC2, hmemC2⟩ := pt_call s9 hf2 (by rw [hs9_pc]; decide)
    (N * 15290 + j) 1976969 (q 2 + 1273 * q 3) (by decide) (by decide) (by omega)
    (by rw [hs9, SymState.toState_getReg]; simp only [ptSym9.res, RegFile.get, E.eval])
    (by
      rw [hs9, SymState.toState_getReg]
      simp only [ptSym9.res, RegFile.get, E.eval, BinOp.eval]
      rw [ht1m 4336#64 (by decide), ht1m 4344#64 (by decide), hq2, hq3]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega)
    (fun k => by rw [hmem9]; exact ht1tail k)
  have ht2pc' : t2.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 125) := by rw [ht2pc, hs9_pc]; decide
  have ht2m : ∀ a : Word, a.toNat < 6336 → t2.getMem a = v.getMem a := fun a ha => by
    rw [hmemC2 a (hTA a ha), hmem9, ht1m a ha]
  -- `[125..133]` `a0 = D01`, `a1 = q0 + 1275 q1`
  have hst10 := symRun_reloc ptSym10 ptIndep10 (s43Sub 125 9 ptBlk10 rfl (by decide)) t2 ht2pc'
    (by simp [Result.obligs, ptSym10.res, Oblig.all])
  set s10 := ptSym10.res.st.toState t2
    (ptSym10.res.pc.eval t2 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 125)) - 0x1000#64)) with hs10
  have hs10_pc : s10.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 134) := by
    rw [hs10, SymState.toState_pc]; simp only [ptSym10.res, E.eval]; decide
  have hreg10 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] t2 s10 := SymState.regsPreserved (by decide) t2 _
  have hmem10 : ∀ a, s10.getMem a = t2.getMem a := SymState.memEq_of_nil ptMemNil10 t2 _
  have hf3 : fetch signImage s10 = some (.base (.JAL .x1 (-6192#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_s43 134 0xfd0fe0ef#32 rfl s10 hs10_pc]; rfl
  obtain ⟨t3, hstC3, ht3pc, ht3tail, hregC3, hmemC3⟩ := pt_call s10 hf3 (by rw [hs10_pc]; decide)
    ((N * 15290 + j) * 1976969 + (q 2 + 1273 * q 3)) 1748025 (q 0 + 1275 * q 1) (by decide) (by decide) (by omega)
    (by rw [hs10, SymState.toState_getReg]; simp only [ptSym10.res, RegFile.get, E.eval])
    (by
      rw [hs10, SymState.toState_getReg]
      simp only [ptSym10.res, RegFile.get, E.eval, BinOp.eval]
      rw [ht2m 4320#64 (by decide), ht2m 4328#64 (by decide), hq0, hq1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega)
    (fun k => by rw [hmem10]; exact ht2tail k)
  have ht3pc' : t3.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 135) := by rw [ht3pc, hs10_pc]; decide
  -- the stack registers through the calls
  have hreg03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] v t3 := fun r hr => by
    rw [hregC3 r (fun h => hr (reg_mem_of_subset rfl h)), hreg10 r (fun h => hr (reg_mem_of_subset rfl h)),
      hregC2 r (fun h => hr (reg_mem_of_subset rfl h)), hreg9 r (fun h => hr (reg_mem_of_subset rfl h)),
      hregC1 r (fun h => hr (reg_mem_of_subset rfl h)), hreg8 r (fun h => hr (reg_mem_of_subset rfl h))]
  have hmem03 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] v t3 := fun a ha => by
    rw [hmemC3 a ha, hmem10, hmemC2 a ha, hmem9, hmemC1 a ha, hmem8]
  have ht3_2 : t3.getReg .x2 = 16775920#64 := by rw [hreg03 .x2 (by decide), h2]
  -- `[135..136]` `ld ra, 0(sp); addi sp, sp, 32`
  have hst11 := symRun_reloc ptSym11 ptIndep11 (s43Sub 135 2 ptBlk11 rfl (by decide)) t3 ht3pc' (by
    simp only [Result.obligs, ptSym11.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht3_2]; decide)
  set s11 := ptSym11.res.st.toState t3
    (ptSym11.res.pc.eval t3 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 135)) - 0x1000#64)) with hs11
  have hs11_pc : s11.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 137) := by
    rw [hs11, SymState.toState_pc]; simp only [ptSym11.res, E.eval]; decide
  have hreg11 : RegsPreserved [.x1, .x2] t3 s11 := SymState.regsPreserved (by decide) t3 _
  have hmem11 : ∀ a, s11.getMem a = t3.getMem a := SymState.memEq_of_nil ptMemNil11 t3 _
  have hs11_1 : s11.getReg .x1 = v.getMem 16775920#64 := by
    rw [hs11, SymState.toState_getReg]; simp only [ptSym11.res, RegFile.get, E.eval, ht3_2]
    exact hmem03 _ hTS
  have hs11_2 : s11.getReg .x2 = PS_SP_FRAME := by
    rw [hs11, SymState.toState_getReg]; simp only [ptSym11.res, RegFile.get, E.eval, BinOp.eval, ht3_2]; decide
  -- `[137]` `ret`
  have hret := Steps.of_ret codeAt_SG_s43 137 rfl s11 hs11_pc
  refine ⟨s11.setPC (s11.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (((((((hst8.trans hstC1).trans hst9).trans hstC2).trans hst10).trans hstC3).trans hst11).trans hret)
      (by simp [ptSym8.res, ptSym9.res, ptSym10.res, ptSym11.res])
      (by simp [ptSym8.res, ptSym9.res, ptSym10.res, ptSym11.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s11.getReg .x1 &&& ~~~1#64 = _
    rw [hs11_1]
  · intro k; rw [MachineState.getMem_setPC, hmem11]; exact ht3tail k
  · rw [MachineState.getReg_setPC, hs11_1]
  · rw [MachineState.getReg_setPC, hs11_2]
  · intro r hr
    rw [MachineState.getReg_setPC, hreg11 r (fun h => hr (reg_mem_of_subset rfl h)),
      hreg03 r (fun h => hr (reg_mem_of_subset rfl h))]
  · intro a ha; rw [MachineState.getMem_setPC, hmem11]; exact hmem03 a ha

/-! ### The stub -/

theorem ps43_tail_spec (s : MachineState) (hpc : s.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 34))
    (hsp : s.getReg .x2 = PS_SP_FRAME) (rm : Nat) (hrm : rm < 2 ^ 10) (h5 : s.getReg .x5 = BitVec.ofNat 64 rm)
    (S : Nat) (hS : S < 2 ^ 97) (hs0 : s.getMem ADDR_SALT = BitVec.ofNat 64 (S % 2 ^ 64))
    (hs1 : s.getMem (ADDR_SALT + 8#64) = BitVec.ofNat 64 (S / 2 ^ 64))
    (c : Fin 4 → Nat) (hc : ∀ l : Fin 4, c l < (if l.val = 3 then 2 ^ 22 else 2 ^ 23))
    (hcm : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l))
    (q : Fin 4 → Nat) (hq : q 0 < 1275 ∧ q 1 < 1371 ∧ q 2 < 1273 ∧ q 3 < 1553)
    (hqm : ∀ l : Fin 4, s.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (q l))
    (hjt : F5d.JointAt s) :
    let top := rm + 2 ^ 10 * S + 2 ^ 107 * (c 0 % 2 ^ 18) + 2 ^ 125 * (c 1 % 2 ^ 18) + 2 ^ 143 * (c 2 % 2 ^ 18) +
      2 ^ 161 * (c 3 % 2 ^ 18)
    let j := PackSigJoint.jsWord (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18) % 65536 + c 3 / 2 ^ 18
    (Spec.JointOK (c 0) (c 1) (c 2) (c 3) = true →
      ∃ st cyc t, st ≤ 1400 ∧ cyc ≤ 1800 ∧ Steps signImage s st cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        TailLimbsHold t (((top * 15290 + j) * 1976969 + (q 2 + 1273 * q 3)) * 1748025 + (q 0 + 1275 * q 1)) ∧
        t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (PS_SP_FRAME.toNat - 32, PS_SP_FRAME.toNat)] s t) ∧
    (Spec.JointOK (c 0) (c 1) (c 2) (c 3) = false →
      ∃ st cyc t, st ≤ 40 ∧ cyc ≤ 40 ∧ Steps signImage s st cyc t ∧ t.pc = 0x1100#64) := by
  intro top j
  have hcl : ∀ l : Fin 4, c l < 2 ^ 23 := fun l => by have := hc l; split_ifs at this <;> omega
  have hc3 : c 3 < 2 ^ 22 := by simpa using hc 3
  obtain ⟨u, hstU, hupc, hu2, hu7, hu30, hu10, hu11, hu12, hu13, hum8, hum0, hregU, hmemU⟩ :=
    pt_pre s hpc hsp rm h5 c hcl hcm hjt
  have hk0 := PackSigJoint.k_lt _ (hcl 0)
  have hk1 := PackSigJoint.k_lt _ (hcl 1)
  have hk2 := PackSigJoint.k_lt _ (hcl 2)
  have hwl := PackSigJoint.jsWord_lt _ _ _ hk0 hk1 hk2
  have hiff := PackSigJoint.specJointOK_iff_col (c 0) (c 1) (c 2) (c 3) (hcl 0) (hcl 1) (hcl 2) hc3
  rw [← PackSigJoint.js_hi _ _ _ hk0 hk1 hk2] at hiff
  refine ⟨fun hok => ?_, fun hnok => ?_⟩
  · rw [if_pos (hiff.1 hok)] at hupc
    have hjlt : j < 15290 := by
      have h := JointCode.jointRank_lt _ ((JointCode.jointK_mem_iff _ _ _ _ (hcl 0) (hcl 1) (hcl 2) hc3).2 hok)
      rw [PackSigJoint.jointRank_eq_js _ _ _ _ (hcl 0) (hcl 1) (hcl 2) hc3 hok] at h
      exact h
    obtain ⟨v, hstV, hvpc, hvtail, hvj, hv0, hregV, hmemV⟩ :=
      pt_store u hupc hu2 _ (c 3 / 2 ^ 18) hwl (PackSigJoint.k3_lt _ hc3) hu7 hu30 (c 0) (c 1) (c 2) (c 3)
        hu10 hu11 hu12 hu13 rm S hrm hS hum8 (by rw [hmemU _ (by decide)]; exact hs0)
        (by rw [hmemU _ (by decide)]; exact hs1)
    have hvq : ∀ (a : Word) (l : Fin 4), a = ADDR_QT + BitVec.ofNat 64 (8 * l.val) → a.toNat < 6336 →
        v.getMem a = BitVec.ofNat 64 (q l) := fun a l hal ha => by
      rw [hmemV a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · left; exact ha
          · left; omega),
        hmemU a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left; omega), hal]
      exact hqm l
    have hv2 : v.getReg .x2 = 16775920#64 := by rw [hregV .x2 (by decide), hu2]
    obtain ⟨t, hstT, htpc, httail, ht1, ht2, hregT, hmemT⟩ :=
      pt_calls v hvpc hv2 top j hjlt hvtail hvj q hq (hvq _ 0 rfl (by decide)) (hvq _ 1 rfl (by decide))
        (hvq _ 2 rfl (by decide)) (hvq _ 3 rfl (by decide))
    have hra : v.getMem 16775920#64 = s.getReg .x1 := by rw [hv0, hum0]
    refine ⟨24 + 140 + 1017, 24 + 140 + 1347, t, by norm_num, by norm_num, (hstU.trans hstV).trans hstT,
      by rw [htpc, hra], httail, by rw [ht1, hra], by rw [ht2, hsp], ?_, ?_⟩
    · have hall : RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t :=
        fun r hr => by
          rw [hregT r (fun h => hr (reg_mem_of_subset rfl h)), hregV r (fun h => hr (reg_mem_of_subset rfl h)),
            hregU r (fun h => hr (reg_mem_of_subset rfl h))]
      intro r hr
      by_cases h1 : r = .x1
      · subst h1; rw [ht1, hra]
      by_cases h2 : r = .x2
      · subst h2; rw [ht2, hsp]
      refine hall r (fun h => ?_)
      rcases List.mem_cons.1 h with h | h
      · exact h1 h
      rcases List.mem_cons.1 h with h | h
      · exact h2 h
      exact hr h
    · intro a ha
      have hPS : PS_SP_FRAME.toNat = 16775952 := by decide
      have hA := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
      have hB := ha (PS_SP_FRAME.toNat - 32, PS_SP_FRAME.toNat) (by simp)
      rw [hPS] at hB
      rw [hmemT a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hA),
        hmemV a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact hA
          · simpa using hB),
        hmemU a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using hB)]
  · have hnlt : ¬ (c 3 / 2 ^ 18 < PackSigJoint.jsWord (c 0 / 2 ^ 18) (c 1 / 2 ^ 18) (c 2 / 2 ^ 18) / 65536) :=
      fun h => by rw [hiff.2 h] at hnok; exact absurd hnok (by decide)
    rw [if_neg hnlt] at hupc
    have hstF := symRun_reloc ptSymF ptIndepF (s43Sub 138 1 ptBlkF rfl (by decide)) u hupc
      (by simp [Result.obligs, ptSymF.res, Oblig.all])
    refine ⟨25, 25, _, by norm_num, by norm_num,
      Steps.of_eq (hstU.trans hstF) (by simp [ptSymF.res]) (by simp [ptSymF.res]), ?_⟩
    rw [SymState.toState_pc]; simp only [ptSymF.res, E.eval]; decide

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
