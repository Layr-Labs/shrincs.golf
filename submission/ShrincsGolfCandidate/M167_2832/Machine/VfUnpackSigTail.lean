import ShrincsGolfCandidate.M167_2832.Machine.SmallMix
import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

/-!
# `unpack_sig[98]` + `CODE_vf_us_merkle_small`: the 37 Merkle digits `143..179` (`VfUnpackSigTail.lean`)

After the `135^4` loop 19 limbs are left:
1. `unpack_sig[98]` jumps to `CODE_vf_us_merkle_small` (`base + 0x123c`, 40 insns).
2. `[0..11]` initializes `MASK_37`, `17280`, `11520`, `s0 = 0`, `s1 = 36`.
3. `[12..34]` runs 18 paired divisions (`r0 * r1`, `nl = 19 - k`, digits `143..178`).
4. `[35..39]` extracts the 37th digit `179` (`r36 = 11520`, `nl = 2`) and jumps back to `unpack_sig[105]`.

`us_mix_spec` is the whole stage.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
open ShrincsGolfCandidate.M167_2832.Machine.SmallMix

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def utInit      : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 0  12
private def utRad0Pre   : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 12 4
private def utRad0Alt   : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 16 1
private def utRad1Pre   : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 17 5
private def utRad1Alt   : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 22 1
private def utPairMul   : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 23 4
private def utPairPost  : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 28 7
private def utTailPre   : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 35 2
private def utTailStore : List (BitVec 32) := sliceCode CODE_vf_us_merkle_small 38 1

shrincs_block utSymInit      := symRun {} utInit      0x1000#64 16
shrincs_block utSymRad0Pre   := symRun {} utRad0Pre   0x1000#64 6
shrincs_block utSymRad0Alt   := symRun {} utRad0Alt   0x1000#64 3
shrincs_block utSymRad1Pre   := symRun {} utRad1Pre   0x1000#64 8
shrincs_block utSymRad1Alt   := symRun {} utRad1Alt   0x1000#64 3
shrincs_block utSymPairMul   := symRun {} utPairMul   0x1000#64 6
shrincs_block utSymPairPost  := symRun {} utPairPost  0x1000#64 10
shrincs_block utSymTailPre   := symRun {} utTailPre   0x1000#64 4
shrincs_block utSymTailStore := symRun {} utTailStore 0x1000#64 3

private theorem utIndepInit      : allPcIndep utInit      = true := rfl
private theorem utIndepRad0Pre   : allPcIndep utRad0Pre   = true := rfl
private theorem utIndepRad0Alt   : allPcIndep utRad0Alt   = true := rfl
private theorem utIndepRad1Pre   : allPcIndep utRad1Pre   = true := rfl
private theorem utIndepRad1Alt   : allPcIndep utRad1Alt   = true := rfl
private theorem utIndepPairMul   : allPcIndep utPairMul   = true := rfl
private theorem utIndepPairPost  : allPcIndep utPairPost  = true := rfl
private theorem utIndepTailPre   : allPcIndep utTailPre   = true := rfl
private theorem utIndepTailStore : allPcIndep utTailStore = true := rfl

private theorem utMemInit    : utSymInit.res.st.mem    = [] := rfl
private theorem utMemRad0Pre : utSymRad0Pre.res.st.mem = [] := rfl
private theorem utMemRad0Alt : utSymRad0Alt.res.st.mem = [] := rfl
private theorem utMemRad1Pre : utSymRad1Pre.res.st.mem = [] := rfl
private theorem utMemRad1Alt : utSymRad1Alt.res.st.mem = [] := rfl
private theorem utMemPairMul : utSymPairMul.res.st.mem = [] := rfl
private theorem utMemTailPre : utSymTailPre.res.st.mem = [] := rfl

private theorem us_j_98     : CODE_unpack_sig[98]?         = some 0x0b40106f#32 := by decide
private theorem ut_jal_27   : CODE_vf_us_merkle_small[27]? = some 0xd19fe0ef#32 := by decide
private theorem ut_jal_37   : CODE_vf_us_merkle_small[37]? = some 0xcf1fe0ef#32 := by decide
private theorem ut_j_39     : CODE_vf_us_merkle_small[39]? = some 0xecdfe06f#32 := by decide

private theorem dec_j_98    : decodeInstruction 0x0b40106f#32 = some (.base (.JAL .x0 0x0010b4#21)) := rfl
private theorem dec_jal_27  : decodeInstruction 0xd19fe0ef#32 = some (.base (.JAL .x1 0x1fed18#21)) := rfl
private theorem dec_jal_37  : decodeInstruction 0xcf1fe0ef#32 = some (.base (.JAL .x1 0x1fecf0#21)) := rfl
private theorem dec_j_39    : decodeInstruction 0xecdfe06f#32 = some (.base (.JAL .x0 0x1feecc#21)) := rfl

/-- Digit `i` of a mixed-radix decoding. -/
theorem decode_getD (L : List Nat) : ∀ (v i : Nat), i < L.length →
    (FracCodec.decode L v).getD i 0 = v / (L.take i).prod % L.getD i 0 := by
  induction L with
  | nil => intro v i hi; simp at hi
  | cons r L ih =>
    intro v i hi
    cases i with
    | zero => simp [FracCodec.decode_cons]
    | succ i =>
      rw [FracCodec.decode_cons, List.getD_cons_succ, List.getD_cons_succ, List.take_succ_cons, List.prod_cons,
        ← Nat.div_div_eq_div_mul]
      exact ih (v / r) i (by simpa using hi)

theorem take_succ_prod (L : List Nat) (i : Nat) (hi : i < L.length) :
    (L.take (i + 1)).prod = (L.take i).prod * L.getD i 0 := by
  rw [List.take_add_one, List.prod_append, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  simp

private theorem digAddr_toNat (i : Nat) (hi : i < 200) :
    (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
  rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem take143_add_prod (j : Nat) :
    (smallRadList.take (143 + j)).prod =
      smallHeadList.prod * 143 ^ 9 * 135 ^ 124 * (smallMerkleList.take j).prod := by
  have hl : (smallHeadList ++ List.replicate 9 143 ++ List.replicate 124 135).length = 143 := by
    simp only [List.length_append, List.length_replicate, smallHeadList_len]
  rw [smallRadList_eq_split, smallTailList, ← List.append_assoc, List.take_append, hl,
      show 143 + j - 143 = j by omega, List.take_of_length_le (by omega),
      List.prod_append, List.prod_append, List.prod_append, List.prod_replicate, List.prod_replicate]

private theorem mask37_bit_eq (j : Nat) (_hj : j < 37) :
    ((BitVec.ofNat 64 MASK_37 >>> j) &&& 1#64 == 0#64) = decide ((MASK_37 / 2 ^ j) % 2 = 0) := by
  have hle : MASK_37 / 2 ^ j < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [bv_shr_ofNat_eq MASK_37 j (by decide),
      show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
      bv_and_mask_eq _ 1 (by decide), bv_ofNat_toNat_of_lt hle]
  by_cases h : (MASK_37 / 2 ^ j) % 2 = 0
  · simp [h]
  · have h1 : (MASK_37 / 2 ^ j) % 2 = 1 := by omega
    simp [h, h1]

private theorem merkleRadAt_36 : merkleRadAt 36 = 11520 := by decide

def stMixPair (k : Nat) : Nat := 31 + 8 * (19 - k)
def cycMixPair (k : Nat) : Nat := 40 + 14 * (19 - k)

private def utPairClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x23, .x28, .x29]

/-- One paired Merkle iteration `[12..34]` extracting digits `143 + 2*k` and `143 + 2*k + 1`. -/
private theorem us_mix_pair_step {image : Image} {base : Word}
    (hmcode : CodeAt image (base + 0x123c#64) CODE_vf_us_merkle_small)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat)
    (k : Nat) (hk : k < 18) (s : MachineState)
    (hlimbs : LimbsInMem s (19 - k) (v0 / (smallRadList.take (143 + 2 * k)).prod))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (143 + 2 * k))
    (hpc : s.pc = base + 0x123c#64 + BitVec.ofNat 64 (4 * 12))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (2 * k))
    (hx9 : s.getReg .x9 = 36#64)
    (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k)))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 MASK_37)
    (hx21 : s.getReg .x21 = 17280#64)
    (hx22 : s.getReg .x22 = 11520#64) :
    ∃ u : MachineState, ∃ st cyc : Nat,
      st ≤ stMixPair k ∧ cyc ≤ cycMixPair k ∧
      Steps image s st cyc u ∧
      u.pc = base + 0x123c#64 + BitVec.ofNat 64 (4 * (if k + 1 < 18 then 12 else 35)) ∧
      u.getReg .x8 = BitVec.ofNat 64 (2 * (k + 1)) ∧
      u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * (k + 1))) ∧
      LimbsInMem u (19 - k) (v0 / (smallRadList.take (143 + 2 * (k + 1))).prod) ∧
      SmallDigsInMem u (FracCodec.decode smallRadList v0) (143 + 2 * (k + 1)) ∧
      RegsPreserved utPairClob s u ∧
      MemEqOutside [(0x1800, 0x1898), (0x1a00 + 8 * (143 + 2 * k), 0x1a00 + 8 * (143 + 2 * (k + 1)))] s u := by
  set mbase := base + 0x123c#64 with hmbase
  have hmbase4 : mbase.toNat % 4 = 0 := by
    rw [hmbase, BitVec.toNat_add, show (0x123c#64 : Word).toNat = 0x123c from rfl,
      Nat.mod_mod_of_dvd _ (show 4 ∣ 2 ^ 64 by decide)]
    omega
  set r0 := merkleRadAt (2 * k) with hr0
  set r1 := merkleRadAt (2 * k + 1) with hr1
  have hr0_pos : 0 < r0 := merkleRadAt_pos (2 * k)
  have hr1_pos : 0 < r1 := merkleRadAt_pos (2 * k + 1)
  have hr0_le : r0 ≤ 17280 := merkleRadAt_le (2 * k)
  have hr1_le : r1 ≤ 17280 := merkleRadAt_le (2 * k + 1)
  have hr01_pos : 0 < r0 * r1 := Nat.mul_pos hr0_pos hr1_pos
  have hr01_lt : r0 * r1 < 2 ^ 32 := by
    have : r0 * r1 ≤ 17280 * 17280 := Nat.mul_le_mul hr0_le hr1_le
    omega
  -- `[12..16]` select `s7 = r0`
  have hsel0 : ∃ u1 : MachineState, ∃ st0 : Nat,
      st0 ≤ 5 ∧ Steps image s st0 st0 u1 ∧
      u1.pc = mbase + BitVec.ofNat 64 (4 * 17) ∧
      u1.getReg .x23 = BitVec.ofNat 64 r0 ∧
      RegsPreserved [.x5, .x23] s u1 ∧
      (∀ a, u1.getMem a = s.getMem a) := by
    have hstP := symRun_reloc utSymRad0Pre utIndepRad0Pre (CodeAt.sub hmcode 12 4 (by decide)) s hpc
      (by simp [Result.obligs, utSymRad0Pre.res, Oblig.all])
    set w := utSymRad0Pre.res.st.toState s _ with hw
    have hregP : RegsPreserved [.x5, .x23] s w := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, w.getMem a = s.getMem a := SymState.memEq_of_nil utMemRad0Pre s _
    have hsh : (BitVec.ofNat 64 (2 * k)).toNat % 64 = 2 * k := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbit := mask37_bit_eq (2 * k) (by omega)
    by_cases hb0 : (MASK_37 / 2 ^ (2 * k)) % 2 = 0
    · refine ⟨w, 4, by decide,
        Steps.of_eq hstP (by rw [show utSymRad0Pre.res.steps = 4 from rfl]) (by rw [show utSymRad0Pre.res.cycles = 4 from rfl]),
        by simp only [hw, SymState.toState_pc, utSymRad0Pre.res, E.eval, BinOp.eval, CmpOp.eval,
             hx20, hx8, hsh, hbit, hb0, decide_true, ↓reduceIte]
           exact bv_reloc_off mbase _ _ _ rfl,
        by simp only [hw, SymState.toState_getReg, utSymRad0Pre.res, RegFile.get, E.eval, BinOp.eval, hx21, BitVec.add_zero]
           rw [hr0, merkleRadAt, if_pos hb0],
        hregP, hmemP⟩
    · have hwpc : w.pc = mbase + BitVec.ofNat 64 (4 * 16) := by
        simp only [hw, SymState.toState_pc, utSymRad0Pre.res, E.eval, BinOp.eval, CmpOp.eval,
          hx20, hx8, hsh, hbit, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off mbase _ _ _ rfl
      have hstA := symRun_reloc utSymRad0Alt utIndepRad0Alt (CodeAt.sub hmcode 16 1 (by decide)) w hwpc
        (by simp [Result.obligs, utSymRad0Alt.res, Oblig.all])
      set w1 := utSymRad0Alt.res.st.toState w _ with hw1
      have hregA : RegsPreserved [.x23] w w1 := SymState.regsPreserved (by decide) w _
      refine ⟨w1, 5, le_rfl,
        Steps.of_eq (hstP.trans hstA)
          (by rw [show utSymRad0Pre.res.steps = 4 from rfl, show utSymRad0Alt.res.steps = 1 from rfl])
          (by rw [show utSymRad0Pre.res.cycles = 4 from rfl, show utSymRad0Alt.res.cycles = 1 from rfl]),
        by simp only [hw1, SymState.toState_pc, utSymRad0Alt.res, E.eval]; exact bv_reloc_off mbase _ _ _ rfl,
        by simp only [hw1, SymState.toState_getReg, utSymRad0Alt.res, RegFile.get, E.eval, BinOp.eval,
             hregP .x22 (by decide), hx22, BitVec.add_zero]
           rw [hr0, merkleRadAt, if_neg hb0],
        hregP.trans (hregA.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil utMemRad0Alt, hmemP]⟩
  obtain ⟨u1, st0, hst0_le, hst0, hu1pc, hu1_23, hreg0, hmem0⟩ := hsel0
  -- `[17..22]` select `t2 = r1`
  have hsel1 : ∃ u2 : MachineState, ∃ st1 : Nat,
      st1 ≤ 6 ∧ Steps image u1 st1 st1 u2 ∧
      u2.pc = mbase + BitVec.ofNat 64 (4 * 23) ∧
      u2.getReg .x7 = BitVec.ofNat 64 r1 ∧
      RegsPreserved [.x5, .x6, .x7] u1 u2 ∧
      (∀ a, u2.getMem a = u1.getMem a) := by
    have hstP := symRun_reloc utSymRad1Pre utIndepRad1Pre (CodeAt.sub hmcode 17 5 (by decide)) u1 hu1pc
      (by simp [Result.obligs, utSymRad1Pre.res, Oblig.all])
    set w := utSymRad1Pre.res.st.toState u1 _ with hw
    have hregP : RegsPreserved [.x5, .x6, .x7] u1 w := SymState.regsPreserved (by decide) u1 _
    have hmemP : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil utMemRad1Pre u1 _
    have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 (2 * k) := by rw [hreg0 .x8 (by decide), hx8]
    have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 MASK_37 := by rw [hreg0 .x20 (by decide), hx20]
    have hu1_21 : u1.getReg .x21 = 17280#64 := by rw [hreg0 .x21 (by decide), hx21]
    have hu1_22 : u1.getReg .x22 = 11520#64 := by rw [hreg0 .x22 (by decide), hx22]
    have hsh : (BitVec.ofNat 64 (2 * k) + 1#64).toNat % 64 = 2 * k + 1 := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbit := mask37_bit_eq (2 * k + 1) (by omega)
    by_cases hb1 : (MASK_37 / 2 ^ (2 * k + 1)) % 2 = 0
    · refine ⟨w, 5, by decide,
        Steps.of_eq hstP (by rw [show utSymRad1Pre.res.steps = 5 from rfl]) (by rw [show utSymRad1Pre.res.cycles = 5 from rfl]),
        by simp only [hw, SymState.toState_pc, utSymRad1Pre.res, E.eval, BinOp.eval, CmpOp.eval,
             hu1_20, hu1_8, hsh, hbit, hb1, decide_true, ↓reduceIte]
           exact bv_reloc_off mbase _ _ _ rfl,
        by simp only [hw, SymState.toState_getReg, utSymRad1Pre.res, RegFile.get, E.eval, BinOp.eval, hu1_21, BitVec.add_zero]
           rw [hr1, merkleRadAt, if_pos hb1],
        hregP, hmemP⟩
    · have hwpc : w.pc = mbase + BitVec.ofNat 64 (4 * 22) := by
        simp only [hw, SymState.toState_pc, utSymRad1Pre.res, E.eval, BinOp.eval, CmpOp.eval,
          hu1_20, hu1_8, hsh, hbit, hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off mbase _ _ _ rfl
      have hstA := symRun_reloc utSymRad1Alt utIndepRad1Alt (CodeAt.sub hmcode 22 1 (by decide)) w hwpc
        (by simp [Result.obligs, utSymRad1Alt.res, Oblig.all])
      set w1 := utSymRad1Alt.res.st.toState w _ with hw1
      have hregA : RegsPreserved [.x7] w w1 := SymState.regsPreserved (by decide) w _
      refine ⟨w1, 6, le_rfl,
        Steps.of_eq (hstP.trans hstA)
          (by rw [show utSymRad1Pre.res.steps = 5 from rfl, show utSymRad1Alt.res.steps = 1 from rfl])
          (by rw [show utSymRad1Pre.res.cycles = 5 from rfl, show utSymRad1Alt.res.cycles = 1 from rfl]),
        by simp only [hw1, SymState.toState_pc, utSymRad1Alt.res, E.eval]; exact bv_reloc_off mbase _ _ _ rfl,
        by simp only [hw1, SymState.toState_getReg, utSymRad1Alt.res, RegFile.get, E.eval, BinOp.eval,
             hregP .x22 (by decide), hu1_22, BitVec.add_zero]
           rw [hr1, merkleRadAt, if_neg hb1],
        hregP.trans (hregA.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil utMemRad1Alt, hmemP]⟩
  obtain ⟨u2, st1, hst1_le, hst1, hu2pc, hu2_7, hreg1, hmem1⟩ := hsel1
  -- `[23..26]` `a0 := r0 * r1`, `a1 := 19 - k`
  have hstM := symRun_reloc utSymPairMul utIndepPairMul (CodeAt.sub hmcode 23 4 (by decide)) u2 hu2pc
    (by simp [Result.obligs, utSymPairMul.res, Oblig.all])
  set u3 := utSymPairMul.res.st.toState u2 _ with hu3
  have hregM : RegsPreserved [.x10, .x11, .x28] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemM : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil utMemPairMul u2 _
  have hu3pc : u3.pc = mbase + BitVec.ofNat 64 (4 * 27) := by
    simp only [hu3, SymState.toState_pc, utSymPairMul.res, E.eval]; exact bv_reloc_off mbase _ _ _ rfl
  have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 r0 := by rw [hreg1 .x23 (by decide), hu1_23]
  have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 (2 * k) := by rw [hreg1 .x8 (by decide), hreg0 .x8 (by decide), hx8]
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (r0 * r1) := by
    simp only [hu3, SymState.toState_getReg, utSymPairMul.res, RegFile.get, E.eval, BinOp.eval, hu2_23, hu2_7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (19 - k) := by
    simp only [hu3, SymState.toState_getReg, utSymPairMul.res, RegFile.get, E.eval, BinOp.eval, hu2_8,
      show (1#64 : Word).toNat % 64 = 1 from rfl, bv_shr_ofNat_eq (2 * k) 1 (by omega),
      show (2 * k) / 2 ^ 1 = k by omega]
    have hk_toNat : (BitVec.ofNat 64 k).toNat = k := bv_ofNat_toNat_of_lt (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, show (19#64 : Word).toNat = 19 from rfl, hk_toNat]; omega),
      show (19#64 : Word).toNat = 19 from rfl, hk_toNat, bv_ofNat_toNat_of_lt (by omega)]
  -- `[27]` `jal ra, divmod_limbs32`
  have hf27 : fetch image u3 = some (.base (.JAL .x1 0x1fed18#21)) := by
    rw [CodeAt.fetch_at hmcode 27 _ ut_jal_27 u3 hu3pc, dec_jal_27]
  have hjal27 := Steps.of_jal_ra hf27
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1fed18#21) with hu4
  have hu4pc : u4.pc = base - 0x40#64 := by
    change u3.pc + signExtend21 0x1fed18#21 = base - 0x40#64
    rw [hu3pc, hmbase, BitVec.add_assoc, BitVec.add_assoc,
      show (0x123c#64 : Word) + (BitVec.ofNat 64 (4 * 27) + signExtend21 0x1fed18#21) = -0x40#64 by decide,
      ← sub_eq_add_neg]
  have hregJ : RegsPreserved [.x1] u3 u4 := fun r hr => by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM, hmem1, hmem0]
  set curV := v0 / (smallRadList.take (143 + 2 * k)).prod with hcurV
  obtain ⟨u5, hstD, hu5pc, hu5_10, hlimbs5, hregD, hmemD⟩ :=
    divmodLimbs32_spec hdml (19 - k) curV (r0 * r1) (by omega) (by omega) hr01_pos hr01_lt u4 hu4pc
      ⟨hlimbs.1, fun i hi => by rw [hmem4]; exact hlimbs.2 i hi⟩
      (by rw [hregJ .x10 (by decide), hu3_10])
      (by rw [hregJ .x11 (by decide), hu3_11])
  have hu5pc' : u5.pc = mbase + BitVec.ofNat 64 (4 * 28) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
    exact jal_ret_pc_eq hmbase4 27 (by decide)
  have hreg5 : RegsPreserved utPairClob s u5 :=
    ((((hreg0.mono (by decide)).trans (hreg1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregM.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu5_8 : u5.getReg .x8 = BitVec.ofNat 64 (2 * k) := by rw [hregD .x8 (by decide), hregJ .x8 (by decide), hregM .x8 (by decide), hu2_8]
  have hu5_9 : u5.getReg .x9 = 36#64 := by rw [hreg5 .x9 (by decide), hx9]
  have hu5_18 : u5.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k)) := by
    rw [hregD .x18 (by decide), hregJ .x18 (by decide), hregM .x18 (by decide), hreg1 .x18 (by decide), hreg0 .x18 (by decide), hx18]
  have hu5_23 : u5.getReg .x23 = BitVec.ofNat 64 r0 := by
    rw [hregD .x23 (by decide), hregJ .x23 (by decide), hregM .x23 (by decide), hu2_23]
  -- `[28..34]` split remainder into `(q % r0, q / r0)` and store at `0(s2), 8(s2)`
  have ha0_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k))).toNat = 0x1a00 + 8 * (143 + 2 * k) :=
    digAddr_toNat (143 + 2 * k) (by omega)
  have ha1_eq : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k)) + 8#64 =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k + 1)) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
    exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
  have ha1_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k + 1))).toNat = 0x1a00 + 8 * (143 + 2 * k + 1) :=
    digAddr_toNat (143 + 2 * k + 1) (by omega)
  have hne01 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k)) ≠
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k + 1)) := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [ha0_toNat, ha1_toNat] at h1; omega
  have hstQ := symRun_reloc utSymPairPost utIndepPairPost (CodeAt.sub hmcode 28 7 (by decide)) u5 hu5pc'
    (by simp only [Result.obligs, utSymPairPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu5_18, ha1_eq, BitVec.add_zero, and_true]
        exact ⟨accessValid_of_nat _ 8 (by rw [ha1_toNat]; unfold MEMORY_BYTES; omega) (by rw [ha1_toNat]; omega),
          accessValid_of_nat _ 8 (by rw [ha0_toNat]; unfold MEMORY_BYTES; omega) (by rw [ha0_toNat]; omega)⟩)
  set u6 := utSymPairPost.res.st.toState u5 _ with hu6
  have hregQ : RegsPreserved [.x6, .x8, .x10, .x18] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemQ : MemEqOutside [(0x1a00 + 8 * (143 + 2 * k), 0x1a00 + 8 * (143 + 2 * (k + 1)))] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [utSymPairPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu5_18, ha1_eq, BitVec.add_zero] at h1
        first | rw [ha0_toNat] at h1 | rw [ha1_toNat] at h1
        omega))]
  have hmem6 : MemEqOutside [(0x1800, 0x1898), (0x1a00 + 8 * (143 + 2 * k), 0x1a00 + 8 * (143 + 2 * (k + 1)))] s u6 := by
    intro a ha
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
        hmemD a (by intro r hr; simp at hr; subst hr; omega), hmem4]
  have hnext8 : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
    rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k)) + 16#64 =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * (k + 1))) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, bv_ofNat_add]
    exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
  have hult_eq : (BitVec.ofNat 64 (2 * (k + 1))).ult 36#64 = decide (k + 1 < 18) := by
    simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 2 * (k + 1) < 2 ^ 64),
      show (36#64 : Word).toNat = 36 from rfl, decide_eq_decide]; omega
  have hlen0 : 143 + 2 * k < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
  have hlen1 : 143 + 2 * k + 1 < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
  have hrad0 : smallRadList.getD (143 + 2 * k) 0 = r0 := merkleRad_eq (2 * k) (by omega)
  have hrad1 : smallRadList.getD (143 + 2 * k + 1) 0 = r1 := by
    rw [Nat.add_assoc]; exact merkleRad_eq (2 * k + 1) (by omega)
  have hprod1 : (smallRadList.take (143 + 2 * k + 1)).prod = (smallRadList.take (143 + 2 * k)).prod * r0 := by
    rw [take_succ_prod _ _ hlen0, hrad0]
  have hprod2 : (smallRadList.take (143 + 2 * (k + 1))).prod = (smallRadList.take (143 + 2 * k)).prod * (r0 * r1) := by
    rw [show 143 + 2 * (k + 1) = (143 + 2 * k + 1) + 1 by omega, take_succ_prod _ _ hlen1, hrad1, hprod1, Nat.mul_assoc]
  have hq_lt64 : curV % (r0 * r1) < 2 ^ 64 := lt_trans (Nat.mod_lt _ hr01_pos) (by omega)
  have hr0_lt64 : r0 < 2 ^ 64 := by omega
  refine ⟨u6, st0 + st1 + 4 + 1 + (8 + 8 * (19 - k)) + 7, st0 + st1 + 7 + 1 + (8 + 14 * (19 - k)) + 13,
    by unfold stMixPair; omega, by unfold cycMixPair; omega,
    Steps.of_eq (hst0.trans (hst1.trans (hstM.trans (hjal27.trans (hstD.trans hstQ)))))
      (by rw [show utSymPairMul.res.steps = 4 from rfl, show utSymPairPost.res.steps = 7 from rfl]; omega)
      (by rw [show utSymPairMul.res.cycles = 7 from rfl, show utSymPairPost.res.cycles = 13 from rfl]; omega),
    by simp only [hu6, SymState.toState_pc, utSymPairPost.res, E.eval, BinOp.eval, CmpOp.eval,
         hu5_8, hu5_9, hnext8, hult_eq]
       by_cases hkn : k + 1 < 18
       · simp only [hkn, decide_true, ↓reduceIte]; exact bv_reloc_off mbase _ _ _ rfl
       · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off mbase _ _ _ rfl,
    by simp only [hu6, SymState.toState_getReg, utSymPairPost.res, RegFile.get, E.eval, BinOp.eval, hu5_8, hnext8],
    by simp only [hu6, SymState.toState_getReg, utSymPairPost.res, RegFile.get, E.eval, BinOp.eval, hu5_18, hnext18],
    by have he : curV / (r0 * r1) = v0 / (smallRadList.take (143 + 2 * (k + 1))).prod := by
         rw [hcurV, Nat.div_div_eq_div_mul, hprod2]
       rw [← he]
       exact hlimbs5.of_memEqOutside (by omega) hmemQ (by intro r hr; simp at hr; subst hr; omega),
    fun i hi => by
      by_cases hiold : i < 143 + 2 * k
      · have ha := digAddr_toNat i (by omega)
        rw [hmem6 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
        exact hdigs i hiold
      · rcases (show i = 143 + 2 * k ∨ i = 143 + 2 * k + 1 by omega) with rfl | rfl
        · rw [decode_getD _ _ _ hlen0, hrad0, ← hcurV]
          simp only [hu6, SymState.toState_getMem, utSymPairPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu5_18, hu5_10, hu5_23, ha1_eq, BitVec.add_zero]
          rw [if_neg hne01, if_pos trivial, rv64_remu_ofNat _ _ hq_lt64 hr0_pos hr0_lt64, Nat.mod_mul_right_mod]
        · rw [decode_getD _ _ _ hlen1, hrad1, hprod1, ← Nat.div_div_eq_div_mul, ← hcurV]
          simp only [hu6, SymState.toState_getMem, utSymPairPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu5_18, hu5_10, hu5_23, ha1_eq, BitVec.add_zero]
          rw [if_pos trivial, rv64_divu_ofNat _ _ hq_lt64 hr0_pos hr0_lt64, Nat.mod_mul_right_div_self],
    hreg5.trans (hregQ.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hmem6⟩

/-- Loop `[12..34]`: 18 pairs covering Merkle digits `143..178`, shrinking from `19` limbs to `2`. -/
private theorem us_mix_pair_loop {image : Image} {base : Word}
    (hmcode : CodeAt image (base + 0x123c#64) CODE_vf_us_merkle_small)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) (hv0 : v0 < 2 ^ 1568) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 18) (s : MachineState),
      LimbsInMem s (19 - k) (v0 / (smallRadList.take (143 + 2 * k)).prod) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (143 + 2 * k) →
      s.pc = base + 0x123c#64 + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x8 = BitVec.ofNat 64 (2 * k) →
      s.getReg .x9 = 36#64 →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + 2 * k)) →
      s.getReg .x20 = BitVec.ofNat 64 MASK_37 →
      s.getReg .x21 = 17280#64 →
      s.getReg .x22 = 11520#64 →
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ ((List.range' k (rem + 1)).map stMixPair).sum ∧
        cyc ≤ ((List.range' k (rem + 1)).map cycMixPair).sum ∧
        Steps image s st cyc t ∧
        t.pc = base + 0x123c#64 + BitVec.ofNat 64 (4 * 35) ∧
        t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 179) ∧
        LimbsInMem t 2 (v0 / (smallRadList.take 179).prod) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 179 ∧
        RegsPreserved utPairClob s t ∧
        MemEqOutside [(0x1800, 0x1898), (0x1a00 + 8 * (143 + 2 * k), 0x1a00 + 8 * 179)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20 hx21 hx22
    obtain rfl : k = 17 := by omega
    obtain ⟨u, st1, cyc1, hst1, hcyc1, hst, hupc, _, hu18, hl, hd, hreg, hmem⟩ :=
      us_mix_pair_step hmcode hdml hbase4 v0 17 (by decide) s hlimbs hdigs hpc hx8 hx9 hx18 hx20 hx21 hx22
    exact ⟨u, st1, cyc1, by simpa using hst1, by simpa using hcyc1, hst, by simpa using hupc, hu18,
      by simpa using hl, hd, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20 hx21 hx22
    obtain ⟨u, st1, cyc1, hst1, hcyc1, hst, hupc, hu8, hu18, hl, hd, hreg, hmem⟩ :=
      us_mix_pair_step hmcode hdml hbase4 v0 k (by omega) s hlimbs hdigs hpc hx8 hx9 hx18 hx20 hx21 hx22
    have hPpos : 0 < (smallRadList.take (143 + 2 * (k + 1))).prod := by
      rw [take143_add_prod, smallHead_prod_val]
      have hmk : 0 < (smallMerkleList.take (2 * (k + 1))).prod := by
        apply List.prod_pos; intro r hr
        have hmem_mk := List.mem_of_mem_take hr
        unfold smallMerkleList at hmem_mk
        rcases List.mem_map.mp hmem_mk with ⟨j, _, rfl⟩
        rw [← merkleRadAt_eq_mHi j.val j.isLt]; exact merkleRadAt_pos j.val
      positivity
    have hlt_next : v0 / (smallRadList.take (143 + 2 * (k + 1))).prod < 2 ^ (32 * (19 - (k + 1))) := by
      apply div_lt_of_lt_mul_le hv0 hPpos
      rw [take143_add_prod]
      exact shrink_mk_pair (k + 1) (by omega)
    have hl_next : LimbsInMem u (19 - (k + 1)) (v0 / (smallRadList.take (143 + 2 * (k + 1))).prod) :=
      hl.shrink (by omega) hlt_next
    obtain ⟨t, stT, cycT, hstT, hcycT, hst', htpc, ht18, htl, htd, hreg', hmem'⟩ :=
      ih (k + 1) (by omega) u hl_next hd (by simpa [show k + 1 < 18 by omega] using hupc)
        hu8 (by rw [hreg .x9 (by decide), hx9]) hu18
        (by rw [hreg .x20 (by decide), hx20]) (by rw [hreg .x21 (by decide), hx21])
        (by rw [hreg .x22 (by decide), hx22])
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact ⟨t, st1 + stT, cyc1 + cycT, by omega, by omega, hst.trans hst', htpc, ht18, htl, htd,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmem' a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

def usTailClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x22, .x23, .x28, .x29]

/-- `CODE_unpack_sig[98]` + `CODE_vf_us_merkle_small`: digits `143..179`, then limbs `0..1`
    hold the quotient by the full radix product. -/
theorem us_mix_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hmcode : CodeAt image (base + 0x123c#64) CODE_vf_us_merkle_small)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) (hv0 : v0 < 2 ^ 1568) (s : MachineState)
    (hlimbs : LimbsInMem s 19 (v0 / (smallHeadList.prod * 143 ^ 9 * 135 ^ 124)))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) 143)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 98))
    (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 143)) :
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 2112 ∧ cyc ≤ 3420 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 105) ∧
      LimbsInMem t 2 (v0 / smallRadList.prod) ∧
      SmallDigsInMem t (FracCodec.decode smallRadList v0) 180 ∧
      RegsPreserved usTailClob s t ∧
      MemEqOutside [(0x1800, 0x1898), (0x1e78, 0x1fa0)] s t := by
  set mbase := base + 0x123c#64 with hmbase
  have hmbase4 : mbase.toNat % 4 = 0 := hmcode.2.1
  -- `unpack_sig[98]` `j 0x2f08`
  have hf98 : fetch image s = some (.base (.JAL .x0 0x0010b4#21)) := by
    rw [CodeAt.fetch_at hcode 98 _ us_j_98 s hpc, dec_j_98]
  have hj98 := Steps.of_j hf98
  set u0 := s.setPC (s.pc + signExtend21 0x0010b4#21) with hu0
  have hu0pc : u0.pc = mbase + BitVec.ofNat 64 (4 * 0) := by
    change s.pc + signExtend21 0x0010b4#21 = (base + 0x123c#64) + 0#64
    rw [BitVec.add_zero, hpc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 98) + signExtend21 0x0010b4#21 = 0x123c#64 by decide]
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := fun _ => rfl
  -- `merkle_small[0..11]` init
  have hstI := symRun_reloc utSymInit utIndepInit (CodeAt.sub hmcode 0 12 (by decide)) u0 hu0pc
    (by simp [Result.obligs, utSymInit.res, Oblig.all])
  set u1 := utSymInit.res.st.toState u0 _ with hu1
  have hregI : RegsPreserved [.x8, .x9, .x20, .x21, .x22] u0 u1 := SymState.regsPreserved (by decide) u0 _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil utMemInit, hmem0]
  -- `merkle_small[12..34]` 18 pairs
  obtain ⟨u2, stP, cycP, hstP, hcycP, hstLoop, hu2pc, hu2_18, hlimbs2, hdigs2, hregLoop, hmemLoop⟩ :=
    us_mix_pair_loop hmcode hdml hbase4 v0 hv0 17 0 (by decide) u1
      (by rw [Nat.mul_zero, take143_add_prod]; simp only [List.take_zero, List.prod_nil, Nat.mul_one]
          exact ⟨hlimbs.1, fun i hi => by rw [hmemI]; exact hlimbs.2 i hi⟩)
      (fun i hi => by rw [hmemI]; exact hdigs i hi)
      (by simp only [hu1, SymState.toState_pc, utSymInit.res, E.eval]; exact bv_reloc_off mbase _ _ _ rfl)
      (by simp [hu1, utSymInit.res, RegFile.get, E.eval])
      (by simp [hu1, utSymInit.res, RegFile.get, E.eval])
      (by rw [hregI .x18 (by decide), hu0, MachineState.getReg_setPC, hx18])
      (by simp only [hu1, SymState.toState_getReg, utSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, utSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, utSymInit.res, RegFile.get, E.eval, BinOp.eval])
  rw [show ((List.range' 0 (17 + 1)).map stMixPair).sum = 2070 from rfl] at hstP
  rw [show ((List.range' 0 (17 + 1)).map cycMixPair).sum = 3366 from rfl] at hcycP
  have hu2_22 : u2.getReg .x22 = 11520#64 := by
    rw [hregLoop .x22 (by decide)]
    simp only [hu1, SymState.toState_getReg, utSymInit.res, RegFile.get, E.eval, BinOp.eval]
  -- `merkle_small[35..36]` set `a0 = 11520, a1 = 2`
  have hstTP := symRun_reloc utSymTailPre utIndepTailPre (CodeAt.sub hmcode 35 2 (by decide)) u2 hu2pc
    (by simp [Result.obligs, utSymTailPre.res, Oblig.all])
  set u3 := utSymTailPre.res.st.toState u2 _ with hu3
  have hregTP : RegsPreserved [.x10, .x11] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemTP : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil utMemTailPre u2 _
  have hu3pc : u3.pc = mbase + BitVec.ofNat 64 (4 * 37) := by
    simp only [hu3, SymState.toState_pc, utSymTailPre.res, E.eval]; exact bv_reloc_off mbase _ _ _ rfl
  -- `merkle_small[37]` `jal ra, divmod_limbs32`
  have hf37 : fetch image u3 = some (.base (.JAL .x1 0x1fecf0#21)) := by
    rw [CodeAt.fetch_at hmcode 37 _ ut_jal_37 u3 hu3pc, dec_jal_37]
  have hjal37 := Steps.of_jal_ra hf37
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1fecf0#21) with hu4
  have hu4pc : u4.pc = base - 0x40#64 := by
    change u3.pc + signExtend21 0x1fecf0#21 = base - 0x40#64
    rw [hu3pc, hmbase, BitVec.add_assoc, BitVec.add_assoc,
      show (0x123c#64 : Word) + (BitVec.ofNat 64 (4 * 37) + signExtend21 0x1fecf0#21) = -0x40#64 by decide,
      ← sub_eq_add_neg]
  have hregJ37 : RegsPreserved [.x1] u3 u4 := fun r hr => by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
  have hmem4_2 : ∀ a, u4.getMem a = u2.getMem a := fun a => by
    rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP]
  set curV36 := v0 / (smallRadList.take 179).prod with hcurV36
  obtain ⟨u5, hstD37, hu5pc, hu5_10, hlimbs5, hregD37, hmemD37⟩ :=
    divmodLimbs32_spec hdml 2 curV36 11520 (by decide) (by decide) (by decide) (by decide) u4 hu4pc
      ⟨hlimbs2.1, fun i hi => by rw [hmem4_2]; exact hlimbs2.2 i hi⟩
      (by rw [hregJ37 .x10 (by decide)]
          simp only [hu3, SymState.toState_getReg, utSymTailPre.res, RegFile.get, E.eval, BinOp.eval, hu2_22, BitVec.add_zero])
      (by rw [hregJ37 .x11 (by decide)]; simp [hu3, utSymTailPre.res, RegFile.get, E.eval])
  have hu5pc' : u5.pc = mbase + BitVec.ofNat 64 (4 * 38) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
    exact jal_ret_pc_eq hmbase4 37 (by decide)
  have hu5_18 : u5.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 179) := by
    rw [hregD37 .x18 (by decide), hregJ37 .x18 (by decide), hregTP .x18 (by decide), hu2_18]
  -- `merkle_small[38]` store digit 179
  have ha179 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 179)).toNat = 0x1a00 + 8 * 179 := digAddr_toNat 179 (by decide)
  have hstTS := symRun_reloc utSymTailStore utIndepTailStore (CodeAt.sub hmcode 38 1 (by decide)) u5 hu5pc'
    (by simp only [Result.obligs, utSymTailStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu5_18, BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8 (by rw [ha179]; unfold MEMORY_BYTES; omega) (by rw [ha179]))
  set u6 := utSymTailStore.res.st.toState u5 _ with hu6
  have hregTS : RegsPreserved [] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemTS : MemEqOutside [(0x1a00 + 8 * 179, 0x1a00 + 8 * 180)] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [utSymTailStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu5_18, BitVec.add_zero] at h1
      rw [ha179] at h1; omega)]
  have hu6pc : u6.pc = mbase + BitVec.ofNat 64 (4 * 39) := by
    simp only [hu6, SymState.toState_pc, utSymTailStore.res, E.eval]; exact bv_reloc_off mbase _ _ _ rfl
  -- `merkle_small[39]` `j unpack_sig[105]`
  have hf39 : fetch image u6 = some (.base (.JAL .x0 0x1feecc#21)) := by
    rw [CodeAt.fetch_at hmcode 39 _ ut_j_39 u6 hu6pc, dec_j_39]
  have hj39 := Steps.of_j hf39
  set t := u6.setPC (u6.pc + signExtend21 0x1feecc#21) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 105) := by
    change u6.pc + signExtend21 0x1feecc#21 = base + BitVec.ofNat 64 (4 * 105)
    rw [hu6pc, hmbase, BitVec.add_assoc, BitVec.add_assoc,
      show (0x123c#64 : Word) + (BitVec.ofNat 64 (4 * 39) + signExtend21 0x1feecc#21) = BitVec.ofNat 64 (4 * 105) by decide]
  have hlen179 : 179 < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
  have hrad179 : smallRadList.getD 179 0 = 11520 := by
    rw [show (179 : Nat) = 143 + 36 from rfl, merkleRad_eq 36 (by decide), merkleRadAt_36]
  have hprodAll : (smallRadList.take 179).prod * 11520 = smallRadList.prod := by
    rw [← hrad179, ← take_succ_prod _ 179 hlen179,
      List.take_of_length_le (by rw [smallRadList_length])]
  have hmem_st : MemEqOutside [(0x1800, 0x1898), (0x1e78, 0x1fa0)] s t := by
    intro a ha
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [ht, MachineState.getMem_setPC,
        hmemTS a (by intro r hr; simp at hr; subst hr; omega),
        hmemD37 a (by intro r hr; simp at hr; subst hr; omega),
        hmem4_2,
        hmemLoop a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
        hmemI]
  have hreg_st : RegsPreserved usTailClob s t := by
    intro r hr
    have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∈ usTailClob) → ∀ {a b : MachineState},
        RegsPreserved cl a b → b.getReg r = a.getReg r := fun cl hsub _ _ hp => hp r fun hx => hr (hsub _ hx)
    rw [ht, MachineState.getReg_setPC, hm _ (by decide) hregTS, hm _ (by decide) hregD37,
        hm _ (by decide) hregJ37, hm _ (by decide) hregTP, hm _ (by decide) hregLoop,
        hm _ (by decide) hregI, hu0, MachineState.getReg_setPC]
  refine ⟨t, 1 + 12 + stP + 2 + 1 + 24 + 1 + 1, 1 + 12 + cycP + 2 + 1 + 36 + 1 + 1,
    by clear * - hstP; omega, by clear * - hcycP; omega,
    Steps.of_eq (hj98.trans (hstI.trans (hstLoop.trans (hstTP.trans (hjal37.trans (hstD37.trans (hstTS.trans hj39)))))))
      (by rw [show utSymInit.res.steps = 12 from rfl, show utSymTailPre.res.steps = 2 from rfl,
              show utSymTailStore.res.steps = 1 from rfl]; clear * -; omega)
      (by rw [show utSymInit.res.cycles = 12 from rfl, show utSymTailPre.res.cycles = 2 from rfl,
              show utSymTailStore.res.cycles = 1 from rfl]; clear * -; omega),
    htpc,
    by have he : curV36 / 11520 = v0 / smallRadList.prod := by
         rw [hcurV36, Nat.div_div_eq_div_mul, hprodAll]
       rw [← he]
       have hl6 := hlimbs5.of_memEqOutside (by decide) hmemTS (by intro r hr; simp at hr; subst hr; omega)
       exact ⟨hl6.1, fun i hi => by rw [ht, MachineState.getMem_setPC]; exact hl6.2 i hi⟩,
    fun i hi => by
      by_cases hi179 : i < 179
      · have ha := digAddr_toNat i (by omega)
        rw [ht, MachineState.getMem_setPC,
            hmemTS _ (by intro r hr; simp at hr; subst hr; omega),
            hmemD37 _ (by intro r hr; simp at hr; subst hr; omega), hmem4_2]
        exact hdigs2 i hi179
      · obtain rfl : i = 179 := by omega
        rw [decode_getD _ _ _ hlen179, hrad179, ← hcurV36, ht, MachineState.getMem_setPC]
        simp only [hu6, SymState.toState_getMem, utSymTailStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5_18, hu5_10, BitVec.add_zero, ↓reduceIte],
    hreg_st, hmem_st⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail
