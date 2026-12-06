import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadLoop
import ShrincsGolfCandidate.F139_2846.WireLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoad
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadLoop
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000

private def frameState : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block finalWord := symRunAux {} verify_block_14f4 0x14f4#64 12 frameState

private theorem frame_eq (s : MachineState) (hpc : s.pc = 0x14f4#64) (hsp : s.getReg .x2 = stack) :
    frameState.toState s 0x14f4#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

def wireWord (raw : Bytes SIG_BYTES) (i : Nat) : BitVec 32 :=
  ((unpackRegions raw).tail).extractLsb' (32 * i) 32

private theorem getWireByte (s : MachineState) (msg : Message) (pk : PublicKey)
    (raw : Bytes SIG_BYTES) (h : Loaded s msg pk raw) (i j : Nat) (hj : 2672 + 4 * i + j < 2846) :
    s.getByte (inputAddr i + BitVec.ofNat 64 j) = raw.extractLsb' (21376 + 32 * i + 8 * j) 8 := by
  have he : inputAddr i + BitVec.ofNat 64 j = 80#64 + BitVec.ofNat 64 (2672 + 4 * i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [inputAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [he, h.signature _ hj]
  congr 1
  omega

private theorem fullWord (s : MachineState) (msg : Message) (pk : PublicKey)
    (raw : Bytes SIG_BYTES) (h : Loaded s msg pk raw) (i : Nat) (hi : i < 43) :
    assembled s (inputAddr i) = wireWord raw i := by
  unfold assembled
  rw [getWireByte s msg pk raw h i 3 (by omega), getWireByte s msg pk raw h i 2 (by omega),
    getWireByte s msg pk raw h i 1 (by omega),
    show s.getByte (inputAddr i) = raw.extractLsb' (21376 + 32 * i) 8 by
      simpa only [BitVec.add_zero, Nat.mul_zero, Nat.add_zero] using getWireByte s msg pk raw h i 0 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change _ = ((raw.extractLsb' 21376 1392).extractLsb' (32 * i) 32).getLsbD j
  have hr : 32 * i + j < 1392 := by omega
  simp only [BitVec.getLsbD_extractLsb', hj, hr, decide_true, Bool.true_and]
  interval_cases j <;>
    simp only [VerifyDecodeRead.appendByte, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, Nat.reduceSub, Nat.reduceLT,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false] <;> congr 1 <;> omega

private theorem partialWord (s : MachineState) (msg : Message) (pk : PublicKey)
    (raw : Bytes SIG_BYTES) (h : Loaded s msg pk raw) :
    (s.getHalfword (inputAddr 43)).zeroExtend 32 = wireWord raw 43 := by
  have h0 := getWireByte s msg pk raw h 43 0 (by decide)
  have h1 := getWireByte s msg pk raw h 43 1 (by decide)
  have h0' : s.getByte 2924#64 = raw.extractLsb' 22752 8 := h0
  have h1' : s.getByte 2925#64 = raw.extractLsb' 22760 8 := h1
  have hw : s.getHalfword (inputAddr 43) = s.getByte 2925#64 ++ s.getByte 2924#64 := by
    change (s.getMem 2920#64).extractLsb' 32 16 =
      (s.getMem 2920#64).extractLsb' 40 8 ++ (s.getMem 2920#64).extractLsb' 32 8
    symm
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8)
  have hconcat : raw.extractLsb' 22760 8 ++ raw.extractLsb' 22752 8 = raw.extractLsb' 22752 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  rw [hw, h0', h1', hconcat]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change _ = ((raw.extractLsb' 21376 1392).extractLsb' 1376 32).getLsbD j
  by_cases h : j < 16
  · have hh : 1376 + j < 1392 := by omega
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj,
      h, hh, decide_true, Bool.true_and]
    congr 1
    omega
  · have hh : ¬1376 + j < 1392 := by omega
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj,
      h, hh, decide_false, decide_true, Bool.true_and, Bool.false_and]

/-- Load the two most significant bytes of the tail and set up the first
    batch. This write shares a dword with the last full limb. -/
theorem finish (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hpc : s.pc = 0x14f4#64) (hsp : s.getReg .x2 = stack) (h : Loaded s msg pk raw) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x1520#64 ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = 373301041#64 ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x18 = 0xa60#64 ∧
      t.getReg .x19 = digits ∧ t.getReg .x21 = 172#64 ∧ t.getReg .x22 = 139#64 ∧
      t.getReg .x20 = s.getReg .x20 ∧
      t.mem = (s.setWord32 (wordAddr 43) (wireWord raw 43)).mem := by
  let t := finalWord.res.toState s
  have ho : ∀ o ∈ finalWord.res.st.obl, o.holds s := by simp [finalWord.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_14f4 0x14f4#64 12 frameState
    finalWord.res finalWord codeAt_verify_block_14f4 ho).1
  rw [frame_eq s hpc hsp] at hs
  refine ⟨t, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have he : ((s.getHalfword (inputAddr 43)).zeroExtend 64).truncate 32 =
      (s.getHalfword (inputAddr 43)).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := (s.getHalfword (inputAddr 43)).isLt
    omega
  rw [← partialWord s msg pk raw h, ← he]
  funext a
  change memEval s finalWord.res.st.mem a = (s.setWord32 (wordAddr 43) _).mem a
  simp only [finalWord.res, memEval, Addr.eval, E.eval, UnOp.eval, LoadKind.fromWord, BinOp.eval,
    StoreKind.merge, MachineState.setWord32, MachineState.setMem, MachineState.getHalfword,
    MachineState.getMem, beq_iff_eq]
  rfl

/-- The arithmetic view of the 174-byte tail uses 44 words with the
    final word padded above its sixteen loaded bits. -/
def wireLimbs (raw : Bytes SIG_BYTES) : List (BitVec 32) :=
  VerifyTailValue.ofNat (unpackRegions raw).tail.toNat 44

theorem wireLimbs_length (raw : Bytes SIG_BYTES) : (wireLimbs raw).length = 44 :=
  VerifyTailValue.ofNat_length _ _

theorem wireLimbs_value (raw : Bytes SIG_BYTES) :
    TailLimbs.limbValue (wireLimbs raw) = (unpackRegions raw).tail.toNat := by
  unfold wireLimbs
  rw [VerifyTailValue.ofNat_value, Nat.mod_eq_of_lt]
  exact ((unpackRegions raw).tail).isLt.trans_le (by decide)

private theorem limb_get (raw : Bytes SIG_BYTES) (i : Fin (wireLimbs raw).length) :
    (wireLimbs raw)[i.val] = wireWord raw (43 - i.val) := by
  have hi : i.val < 44 := (wireLimbs_length raw) ▸ i.isLt
  rw [show (wireLimbs raw)[i.val] =
        BitVec.ofNat 32 ((unpackRegions raw).tail.toNat / (2 ^ 32) ^ (44 - (i.val + 1))) from
          VerifyTailValue.ofNat_get _ _ _ hi]
  apply BitVec.eq_of_toNat_eq
  simp only [wireWord, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ← pow_mul]
  rw [show 44 - (i.val + 1) = 43 - i.val by omega]

/-- Load the entire tail and preserve both the initialized count and the
    caller's saved return. Subsequent pops consume the loaded words in
    reverse address order. -/
theorem enter (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hpc : s.pc = verify_pc_unpack_signature) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h : Loaded s msg pk raw) :
    ∃ t, Steps verifyImage s 1667 1667 t ∧ t.pc = 0x1520#64 ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = 373301041#64 ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x18 = 0xa60#64 ∧
      t.getReg .x19 = digits ∧ t.getReg .x21 = 172#64 ∧ t.getReg .x22 = 139#64 ∧
      t.getReg .x20 = 0xffffffff#64 ∧
      t.getWord32 count = 44#32 ∧ t.getMem savedReturn = s.getReg .x1 ∧
      LimbsAt t (limbs.toNat + 4 * (wireLimbs raw).length) (wireLimbs raw) ∧
      Loaded t msg pk raw ∧ MemEqOutside (frameRange ++ loadRanges) s t := by
  obtain ⟨u, hsu, huPc, huSp, hu0, hu11, hu12, hu13, hu20, huCount, huRet, huFrame⟩ :=
    VerifyDecodeFrame.enter s hpc hsp
  have huLoaded := h.of_frame huFrame (by decide) (by decide) (by decide)
  obtain ⟨v, huv, hvPc, hvLoad, hvFrame, hvWords, _⟩ :=
    fullWords u huPc ⟨hu0, hu12, hu11, hu20, hu13, huSp⟩
  have hvLoaded := huLoaded.of_frame hvFrame (by decide) (by decide) (by decide)
  obtain ⟨t, hvt, htPc, htSp, ht8, ht9, ht18, ht19, ht21, ht22, ht20, htMem⟩ :=
    finish v msg pk raw hvPc hvLoad.sp hvLoaded
  have htFrame := update_frame v t 43 (by decide) _ htMem
  have hf := hvFrame.trans htFrame
  have hWord (j : Nat) (hj : j < 44) : t.getWord32 (wordAddr j) = wireWord raw j := by
    by_cases h43 : j = 43
    · subst j
      exact word32_same v t _ _ htMem
    · have h43' : j < 43 := by omega
      have hne : wordAddr j ≠ wordAddr 43 := by
        intro he
        have hn := congrArg BitVec.toNat he
        rw [wordAddr_nat j hj, wordAddr_nat 43 (by decide)] at hn
        omega
      rw [word32_other v t _ _ htMem _ (wordAddr_aligned _ hj) (by decide) hne,
        hvWords j h43']
      exact fullWord u msg pk raw huLoaded j h43'
  have htCount : t.getWord32 count = 44#32 := by
    have hm := hf (alignToDword count) (by decide)
    unfold MachineState.getWord32 at huCount ⊢
    rw [hm, huCount]
  refine ⟨t, (hsu.trans huv).trans hvt, htPc, htSp, ht8, ht9, ht18, ht19, ht21, ht22,
    ht20.trans hvLoad.lowMask, htCount,
    (hf _ (by decide)).trans huRet, ?_, hvLoaded.of_frame htFrame (by decide) (by decide) (by decide),
    huFrame.append hf⟩
  intro i
  have hi : i.val < 44 := (wireLimbs_length raw) ▸ i.isLt
  rw [limb_get raw i]
  have he : limbAddr (limbs.toNat + 4 * (wireLimbs raw).length) i.val = wordAddr (43 - i.val) := by
    unfold limbAddr wordAddr
    have hlen : limbs.toNat + 4 * (wireLimbs raw).length = limbs.toNat + 176 := by
      rw [wireLimbs_length]
    rw [hlen]
    change BitVec.ofNat 64 (limbs.toNat + 176 - 4 * (i.val + 1)) =
      BitVec.ofNat 64 limbs.toNat + BitVec.ofNat 64 (4 * (43 - i.val))
    rw [bv_ofNat_add]
    congr 1
    omega
  rw [he]
  exact hWord _ (by omega)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeLoadTop
