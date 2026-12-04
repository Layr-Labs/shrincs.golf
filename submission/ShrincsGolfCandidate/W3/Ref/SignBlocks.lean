import ShrincsGolfCandidate.W3.Prog.Sign
import ShrincsGolfCandidate.W3.Ref.KeygenBlocks
import ShrincsGolfCandidate.W3.Spec.Cpors
import ShrincsGolfCandidate.W3.Spec.WotsC

/-!
# Wave 3 (`B2`, `S = 3,939 B`) Sign Symbolic Blocks and Query Bridge Lemmas (`SignBlocks`)

Pre-compiled `shrincs_block` straight-line execution certificates for `W3.Prog.Sign.signImage`
plus `queryOfWords` bridge lemmas for the 6 Sign-specific domain-separated hash queries
(`qR`, `qHmsg`, `qDigestC`, `qPrf2Cp`, `qCpChain`, `qCpNode`).
-/

namespace ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### `queryOfWords` bridge lemmas -/

theorem queryOfWords_qR (sk : SecretKey) (msg : Message) :
    queryOfWords 1
      [ 1#64,
        sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
        msg.extractLsb' 0 64, msg.extractLsb' 64 64, msg.extractLsb' 128 64, msg.extractLsb' 192 64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64 ] = qR sk msg := by
  unfold qR
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, TAG_R, BitVec.toNat_ofNat,
    toNat_bytes32 sk, toNat_bytes32 msg, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

private theorem bv_getLsbD_ge {n : Nat} (x : BitVec n) {i : Nat} (h : n ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem toNat_shift32_or (lo32 hi32 : BitVec 32) :
    ((lo32.zeroExtend 64) ||| ((hi32.zeroExtend 64) <<< 32) : Word).toNat =
      lo32.toNat + 2 ^ 32 * hi32.toNat := by
  have hbv : (lo32.zeroExtend 64) ||| ((hi32.zeroExtend 64) <<< 32) =
      BitVec.cast (by decide) (leCat lo32 hi32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, getLsbD_leCat]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · have hlo : lo32.getLsbD i = false := bv_getLsbD_ge lo32 (by omega)
      simp [h32, hi, hlo, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  rw [hbv, BitVec.toNat_cast, toNat_leCat]

private theorem toNat_msg_split32 (msg : Message) :
    msg.toNat =
      (msg.extractLsb' 0 32).toNat +
      2 ^ 32 * ((msg.extractLsb' 32 32).toNat +
      2 ^ 32 * ((msg.extractLsb' 64 32).toNat +
      2 ^ 32 * ((msg.extractLsb' 96 32).toNat +
      2 ^ 32 * ((msg.extractLsb' 128 32).toNat +
      2 ^ 32 * ((msg.extractLsb' 160 32).toNat +
      2 ^ 32 * ((msg.extractLsb' 192 32).toNat +
      2 ^ 32 * (msg.extractLsb' 224 32).toNat)))))) := by
  have h64 : ∀ (s : Nat),
      (msg.extractLsb' s 64).toNat =
        (msg.extractLsb' s 32).toNat + 2 ^ 32 * (msg.extractLsb' (s + 32) 32).toNat := by
    intro s
    have hbv : msg.extractLsb' s 64 =
        BitVec.cast (by decide) (leCat (msg.extractLsb' s 32) (msg.extractLsb' (s + 32) 32)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      split_ifs with h
      · simp [h]
      · simp [show i - 32 < 32 by omega, show s + 32 + (i - 32) = s + i by omega]
    rw [hbv, BitVec.toNat_cast, toNat_leCat]
  rw [toNat_bytes32 msg, h64 0, h64 64, h64 128, h64 192]
  ring

private theorem word_hi32_lo32_cat (wLo wHi : Word) :
    ((wLo >>> 32) ||| (wHi <<< 32) : Word).toNat =
      (wLo.extractLsb' 32 32).toNat + 2 ^ 32 * (wHi.extractLsb' 0 32).toNat := by
  have hbv : (wLo >>> 32) ||| (wHi <<< 32) =
      ((wLo.extractLsb' 32 32).zeroExtend 64) ||| (((wHi.extractLsb' 0 32).zeroExtend 64) <<< 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h32 : i < 32
    · simp [h32, hi, show 32 + i < 64 by omega]
    · have hlo : wLo.getLsbD (32 + i) = false := bv_getLsbD_ge wLo (by omega)
      simp [h32, hi, hlo, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  rw [hbv, toNat_shift32_or]

private theorem word_ushr32_toNat (w : Word) :
    (w >>> 32 : Word).toNat = (w.extractLsb' 32 32).toNat := by
  have hbv : w >>> 32 = (w.extractLsb' 32 32).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h32 : i < 32
    · simp [h32, hi, show 32 + i < 64 by omega]
    · have hlo : w.getLsbD (32 + i) = false := bv_getLsbD_ge w (by omega)
      simp [h32, hi, hlo]
  rw [hbv, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (w.extractLsb' 32 32).isLt (by decide))]

theorem queryOfWords_qHmsg (rlo : Bytes 16) (rhc : Bytes 4) (msg : Message) :
    let m0 := msg.extractLsb' 0 64
    let m1 := msg.extractLsb' 64 64
    let m2 := msg.extractLsb' 128 64
    let m3 := msg.extractLsb' 192 64
    queryOfWords 0
      [ 2#64, lo64 rlo, hi64 rlo,
        (rhc.zeroExtend 64) ||| (m0 <<< 32),
        (m0 >>> 32) ||| (m1 <<< 32),
        (m1 >>> 32) ||| (m2 <<< 32),
        (m2 >>> 32) ||| (m3 <<< 32),
        m3 >>> 32 ] = qHmsg rlo rhc msg := by
  intro m0 m1 m2 m3
  have hex : ∀ (s a b : Nat), a + b ≤ 64 →
      (msg.extractLsb' s 64).extractLsb' a b = msg.extractLsb' (s + a) b := by
    intro s a b hab
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show a + i < 64 by omega, show s + (a + i) = s + a + i by omega]
  have hw3 : ((rhc.zeroExtend 64) ||| (m0 <<< 32) : Word).toNat =
      rhc.toNat + 2 ^ 32 * (msg.extractLsb' 0 32).toNat := by
    have hbv : (rhc.zeroExtend 64) ||| (m0 <<< 32) =
        (rhc.zeroExtend 64) ||| (((m0.extractLsb' 0 32).zeroExtend 64) <<< 32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h32 : i < 32
      · simp [h32, hi]
      · simp [h32, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
    rw [hbv, toNat_shift32_or, hex 0 0 32 (by omega)]
  have hw4 := word_hi32_lo32_cat m0 m1
  have hw5 := word_hi32_lo32_cat m1 m2
  have hw6 := word_hi32_lo32_cat m2 m3
  have hw7 := word_ushr32_toNat m3
  rw [hex 0 32 32 (by omega), hex 64 0 32 (by omega)] at hw4
  rw [hex 64 32 32 (by omega), hex 128 0 32 (by omega)] at hw5
  rw [hex 128 32 32 (by omega), hex 192 0 32 (by omega)] at hw6
  rw [hex 192 32 32 (by omega)] at hw7
  unfold qHmsg
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, TAG_HMSG, BitVec.toNat_ofNat,
    toNat_bytes16 rlo, hw3, hw4, hw5, hw6, hw7, toNat_msg_split32 msg,
    Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qDigestC (layer : Byte) (treeIdx : BitVec 48) (leafIdx : BitVec 16)
    (msgRoot : Bytes 16) (wotsCtr : Bytes 3) :
    queryOfWords 0
      [ hdrW0 TAG_DIGESTC layer treeIdx, hdrW1 leafIdx 0 0 0,
        lo64 msgRoot, hi64 msgRoot, wotsCtr.zeroExtend 64, 0#64, 0#64, 0#64 ] =
      qDigestC layer treeIdx leafIdx msgRoot wotsCtr := by
  have hw4 : (wotsCtr.zeroExtend 64 : Word).toNat = wotsCtr.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans wotsCtr.isLt (by decide))]
  unfold qDigestC
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes16 msgRoot, hw4, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qPrf2Cp (pos : BitVec 48) (pairIdx : BitVec 16) (sk : SecretKey) :
    queryOfWords 0
      [ hdrW0 TAG_PRF2_CP 0 pos, hdrW1 pairIdx 0 0 0,
        sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
        0#64, 0#64 ] =
      qPrf2Cp pos pairIdx sk := by
  unfold qPrf2Cp
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes32 sk, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qCpChain (pos : BitVec 48) (leafLo leafHi step : BitVec 16) (x : Bytes 16) :
    queryOfWords 0
      [ hdrW0 TAG_CP_CHAIN 0 pos, hdrW1 leafLo leafHi step 0,
        lo64 x, hi64 x, 0#64, 0#64, 0#64, 0#64 ] =
      qCpChain pos leafLo leafHi step x := by
  unfold qCpChain
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes16 x, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qCpNode (pos : BitVec 48) (height nodeIdx : BitVec 16)
    (left right : Bytes 16) :
    queryOfWords 0
      [ hdrW0 TAG_CP_NODE 0 pos, hdrW1 height nodeIdx 0 0,
        lo64 left, hi64 left, lo64 right, hi64 right, 0#64, 0#64 ] =
      qCpNode pos height nodeIdx left right := by
  unfold qCpNode
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes16 left, toNat_bytes16 right, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

/-! ### `signImage` helper predicates, `CodeAt` slices, and `stGpS11` -/

def MsgLoaded (msg : Message) (s : MachineState) : Prop :=
  s.getMem 0x00#64 = msg.extractLsb' 0 64 ∧
  s.getMem 0x08#64 = msg.extractLsb' 64 64 ∧
  s.getMem 0x10#64 = msg.extractLsb' 128 64 ∧
  s.getMem 0x18#64 = msg.extractLsb' 192 64

def posW0Base (pos : BitVec 43) : Word :=
  (pos.zeroExtend 64) <<< 16

theorem posW0Base_or_tag (pos : BitVec 43) (tag : Byte) :
    posW0Base pos ||| tag.zeroExtend 64 = hdrW0 tag 0 (pos48 pos) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [posW0Base, hdrW0, pos48, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, getLsbD_leCat]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    simp [h8, h16, hi]
  · have htag0 : tag.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le tag.isLt (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ i)))
    by_cases h16 : i < 16
    · simp [h8, h16, hi, htag0, show i - 8 < 8 by omega]
    · have hge8 : ¬ (i - 8 < 8) := by omega
      simp [h8, h16, hge8, hi, htag0, show i - 16 < 64 by omega, show i - 8 - 8 = i - 16 by omega,
        show i - 16 < 48 by omega]

theorem fetch_sign {s : MachineState} {i : Nat} {ins : Instruction}
    (hpc : s.pc = pcAt i)
    (hfetch : fetch signImage (initialMachine.setPC (pcAt i)) = some ins) :
    fetch signImage s = some ins := by
  unfold fetch at hfetch ⊢
  rw [hpc]; exact hfetch

private theorem codeAt_sign_self : CodeAt signImage PC_BASE signImage.code := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [signImage, signCode_length, TOTAL_SIGN_INSNS, PC_BASE]; decide
  · simp [PC_BASE]

theorem codeAt_sign_memcpyWords : CodeAt signImage (pcAt IDX_procMemcpyWords) procMemcpyWords := by
  have h := codeAt_slice (image := signImage) (base := PC_BASE)
    (pre := mainCode) (mid := memcpyWordsBlock)
    (post := cporsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode)
    (by simpa [signImage, signCode, List.append_assoc] using codeAt_sign_self)
  simpa [mainCode_length, LEN_mainCode, pcAt, IDX_procMemcpyWords] using h

def stGpS11 : SymState :=
  { (SymState.init) with
    regs := ((SymState.init).regs.set gp (E.c (BitVec.ofNat 64 SCRATCH_BASE))).set
      s11 (E.c (BitVec.ofNat 64 SIGN_SCRATCH_BASE)) }

theorem stGpS11_toState_eq (s : MachineState) (pc : Word)
    (hpc : s.pc = pc)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    stGpS11.toState s pc = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hgp.symm | exact hs11.symm | rfl
  · exact hpc.symm

/-! ### Symbolic straight-line blocks (`shrincs_block`) on `signImage` -/

-- 1. Main: entry, qR, H_msg setup, cporsGrind, sort, octCheck, cporsOk, cporsTree call, octEmit, octPad
shrincs_block blkSignEntry :=
  pathRun cfgNA signImage (pcAt 31) 40 (pcAt 0) stEntry

shrincs_block blkSignPostR :=
  pathRun cfgNA signImage (pcAt IDX_cporsLoop) 50 (pcAt 32) stGpS11

shrincs_block blkSignCpPreHash :=
  pathRun cfgNA signImage (pcAt 80) 15 (pcAt 73) stGpS11

shrincs_block blkSignCpPow :=
  pathRun cfgNA signImage (pcAt 83) 10 (pcAt 81) stGpS11

shrincs_block blkSignCpUnpackInit :=
  pathRun cfgNA signImage (pcAt IDX_cpUnpackWord) 10 (pcAt 84) stGpS11

shrincs_block blkSignCpUnpackWord :=
  pathRun cfgNA signImage (pcAt 102) 25 (pcAt IDX_cpUnpackWord) stGpS11

shrincs_block blkSignSortInit :=
  pathRun cfgNA signImage (pcAt IDX_sortOuter) 10 (pcAt 103) stGpS11

shrincs_block blkSignSortOuterBody :=
  pathRun cfgNA signImage (pcAt IDX_sortInner) 10 (pcAt 107) stGpS11

shrincs_block blkSignSortInnerLoad :=
  pathRun cfgNA signImage (pcAt 111) 10 (pcAt 110) stGpS11

shrincs_block blkSignSortInnerShift :=
  pathRun cfgNA signImage (pcAt IDX_sortInner) 10 (pcAt 112) stGpS11

shrincs_block blkSignSortPlace :=
  pathRun cfgNA signImage (pcAt IDX_sortOuter) 10 (pcAt IDX_sortPlace) stGpS11

shrincs_block blkSignOctInit :=
  pathRun cfgNA signImage (pcAt IDX_octCheckLoop) 10 (pcAt IDX_sortDone) stGpS11

shrincs_block blkSignOctLoad :=
  pathRun cfgNA signImage (pcAt 126) 10 (pcAt 122) stGpS11

shrincs_block blkSignOctStep :=
  pathRun cfgNA signImage (pcAt IDX_octCheckLoop) 35 (pcAt 127) stGpS11

shrincs_block blkSignOctDone :=
  pathRun cfgNA signImage (pcAt 154) 10 (pcAt IDX_octCheckDone) stGpS11

shrincs_block blkSignCpNext :=
  pathRun cfgNA signImage (pcAt IDX_cporsLoop) 10 (pcAt IDX_cpNext) stGpS11

shrincs_block blkSignCporsOk :=
  pathRun cfgNA signImage (pcAt IDX_octCntZero) 30 (pcAt IDX_cporsOk) stGpS11

shrincs_block blkSignOctCntZero :=
  pathRun cfgNA signImage (pcAt 180) 10 (pcAt IDX_octCntZero) stGpS11

shrincs_block blkSignCallCpTree :=
  pathRun cfgNA signImage (pcAt IDX_procCporsTree) 10 (pcAt 181) stGpS11

shrincs_block blkSignPostCpTree :=
  pathRun cfgNA signImage (pcAt IDX_octEmitLvl) 15 (pcAt 184) stGpS11

shrincs_block blkSignOctEmitPre :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyWords) 15 (pcAt 191) stGpS11

shrincs_block blkSignOctEmitPost :=
  pathRun cfgNA signImage (pcAt IDX_octEmitLvl) 10 (pcAt 199) stGpS11

shrincs_block blkSignOctPadInit :=
  pathRun cfgNA signImage (pcAt IDX_octPadLoop) 10 (pcAt IDX_octPadStart) stGpS11

shrincs_block blkSignOctPadStep :=
  pathRun cfgNA signImage (pcAt IDX_octPadLoop) 10 (pcAt 205) stGpS11

shrincs_block blkSignHtInit :=
  pathRun cfgNA signImage (pcAt IDX_htLoop) 10 (pcAt IDX_octPadDone) stGpS11

-- 2. Main: HT loop & halts (all 8B-aligned procMemcpyWords + 3-word tail pack!)
shrincs_block blkSignHtPreGrind :=
  pathRun cfgNA signImage (pcAt IDX_procWotsGrind) 20 (pcAt IDX_htHpOk) stGpS11

shrincs_block blkSignHtCallXmss :=
  pathRun cfgNA signImage (pcAt IDX_procXmssTreeSign) 15 (pcAt 230) stGpS11

shrincs_block blkSignHtCopyWots :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyWords) 15 (pcAt 237) stGpS11

shrincs_block blkSignHtCopyAuth :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyWords) 15 (pcAt 243) stGpS11

shrincs_block blkSignHtNext :=
  pathRun cfgNA signImage (pcAt IDX_htLoop) 10 (pcAt 248) stGpS11

shrincs_block blkSignHaltOk :=
  pathRun cfgNA signImage (pcAt 272) 30 (pcAt IDX_htDone) stGpS11

shrincs_block blkSignHaltFail :=
  pathRun cfgNA signImage (pcAt 275) 10 (pcAt IDX_haltFail) stGpS11

-- 3. procCporsTree & procCporsChain2
shrincs_block blkCpBasePrf :=
  pathRun cfgNA signImage (pcAt 307) 30 (pcAt 285) stGpS11

shrincs_block blkCpBaseCall0 :=
  pathRun cfgNA signImage (pcAt IDX_procCporsChain2) 15 (pcAt 308) stGpS11

shrincs_block blkCpBaseCall1 :=
  pathRun cfgNA signImage (pcAt IDX_procCporsChain2) 15 (pcAt 316) stGpS11

shrincs_block blkCpBaseHarvPrep :=
  pathRun cfgNA signImage (pcAt 331) 15 (pcAt 325) stGpS11

shrincs_block blkCpBasePickR :=
  pathRun cfgNA signImage (pcAt IDX_cpBaseHash) 10 (pcAt 332) stGpS11

shrincs_block blkCpBasePickL :=
  pathRun cfgNA signImage (pcAt IDX_cpBaseHash) 10 (pcAt IDX_cpBasePickLeft) stGpS11

shrincs_block blkCpBasePreHash :=
  pathRun cfgNA signImage (pcAt 357) 30 (pcAt IDX_cpBaseHash) stGpS11

shrincs_block blkCpBasePostHash :=
  pathRun cfgNA signImage (pcAt 365) 15 (pcAt 358) stGpS11

shrincs_block blkCpRecEnter :=
  pathRun cfgNA signImage (pcAt IDX_procCporsTree) 15 (pcAt IDX_cpTreeRec) stGpS11

shrincs_block blkCpRecMid :=
  pathRun cfgNA signImage (pcAt IDX_procCporsTree) 15 (pcAt 375) stGpS11

shrincs_block blkCpRecHarvPrep :=
  pathRun cfgNA signImage (pcAt 394) 15 (pcAt 384) stGpS11

shrincs_block blkCpRecPickR :=
  pathRun cfgNA signImage (pcAt IDX_cpRecHash) 10 (pcAt 395) stGpS11

shrincs_block blkCpRecPickL :=
  pathRun cfgNA signImage (pcAt IDX_cpRecHash) 10 (pcAt IDX_cpRecPickLeft) stGpS11

shrincs_block blkCpRecPreHash :=
  pathRun cfgNA signImage (pcAt 422) 30 (pcAt IDX_cpRecHash) stGpS11

shrincs_block blkCpRecPostHash :=
  pathRun cfgNA signImage (pcAt 431) 15 (pcAt 423) stGpS11

shrincs_block blkCpCh2Setup :=
  pathRun cfgNA signImage (pcAt 445) 20 (pcAt IDX_procCporsChain2) stGpS11

shrincs_block blkCpCh2ChkIdx :=
  pathRun cfgNA signImage (pcAt 450) 10 (pcAt 446) stGpS11

shrincs_block blkCpCh2Match :=
  pathRun cfgNA signImage (pcAt 457) 15 (pcAt 451) stGpS11

shrincs_block blkCpCh2Harv0 :=
  pathRun cfgNA signImage (pcAt IDX_cp2Step0) 10 (pcAt 458) stGpS11

shrincs_block blkCpCh2Step0Pre :=
  pathRun cfgNA signImage (pcAt 465) 10 (pcAt IDX_cp2Step0) stGpS11

shrincs_block blkCpCh2Step0Post :=
  pathRun cfgNA signImage (pcAt 471) 10 (pcAt 466) stGpS11

shrincs_block blkCpCh2Harv1 :=
  pathRun cfgNA signImage (pcAt IDX_cp2Step1) 10 (pcAt 472) stGpS11

shrincs_block blkCpCh2Step1Pre :=
  pathRun cfgNA signImage (pcAt 482) 15 (pcAt IDX_cp2Step1) stGpS11

shrincs_block blkCpCh2Step1Post :=
  pathRun cfgNA signImage (pcAt 486) 10 (pcAt 483) stGpS11

-- 4. procWotsGrind (exact +100 index shift vs Wave 2!)
shrincs_block blkGrindSetup :=
  pathRun cfgNA signImage (pcAt IDX_grindLoop) 20 (pcAt IDX_procWotsGrind) stGpS11

shrincs_block blkGrindPreHash :=
  pathRun cfgNA signImage (pcAt 506) 10 (pcAt 501) stGpS11

shrincs_block blkGrindChk0 :=
  pathRun cfgNA signImage (pcAt 510) 10 (pcAt 507) stGpS11

shrincs_block blkGrindChk1 :=
  pathRun cfgNA signImage (pcAt 512) 10 (pcAt 511) stGpS11

shrincs_block blkGrindUnpackInit :=
  pathRun cfgNA signImage (pcAt IDX_grindUnpack0) 10 (pcAt 513) stGpS11

shrincs_block blkGrindUnpack0Body :=
  pathRun cfgNA signImage (pcAt 522) 10 (pcAt IDX_grindUnpack0) stGpS11

shrincs_block blkGrindUnpack1Body :=
  pathRun cfgNA signImage (pcAt 530) 10 (pcAt IDX_grindUnpack1) stGpS11

shrincs_block blkGrindNext :=
  pathRun cfgNA signImage (pcAt IDX_grindLoop) 10 (pcAt IDX_grindNext) stGpS11

shrincs_block blkGrindOk :=
  pathRun cfgNA signImage (pcAt 537) 10 (pcAt IDX_grindOk) stGpS11

shrincs_block blkGrindFail :=
  pathRun cfgNA signImage (pcAt 539) 10 (pcAt IDX_grindFail) stGpS11

-- 5. procXmssTreeSign (exact +100 index shift vs Wave 2!)
shrincs_block blkXmssSEnter :=
  pathRun cfgNA signImage (pcAt IDX_procXmssTreeSign) 15 (pcAt IDX_xmssRec) stGpS11

shrincs_block blkXmssSMid :=
  pathRun cfgNA signImage (pcAt IDX_procXmssTreeSign) 15 (pcAt 550) stGpS11

shrincs_block blkXmssSChk :=
  pathRun cfgNA signImage (pcAt 560) 10 (pcAt 557) stGpS11

shrincs_block blkXmssSDir :=
  pathRun cfgNA signImage (pcAt 566) 10 (pcAt 561) stGpS11

shrincs_block blkXmssSPickR :=
  pathRun cfgNA signImage (pcAt IDX_xmssRecHash) 10 (pcAt 567) stGpS11

shrincs_block blkXmssSPickL :=
  pathRun cfgNA signImage (pcAt IDX_xmssRecHash) 10 (pcAt IDX_xmssPickLeft) stGpS11

shrincs_block blkXmssSPreHash :=
  pathRun cfgNA signImage (pcAt 592) 25 (pcAt IDX_xmssRecHash) stGpS11

shrincs_block blkXmssSPostHash :=
  pathRun cfgNA signImage (pcAt 599) 15 (pcAt 593) stGpS11

-- 6. procWotsLeafSign (exact +100 index shift vs Wave 2!)
shrincs_block blkLeafSEnter :=
  pathRun cfgNA signImage (pcAt 608) 15 (pcAt IDX_procWotsLeafSign) stGpS11

shrincs_block blkLeafSHarvInit :=
  pathRun cfgNA signImage (pcAt IDX_leafPairLoop) 10 (pcAt IDX_leafHarvStore) stGpS11

shrincs_block blkLeafSPairPreHash :=
  pathRun cfgNA signImage (pcAt 633) 25 (pcAt 614) stGpS11

shrincs_block blkLeafSPairMid0 :=
  pathRun cfgNA signImage (pcAt IDX_procWotsChainSign) 15 (pcAt 634) stGpS11

shrincs_block blkLeafSPairMid1 :=
  pathRun cfgNA signImage (pcAt IDX_procWotsChainSign) 15 (pcAt 643) stGpS11

shrincs_block blkLeafSPairEnd :=
  pathRun cfgNA signImage (pcAt IDX_leafPairLoop) 15 (pcAt 653) stGpS11

shrincs_block blkLeafSPkSetup :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyWords) 15 (pcAt IDX_leafPairDone) stGpS11

shrincs_block blkLeafSPkTail :=
  pathRun cfgNA signImage (pcAt 676) 20 (pcAt 666) stGpS11

shrincs_block blkLeafSPkPostHash :=
  pathRun cfgNA signImage (pcAt 684) 15 (pcAt 677) stGpS11

-- 7. procWotsChainSign (exact +100 index shift vs Wave 2!)
shrincs_block blkChainSSetup :=
  pathRun cfgNA signImage (pcAt 699) 25 (pcAt IDX_procWotsChainSign) stGpS11

shrincs_block blkChainSLoadDig :=
  pathRun cfgNA signImage (pcAt IDX_chainStart) 10 (pcAt 700) stGpS11

shrincs_block blkChainSStart :=
  pathRun cfgNA signImage (pcAt IDX_chainLoop) 10 (pcAt IDX_chainStart) stGpS11

shrincs_block blkChainSHarv :=
  pathRun cfgNA signImage (pcAt IDX_chainSkipHarv) 10 (pcAt 705) stGpS11

shrincs_block blkChainSPreHash :=
  pathRun cfgNA signImage (pcAt 717) 15 (pcAt 710) stGpS11

shrincs_block blkChainSPostHash :=
  pathRun cfgNA signImage (pcAt IDX_chainLoop) 15 (pcAt 718) stGpS11

shrincs_block blkChainSExit :=
  pathRun cfgNA signImage (pcAt 726) 10 (pcAt IDX_chainDone) stGpS11

end ShrincsGolfCandidate.W3.Ref.SignBlocks
