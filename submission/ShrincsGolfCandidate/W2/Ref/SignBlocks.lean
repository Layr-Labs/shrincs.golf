import ShrincsGolfCandidate.W2.Prog.Sign
import ShrincsGolfCandidate.W2.Ref.KeygenBlocks
import ShrincsGolfCandidate.W2.Spec.Fors
import ShrincsGolfCandidate.W2.Spec.WotsC

/-!
# Wave 2 Sign Symbolic Blocks and Query Bridge Lemmas (`SignBlocks`)

Pre-compiled `shrincs_block` straight-line execution certificates for `W2.Prog.Sign.signImage`
plus `queryOfWords` bridge lemmas for the 7 Sign-specific domain-separated hash queries
(`qR`, `qHmsg`, `qDigestC`, `qPrf2Fors`, `qForsLeaf`, `qForsNode`, `qForsRoots`).
-/

namespace ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### Additional `toNat` & `queryOfWords` bridge lemmas -/

theorem toNat_bytes20 (x : Bytes 20) :
    x.toNat = (x.extractLsb' 0 64).toNat + 2 ^ 64 * ((x.extractLsb' 64 64).toNat +
      2 ^ 64 * (x.extractLsb' 128 32).toNat) := by
  have h01 : x = BitVec.cast (by decide) (leCat (x.extractLsb' 0 64)
      (leCat (x.extractLsb' 64 64) (x.extractLsb' 128 32))) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
    by_cases h1 : i < 64
    · simp [h1]
    · by_cases h2 : i - 64 < 64
      · simp [h1, h2, show 64 + (i - 64) = i by omega]
      · simp [h1, h2, show i - 64 - 64 < 32 by omega, show 128 + (i - 64 - 64) = i by omega]
  have hnat := congrArg BitVec.toNat h01
  simpa only [BitVec.toNat_cast, toNat_leCat] using hnat

theorem toNat_wordsToNat_leCatVec8 (roots : Fin 8 → Bytes 16) :
    wordsToNat ((List.finRange 8).flatMap fun i => [lo64 (roots i), hi64 (roots i)]) =
      (leCatVec roots).toNat := by
  have hgen : ∀ (k : Nat) (f : Fin k → Bytes 16),
      wordsToNat ((List.finRange k).flatMap fun i => [lo64 (f i), hi64 (f i)]) =
        (leCatVec f).toNat := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, wordsToNat_append]
      simp only [wordsToNat, List.length_cons, List.length_nil, leCatVec, BitVec.toNat_cast, toNat_leCat]
      have hsub := ih (fun i : Fin k => f i.succ)
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [hsub, h0, toNat_bytes16 (f 0)]
      ring
  exact hgen 8 roots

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

/-- Signer's precomputed `H_msg` word-1 base: `R[0,38) << 26`. -/
def rBase (r : Bytes 17) : BitVec 64 := (r.extractLsb' 0 38).zeroExtend 64 <<< 26

theorem rc_w1 (ctr : Nat) (hc : ctr < 2 ^ 26) (r : Bytes 17) :
    rBase r ||| BitVec.ofNat 64 ctr = (rcEncode (BitVec.ofNat 32 ctr) r).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rBase, rcEncode, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
    BitVec.getLsbD_ofNat]
  by_cases h26 : i < 26
  · simp [h26, hi, show i < 160 by omega, show i < 32 by omega]
  · have hz : ctr.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h26, hi, hz, show i < 160 by omega, show i - 26 < 38 by omega, show i - 26 < 134 by omega]
    omega

theorem rc_w2 (c : Bytes 4) (r : Bytes 17) :
    r.extractLsb' 38 64 = (rcEncode c r).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [rcEncode, BitVec.getLsbD_extractLsb', getLsbD_leCat, hi, show ¬ 64 + i < 26 by omega,
    show 64 + i - 26 < 134 by omega, show 38 + i = 64 + i - 26 by omega]

theorem rc_w3 (c : Bytes 4) (r : Bytes 17) :
    ((r.extractLsb' 102 32).zeroExtend 64 : BitVec 64).toNat = ((rcEncode c r).extractLsb' 128 32).toNat := by
  have : r.extractLsb' 102 32 = (rcEncode c r).extractLsb' 128 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [rcEncode, BitVec.getLsbD_extractLsb', getLsbD_leCat, hi, show ¬ 128 + i < 26 by omega,
      show 128 + i - 26 < 134 by omega, show 102 + i = 128 + i - 26 by omega]
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, this,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem queryOfWords_qHmsg (ctr : Nat) (hc : ctr < 2 ^ 26) (msg : Message) (r : Bytes 17)
    (hr : r.toNat < 2 ^ 134) :
    queryOfWords 0
      [ 2#64, rBase r ||| BitVec.ofNat 64 ctr, r.extractLsb' 38 64, (r.extractLsb' 102 32).zeroExtend 64,
        msg.extractLsb' 0 64, msg.extractLsb' 64 64, msg.extractLsb' 128 64, msg.extractLsb' 192 64 ] =
      qHmsg (BitVec.ofNat 32 ctr) msg r := by
  have hc32 : (BitVec.ofNat 32 ctr).toNat < 2 ^ 26 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc
  rw [qHmsg_eq_wire msg hc32 hr]
  refine queryOfWords_eq _ _ rfl ?_
  have h3 := rc_w3 (BitVec.ofNat 32 ctr) r
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, TAG_HMSG, BitVec.toNat_ofNat,
    rc_w1 ctr hc r, rc_w2 (BitVec.ofNat 32 ctr) r, h3, toNat_bytes32 msg,
    toNat_bytes20 (rcEncode (BitVec.ofNat 32 ctr) r), Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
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

theorem queryOfWords_qPrf2Fors (pos : BitVec 48) (forsTree pairIdx : BitVec 16) (sk : SecretKey) :
    queryOfWords 0
      [ hdrW0 TAG_PRF2_FORS 0 pos, hdrW1 forsTree pairIdx 0 0,
        sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
        0#64, 0#64 ] =
      qPrf2Fors pos forsTree pairIdx sk := by
  unfold qPrf2Fors
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes32 sk, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qForsLeaf (pos : BitVec 48) (forsTree leafIdx : BitVec 16) (skVal : Bytes 16) :
    queryOfWords 0
      [ hdrW0 TAG_FORS_LEAF 0 pos, hdrW1 forsTree leafIdx 0 0,
        lo64 skVal, hi64 skVal, 0#64, 0#64, 0#64, 0#64 ] =
      qForsLeaf pos forsTree leafIdx skVal := by
  unfold qForsLeaf
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes16 skVal, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qForsNode (pos : BitVec 48) (forsTree height nodeIdx : BitVec 16)
    (left right : Bytes 16) :
    queryOfWords 0
      [ hdrW0 TAG_FORS_NODE 0 pos, hdrW1 forsTree height nodeIdx 0,
        lo64 left, hi64 left, lo64 right, hi64 right, 0#64, 0#64 ] =
      qForsNode pos forsTree height nodeIdx left right := by
  unfold qForsNode
  refine queryOfWords_eq _ _ rfl ?_
  simp only [wordsToNat, BitVec.toNat_cast, toNat_leCat, toNat_addrHdr,
    toNat_bytes16 left, toNat_bytes16 right, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qForsRoots (pos : BitVec 48) (roots : Fin 8 → Bytes 16) :
    queryOfWords 2
      ([ hdrW0 TAG_FORS_ROOTS 0 pos, hdrW1 0 0 0 0 ] ++
       ((List.finRange 8).flatMap fun i => [lo64 (roots i), hi64 (roots i)]) ++
       List.replicate 6 0#64) =
      qForsRoots pos roots := by
  unfold qForsRoots
  refine queryOfWords_eq _ _ (by simp [List.length_flatMap]) ?_
  rw [wordsToNat_append, wordsToNat_append, wordsToNat_zeros, Nat.mul_zero, Nat.add_zero,
    toNat_wordsToNat_leCatVec8]
  simp only [wordsToNat, List.length_cons, List.length_nil,
    BitVec.toNat_cast, toNat_leCat, toNat_addrHdr, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.mul_zero, Nat.add_zero]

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

theorem codeAt_sign_memcpyBytes : CodeAt signImage (pcAt IDX_procMemcpyBytes) procMemcpyBytes := by
  have h := codeAt_slice (image := signImage) (base := PC_BASE)
    (pre := mainCode) (mid := memcpyBytesBlock)
    (post := memcpyWordsBlock ++ forsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode ++ copySkCode)
    (by simpa [signImage, signCode, List.append_assoc] using codeAt_sign_self)
  simpa [mainCode_length, LEN_mainCode, pcAt, IDX_procMemcpyBytes] using h

theorem codeAt_sign_memcpyWords : CodeAt signImage (pcAt IDX_procMemcpyWords) procMemcpyWords := by
  have h := codeAt_slice (image := signImage) (base := PC_BASE)
    (pre := mainCode ++ memcpyBytesBlock) (mid := memcpyWordsBlock)
    (post := forsTreeCode ++ wotsGrindCode ++ xmssTreeSignCode ++ wotsLeafSignCode ++ wotsChainSignCode ++ copySkCode)
    (by simpa [signImage, signCode, List.append_assoc] using codeAt_sign_self)
  simpa [List.length_append, mainCode_length, memcpyBytesBlock_length, LEN_mainCode,
    LEN_memcpyBytesBlock, pcAt, IDX_procMemcpyWords] using h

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

/-- The unused tail of the first qR input comes from fresh zeroed memory. -/
def SignEntryZero (s : MachineState) : Prop :=
  ∀ i < 7, s.getMem (BitVec.ofNat 64 (0x2048 + 8 * i)) = 0#64

/-- Sign has its own entry state; it does not inherit keygen's a1 assumption. -/
def stSignEntry : SymState :=
  { SymState.init with
    regs := SymState.init.regs.set sp (.c (BitVec.ofNat 64 MEMORY_BYTES))
    mem := [
      (⟨none, 0x2048#64⟩, .c 0#64),
      (⟨none, 0x2050#64⟩, .c 0#64),
      (⟨none, 0x2058#64⟩, .c 0#64),
      (⟨none, 0x2060#64⟩, .c 0#64),
      (⟨none, 0x2068#64⟩, .c 0#64),
      (⟨none, 0x2070#64⟩, .c 0#64),
      (⟨none, 0x2078#64⟩, .c 0#64) ] }

theorem stSignEntry_toState_eq (s : MachineState) (pc : Word)
    (hpc : s.pc = pc) (hsp : s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (hz : SignEntryZero s) : stSignEntry.toState s pc = s := by
  have hz0 : s.getMem 0x2048#64 = 0#64 := hz 0 (by decide)
  have hz1 : s.getMem 0x2050#64 = 0#64 := hz 1 (by decide)
  have hz2 : s.getMem 0x2058#64 = 0#64 := hz 2 (by decide)
  have hz3 : s.getMem 0x2060#64 = 0#64 := hz 3 (by decide)
  have hz4 : s.getMem 0x2068#64 = 0#64 := hz 4 (by decide)
  have hz5 : s.getMem 0x2070#64 = 0#64 := hz 5 (by decide)
  have hz6 : s.getMem 0x2078#64 = 0#64 := hz 6 (by decide)
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | rfl
  · funext a
    simp only [stSignEntry, SymState.toState, memEval, Addr.eval, E.eval]
    by_cases h0 : a = 0x2048#64
    · subst h0; simp_all [MachineState.getMem]
    by_cases h1 : a = 0x2050#64
    · subst h1; simp_all [MachineState.getMem]
    by_cases h2 : a = 0x2058#64
    · subst h2; simp_all [MachineState.getMem]
    by_cases h3 : a = 0x2060#64
    · subst h3; simp_all [MachineState.getMem]
    by_cases h4 : a = 0x2068#64
    · subst h4; simp_all [MachineState.getMem]
    by_cases h5 : a = 0x2070#64
    · subst h5; simp_all [MachineState.getMem]
    by_cases h6 : a = 0x2078#64
    · subst h6; simp_all [MachineState.getMem]
    simp only [h0, h1, h2, h3, h4, h5, h6, if_false, MachineState.getMem]
  · exact hpc.symm

/-- The HASH service preserves its three argument registers. -/
def ForsHashArgs (s : MachineState) : Prop :=
  s.getReg a0 = 0x2000#64 ∧ s.getReg a1 = 64#64 ∧ s.getReg a2 = 0x2180#64

def stForsHashArgs : SymState :=
  { stGpS11 with regs := ((stGpS11.regs.set a0 (.c 0x2000#64)).set
      a1 (.c 64#64)).set a2 (.c 0x2180#64) }

theorem stForsHashArgs_toState_eq (s : MachineState) (pc : Word)
    (hpc : s.pc = pc) (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hargs : ForsHashArgs s) : stForsHashArgs.toState s pc = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hgp.symm | exact hs11.symm |
      exact hargs.1.symm | exact hargs.2.1.symm | exact hargs.2.2.symm | rfl
  · exact hpc.symm

/-- The first PRF call also leaves HASH_IN[48,56] zero. -/
def stForsHashZeros : SymState :=
  { stForsHashArgs with mem :=
    [(⟨none, 0x2030#64⟩, .c 0#64), (⟨none, 0x2038#64⟩, .c 0#64)] }

theorem stForsHashZeros_toState_eq (s : MachineState) (pc : Word)
    (hpc : s.pc = pc) (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hargs : ForsHashArgs s)
    (hz0 : s.getMem 0x2030#64 = 0#64) (hz1 : s.getMem 0x2038#64 = 0#64) :
    stForsHashZeros.toState s pc = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hgp.symm | exact hs11.symm |
      exact hargs.1.symm | exact hargs.2.1.symm | exact hargs.2.2.symm | rfl
  · funext a
    simp only [stForsHashZeros, SymState.toState, memEval, Addr.eval, E.eval]
    by_cases h0 : a = 0x2030#64
    · subst h0; simp_all [MachineState.getMem]
    by_cases h1 : a = 0x2038#64
    · subst h1; simp_all [MachineState.getMem]
    simp only [h0, h1, if_false, MachineState.getMem]
  · exact hpc.symm

-- 1. Main: entry, qR, PoW grind, FORS loop, qForsRoots, HT init
shrincs_block blkSignEntry :=
  pathRun cfgNA signImage (pcAt 24) 40 (pcAt 0) stSignEntry

shrincs_block blkSignPostR :=
  pathRun cfgNA signImage (pcAt 48) 30 (pcAt 25) stGpS11

shrincs_block blkSignPowSetup :=
  pathRun cfgNA signImage (pcAt IDX_powLoop) 10 (pcAt 48) stGpS11

shrincs_block blkSignPowPreHash :=
  pathRun cfgNA signImage (pcAt 58) 15 (pcAt 52) stGpS11

shrincs_block blkSignPowCheck :=
  pathRun cfgNA signImage (pcAt 63) 10 (pcAt 59) stGpS11

shrincs_block blkSignPowNext :=
  pathRun cfgNA signImage (pcAt IDX_powLoop) 10 (pcAt 64) stGpS11

shrincs_block blkSignPowOk1 :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyBytes) 10 (pcAt IDX_powOk) stGpS11

shrincs_block blkSignPowOk2 :=
  pathRun cfgNA signImage (pcAt IDX_forsLoop) 25 (pcAt 70) stGpS11

shrincs_block blkSignForsLo :=
  pathRun cfgNA signImage (pcAt IDX_forsExtract) 10 (pcAt 85) stGpS11

shrincs_block blkSignForsHi :=
  pathRun cfgNA signImage (pcAt IDX_forsExtract) 10 (pcAt IDX_forsHiWord) stGpS11

shrincs_block blkSignForsCall :=
  pathRun cfgNA signImage (pcAt IDX_procForsTree) 20 (pcAt IDX_forsExtract) stGpS11

shrincs_block blkSignForsPostTree :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyBytes) 15 (pcAt 100) stGpS11

shrincs_block blkSignForsNext :=
  pathRun cfgNA signImage (pcAt IDX_forsLoop) 10 (pcAt 108) stGpS11

shrincs_block blkSignForsRoots1 :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyWords) 15 (pcAt IDX_forsDone) stGpS11

shrincs_block blkSignForsRoots2 :=
  pathRun cfgNA signImage (pcAt 128) 20 (pcAt 118) stGpS11

shrincs_block blkSignHtInit :=
  pathRun cfgNA signImage (pcAt IDX_htLoop) 15 (pcAt 129) stGpS11

-- 2. Main: HT loop & halts
shrincs_block blkSignHtPreGrind :=
  pathRun cfgNA signImage (pcAt IDX_procWotsGrind) 20 (pcAt IDX_htHpOk) stGpS11

shrincs_block blkSignHtCallXmss :=
  pathRun cfgNA signImage (pcAt IDX_procXmssTreeSign) 10 (pcAt 153) stGpS11

shrincs_block blkSignHtCopy1 :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyBytes) 10 (pcAt 156) stGpS11

shrincs_block blkSignHtCopy2 :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyBytes) 10 (pcAt 162) stGpS11

shrincs_block blkSignHtCopy3 :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyBytes) 10 (pcAt 167) stGpS11

shrincs_block blkSignHtNext :=
  pathRun cfgNA signImage (pcAt IDX_htLoop) 10 (pcAt 172) stGpS11

shrincs_block blkSignHaltOk :=
  pathRun cfgNA signImage (pcAt 178) 10 (pcAt IDX_htDone) stGpS11

shrincs_block blkSignHaltFail :=
  pathRun cfgNA signImage (pcAt 181) 10 (pcAt IDX_haltFail) stGpS11

-- 3. procForsTree (base + recursive)
shrincs_block blkForsBasePrf :=
  pathRun cfgNA signImage (pcAt 212) 30 (pcAt 199) stGpS11

shrincs_block blkForsBaseL0 :=
  pathRun cfgNA signImage (pcAt 233) 35 (pcAt 213) stForsHashZeros

shrincs_block blkForsBaseL1 :=
  pathRun cfgNA signImage (pcAt 248) 25 (pcAt 234) stForsHashArgs

shrincs_block blkForsBaseChk :=
  pathRun cfgNA signImage (pcAt 251) 10 (pcAt 249) stGpS11

shrincs_block blkForsBaseHarvL :=
  pathRun cfgNA signImage (pcAt IDX_forsBaseHash) 15 (pcAt 254) stGpS11

shrincs_block blkForsBaseHarvR :=
  pathRun cfgNA signImage (pcAt IDX_forsBaseHash) 15 (pcAt IDX_forsBaseRight) stGpS11

shrincs_block blkForsBaseHash :=
  pathRun cfgNA signImage (pcAt 289) 30 (pcAt IDX_forsBaseHash) stForsHashArgs

shrincs_block blkForsBaseExit :=
  pathRun cfgNA signImage (pcAt 292) 10 (pcAt 290) stGpS11

shrincs_block blkForsRecEnter :=
  pathRun cfgNA signImage (pcAt IDX_procForsTree) 15 (pcAt IDX_forsRec) stGpS11

shrincs_block blkForsRecMid :=
  pathRun cfgNA signImage (pcAt IDX_procForsTree) 15 (pcAt 301) stGpS11

shrincs_block blkForsRecChk :=
  pathRun cfgNA signImage (pcAt 312) 10 (pcAt 308) stGpS11

shrincs_block blkForsRecDir :=
  pathRun cfgNA signImage (pcAt 317) 10 (pcAt 313) stGpS11

shrincs_block blkForsRecPickR :=
  pathRun cfgNA signImage (pcAt IDX_forsRecHash) 10 (pcAt 318) stGpS11

shrincs_block blkForsRecPickL :=
  pathRun cfgNA signImage (pcAt IDX_forsRecHash) 10 (pcAt IDX_forsRecPickLeft) stGpS11

shrincs_block blkForsRecPreHash :=
  pathRun cfgNA signImage (pcAt 346) 30 (pcAt IDX_forsRecHash) stGpS11

shrincs_block blkForsRecPostHash :=
  pathRun cfgNA signImage (pcAt 353) 15 (pcAt 347) stGpS11

-- 4. procWotsGrind
shrincs_block blkGrindSetup :=
  pathRun cfgNA signImage (pcAt IDX_grindLoop) 20 (pcAt IDX_procWotsGrind) stGpS11

shrincs_block blkGrindPreHash :=
  pathRun cfgNA signImage (pcAt 373) 10 (pcAt 368) stGpS11

shrincs_block blkGrindChk0 :=
  pathRun cfgNA signImage (pcAt 377) 10 (pcAt 374) stGpS11

shrincs_block blkGrindChk1 :=
  pathRun cfgNA signImage (pcAt 379) 10 (pcAt 378) stGpS11

shrincs_block blkGrindUnpackInit :=
  pathRun cfgNA signImage (pcAt IDX_grindUnpack0) 10 (pcAt 380) stGpS11

shrincs_block blkGrindUnpack0Body :=
  pathRun cfgNA signImage (pcAt 389) 10 (pcAt IDX_grindUnpack0) stGpS11

shrincs_block blkGrindUnpack1Body :=
  pathRun cfgNA signImage (pcAt 397) 10 (pcAt IDX_grindUnpack1) stGpS11

shrincs_block blkGrindNext :=
  pathRun cfgNA signImage (pcAt IDX_grindLoop) 10 (pcAt IDX_grindNext) stGpS11

shrincs_block blkGrindOk :=
  pathRun cfgNA signImage (pcAt 404) 10 (pcAt IDX_grindOk) stGpS11

shrincs_block blkGrindFail :=
  pathRun cfgNA signImage (pcAt 406) 10 (pcAt IDX_grindFail) stGpS11

-- 5. procXmssTreeSign
shrincs_block blkXmssSEnter :=
  pathRun cfgNA signImage (pcAt IDX_procXmssTreeSign) 15 (pcAt IDX_xmssRec) stGpS11

shrincs_block blkXmssSMid :=
  pathRun cfgNA signImage (pcAt IDX_procXmssTreeSign) 15 (pcAt 417) stGpS11

shrincs_block blkXmssSChk :=
  pathRun cfgNA signImage (pcAt 427) 10 (pcAt 424) stGpS11

shrincs_block blkXmssSDir :=
  pathRun cfgNA signImage (pcAt 433) 10 (pcAt 428) stGpS11

shrincs_block blkXmssSPickR :=
  pathRun cfgNA signImage (pcAt IDX_xmssRecHash) 10 (pcAt 434) stGpS11

shrincs_block blkXmssSPickL :=
  pathRun cfgNA signImage (pcAt IDX_xmssRecHash) 10 (pcAt IDX_xmssPickLeft) stGpS11

shrincs_block blkXmssSPreHash :=
  pathRun cfgNA signImage (pcAt 459) 25 (pcAt IDX_xmssRecHash) stGpS11

shrincs_block blkXmssSPostHash :=
  pathRun cfgNA signImage (pcAt 466) 15 (pcAt 460) stGpS11

-- 6. procWotsLeafSign
shrincs_block blkLeafSEnter :=
  pathRun cfgNA signImage (pcAt 475) 15 (pcAt IDX_procWotsLeafSign) stGpS11

shrincs_block blkLeafSHarvInit :=
  pathRun cfgNA signImage (pcAt IDX_leafPairLoop) 10 (pcAt IDX_leafHarvStore) stGpS11

shrincs_block blkLeafSPairPreHash :=
  pathRun cfgNA signImage (pcAt 493) 25 (pcAt 481) stGpS11

shrincs_block blkLeafSPairMid0 :=
  pathRun cfgNA signImage (pcAt IDX_procWotsChainSign) 15 (pcAt 494) stGpS11

shrincs_block blkLeafSPairMid1 :=
  pathRun cfgNA signImage (pcAt IDX_procWotsChainSign) 15 (pcAt 503) stGpS11

shrincs_block blkLeafSPairEnd :=
  pathRun cfgNA signImage (pcAt IDX_leafPairLoop) 15 (pcAt 513) stGpS11

shrincs_block blkLeafSPkSetup :=
  pathRun cfgNA signImage (pcAt IDX_procMemcpyWords) 15 (pcAt IDX_leafPairDone) stGpS11

shrincs_block blkLeafSPkTail :=
  pathRun cfgNA signImage (pcAt 536) 20 (pcAt 526) stGpS11

shrincs_block blkLeafSPkPostHash :=
  pathRun cfgNA signImage (pcAt 544) 15 (pcAt 537) stGpS11

-- 7. procWotsChainSign
shrincs_block blkChainSSetup :=
  pathRun cfgNA signImage (pcAt 559) 25 (pcAt IDX_procWotsChainSign) stGpS11

shrincs_block blkChainSLoadDig :=
  pathRun cfgNA signImage (pcAt IDX_chainStart) 10 (pcAt 560) stGpS11

shrincs_block blkChainSStart :=
  pathRun cfgNA signImage (pcAt IDX_chainLoop) 10 (pcAt IDX_chainStart) stGpS11

shrincs_block blkChainSHarv :=
  pathRun cfgNA signImage (pcAt IDX_chainSkipHarv) 10 (pcAt 565) stGpS11

shrincs_block blkChainSPreHash :=
  pathRun cfgNA signImage (pcAt 577) 15 (pcAt 570) stGpS11

shrincs_block blkChainSPostHash :=
  pathRun cfgNA signImage (pcAt IDX_chainLoop) 15 (pcAt 578) stGpS11

shrincs_block blkChainSExit :=
  pathRun cfgNA signImage (pcAt 584) 10 (pcAt IDX_chainDone) stGpS11

end ShrincsGolfCandidate.W2.Ref.SignBlocks
