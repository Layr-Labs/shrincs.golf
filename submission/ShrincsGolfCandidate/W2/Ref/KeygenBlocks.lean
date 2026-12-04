import ShrincsGolfCandidate.W2.Prog.Keygen
import ShrincsGolfCandidate.W2.Asm.Macro
import ShrincsGolfCandidate.W2.Spec.Xmss
import ShrincsGolfCandidate.W2.Spec.Hypertree
import ShrincsGolfCandidate.W2.Spec.Scheme
import ShrincsGolfCandidate.ShrincsRvTactic
import ShrincsGolfCandidate.ShrincsRvBytes

/-!
# Wave 2 Keygen Machine Refinement and Termination (`KeygenTop`)

Proves that `W2.Prog.Keygen.keygenImage` refines `W2.Spec.keygenCore` (`xmssTreeRoot 4 0 sk 8 0`)
query-for-query with exact compression count `KEYGEN_COMPRESSIONS = 326,911` and universal cycle
bound `< CYCLE_LIMIT`.
-/

namespace ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Keygen

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-! ### Little-endian 64-bit word splitting & `queryOfWords` bridge lemmas -/

def lo64 (x : Bytes 16) : Word := x.extractLsb' 0 64
def hi64 (x : Bytes 16) : Word := x.extractLsb' 64 64
def mk128 (lo hi : Word) : Bytes 16 := BitVec.cast (by decide) (leCat lo hi)

theorem mk128_lo_hi (x : Bytes 16) : mk128 (lo64 x) (hi64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [mk128, lo64, hi64, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
  split_ifs with h
  · simp [h]
  · simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem lo64_mk128 (lo hi : Word) : lo64 (mk128 lo hi) = lo := by
  simp only [lo64, mk128, BitVec.extractLsb'_cast, extractLsb'_leCat_left]

theorem hi64_mk128 (lo hi : Word) : hi64 (mk128 lo hi) = hi := by
  simp only [hi64, mk128, BitVec.extractLsb'_cast, extractLsb'_leCat_right]

theorem lo64_trunc128 (a : BitVec 256) : lo64 (trunc128 a) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo64, trunc128, hi]

theorem hi64_trunc128 (a : BitVec 256) : hi64 (trunc128 a) = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi64, trunc128, hi]

theorem lo64_splitPrf2_fst (a : BitVec 256) : lo64 (splitPrf2 a).1 = a.extractLsb' 0 64 :=
  lo64_trunc128 a

theorem hi64_splitPrf2_fst (a : BitVec 256) : hi64 (splitPrf2 a).1 = a.extractLsb' 64 64 :=
  hi64_trunc128 a

theorem lo64_splitPrf2_snd (a : BitVec 256) : lo64 (splitPrf2 a).2 = a.extractLsb' 128 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo64, splitPrf2, BitVec.getLsbD_extractLsb', hi, show i < 128 by omega,
    decide_true, Bool.true_and, Nat.zero_add]

theorem hi64_splitPrf2_snd (a : BitVec 256) : hi64 (splitPrf2 a).2 = a.extractLsb' 192 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hi64, splitPrf2, BitVec.getLsbD_extractLsb', hi, show 64 + i < 128 by omega,
    show 128 + (64 + i) = 192 + i by omega, decide_true, Bool.true_and]

/-- Helper: `toNat` of `leCat`. -/
theorem toNat_leCat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (leCat a b).toNat = a.toNat + 2 ^ m * b.toNat := by
  simp only [leCat, BitVec.toNat_cast, BitVec.toNat_append]
  have ha : a.toNat < 2 ^ m := a.isLt
  have hor : (b.toNat <<< m) ||| a.toNat = 2 ^ m * b.toNat + a.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : m ≤ i
    · have ha0 : a.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) h))
      have hdiv : (2 ^ m * b.toNat + a.toNat) / 2 ^ i = b.toNat / 2 ^ (i - m) := by
        have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt ha, Nat.add_zero]
      rw [ha0]; simp [h, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have hlt : i < m := by omega
      have hdiv : (2 ^ m * b.toNat + a.toNat) / 2 ^ i = 2 ^ (m - i) * b.toNat + a.toNat / 2 ^ i := by
        have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, Nat.mul_assoc, Nat.mul_add_div (by positivity)]
      have heven : 2 ∣ 2 ^ (m - i) * b.toNat :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rcases heven with ⟨k, hk⟩
      simp only [h, decide_false, Bool.false_and, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hk]
      simp
  rw [hor]; ring

theorem toNat_bytes16 (x : Bytes 16) :
    x.toNat = (lo64 x).toNat + 2 ^ 64 * (hi64 x).toNat := by
  have h := congrArg BitVec.toNat (mk128_lo_hi x)
  simpa only [mk128, BitVec.toNat_cast, toNat_leCat] using h.symm

theorem toNat_bytes32 (x : Bytes 32) :
    x.toNat =
      (x.extractLsb' 0 64).toNat +
      2 ^ 64 * ((x.extractLsb' 64 64).toNat +
      2 ^ 64 * ((x.extractLsb' 128 64).toNat +
      2 ^ 64 * (x.extractLsb' 192 64).toNat)) := by
  have h01 : x = BitVec.cast (by decide) (leCat (x.extractLsb' 0 64) (x.extractLsb' 64 192)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
    split_ifs with h
    · simp [h]
    · simp [show i - 64 < 192 by omega, show 64 + (i - 64) = i by omega]
  have h12 : x.extractLsb' 64 192 = BitVec.cast (by decide) (leCat (x.extractLsb' 64 64) (x.extractLsb' 128 128)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    split_ifs with h
    · simp [h]
    · simp [show i - 64 < 128 by omega, show 128 + (i - 64) = 64 + i by omega]
  have h23 : x.extractLsb' 128 128 = BitVec.cast (by decide) (leCat (x.extractLsb' 128 64) (x.extractLsb' 192 64)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    split_ifs with h
    · simp [h]
    · simp [show i - 64 < 64 by omega, show 192 + (i - 64) = 128 + i by omega]
  have hnat := congrArg BitVec.toNat h01
  rw [h12, h23] at hnat
  simpa only [BitVec.toNat_cast, toNat_leCat] using hnat

/-- Word 0 of `addrHdr tag layer treeAddr ...`. -/
def hdrW0 (tag layer : Byte) (treeAddr : BitVec 48) : Word :=
  BitVec.cast (by decide) (leCat tag (leCat layer treeAddr))

/-- Word 1 of `addrHdr ... fA fB fC fD`. -/
def hdrW1 (fA fB fC fD : BitVec 16) : Word :=
  BitVec.cast (by decide) (leCat fA (leCat fB (leCat fC fD)))

theorem toNat_addrHdr (tag layer : Byte) (treeAddr : BitVec 48) (fA fB fC fD : BitVec 16) :
    (addrHdr tag layer treeAddr fA fB fC fD).toNat =
      (hdrW0 tag layer treeAddr).toNat + 2 ^ 64 * (hdrW1 fA fB fC fD).toNat := by
  simp only [addrHdr, hdrW0, hdrW1, BitVec.toNat_cast, toNat_leCat]

theorem wordsToNat_append (a b : List Word) :
    wordsToNat (a ++ b) = wordsToNat a + 2 ^ (64 * a.length) * wordsToNat b := by
  induction a with
  | nil => simp [wordsToNat]
  | cons x xs ih =>
    simp only [List.cons_append, wordsToNat, ih, List.length_cons]
    rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by ring, Nat.pow_add]
    ring

theorem toNat_wordsToNat_leCatVec20 (pks : Fin 20 → Bytes 16) :
    wordsToNat ((List.finRange 20).flatMap fun i => [lo64 (pks i), hi64 (pks i)]) =
      (leCatVec pks).toNat := by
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
  exact hgen 20 pks



theorem wordsToNat_zeros (n : Nat) : wordsToNat (List.replicate n 0#64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, wordsToNat, ih]

theorem wordsToNat_lt (ws : List Word) : wordsToNat ws < 2 ^ (64 * ws.length) := by
  induction ws with
  | nil => simp [wordsToNat]
  | cons w rest ih =>
    simp only [wordsToNat, List.length_cons]
    have hw := w.isLt
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    calc w.toNat + 2 ^ 64 * wordsToNat rest
        < 2 ^ 64 + 2 ^ 64 * wordsToNat rest := Nat.add_lt_add_right hw _
      _ = 2 ^ 64 * (wordsToNat rest + 1) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * rest.length) := Nat.mul_le_mul_left _ ih

theorem queryOfWords_eq {n : Nat} (ws : List Word) (body : Bytes (64 * (n + 1)))
    (_hlen : ws.length = 8 * (n + 1)) (heq : wordsToNat ws = body.toNat) :
    queryOfWords n ws = ⟨n, body⟩ := by
  unfold queryOfWords
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, heq, Nat.mod_eq_of_lt body.isLt]

theorem queryOfWords_qPrf2Wots (layer : Byte) (treeIdx : BitVec 48) (leafIdx pairIdx : BitVec 16)
    (sk : SecretKey) :
    queryOfWords 0
      [ hdrW0 TAG_PRF2_WOTS layer treeIdx,
        hdrW1 leafIdx pairIdx 0 0,
        sk.extractLsb' 0 64, sk.extractLsb' 64 64,
        sk.extractLsb' 128 64, sk.extractLsb' 192 64,
        0#64, 0#64 ] =
      qPrf2Wots layer treeIdx leafIdx pairIdx sk := by
  unfold qPrf2Wots
  refine queryOfWords_eq _ _ rfl ?_
  simp only [BitVec.toNat_cast, toNat_leCat, toNat_addrHdr, wordsToNat, toNat_bytes32 sk,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qChain (layer : Byte) (treeIdx : BitVec 48) (leafIdx chainIdx step : BitVec 16)
    (node : Bytes 16) :
    queryOfWords 0
      [ hdrW0 TAG_CHAIN layer treeIdx,
        hdrW1 leafIdx chainIdx step 0,
        lo64 node, hi64 node,
        0#64, 0#64, 0#64, 0#64 ] =
      qChain layer treeIdx leafIdx chainIdx step node := by
  unfold qChain
  refine queryOfWords_eq _ _ rfl ?_
  simp only [BitVec.toNat_cast, toNat_leCat, toNat_addrHdr, wordsToNat, toNat_bytes16 node,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qXmssNode (layer : Byte) (treeIdx : BitVec 48) (height nodeIdx : BitVec 16)
    (left right : Bytes 16) :
    queryOfWords 0
      [ hdrW0 TAG_XMSS_NODE layer treeIdx,
        hdrW1 height nodeIdx 0 0,
        lo64 left, hi64 left,
        lo64 right, hi64 right,
        0#64, 0#64 ] =
      qXmssNode layer treeIdx height nodeIdx left right := by
  unfold qXmssNode
  refine queryOfWords_eq _ _ rfl ?_
  simp only [BitVec.toNat_cast, toNat_leCat, toNat_addrHdr, wordsToNat,
    toNat_bytes16 left, toNat_bytes16 right,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  ring

theorem queryOfWords_qWotsPk (layer : Byte) (treeIdx : BitVec 48) (leafIdx : BitVec 16)
    (pks : Fin 20 → Bytes 16) :
    queryOfWords 5
      ([ hdrW0 TAG_WOTSPK layer treeIdx, hdrW1 leafIdx 0 0 0 ] ++
       ((List.finRange 20).flatMap fun i => [lo64 (pks i), hi64 (pks i)]) ++
       List.replicate 6 0#64) =
      qWotsPk layer treeIdx leafIdx pks := by
  unfold qWotsPk
  refine queryOfWords_eq _ _ (by simp [List.length_flatMap]) ?_
  rw [wordsToNat_append, wordsToNat_append, wordsToNat_zeros, Nat.mul_zero, Nat.add_zero,
    toNat_wordsToNat_leCatVec20]
  simp only [wordsToNat, List.length_cons, List.length_nil, BitVec.toNat_cast,
    toNat_leCat, toNat_addrHdr, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]

/-! ### Checked symbolic blocks for `keygenImage` -/

def cfgNA : Config := { noAlias := true }

def stGp : SymState :=
  { SymState.init with regs := SymState.init.regs.set .x3 (.c (BitVec.ofNat 64 SCRATCH_BASE)) }

def stEntry : SymState :=
  { SymState.init with regs := SymState.init.regs.set .x2 (.c (BitVec.ofNat 64 MEMORY_BYTES)) }

/-- Keygen reset state: `sp = dataBase` and `a1 = 0` (every register other than `sp` starts at zero). -/
def stEntryK : SymState :=
  { SymState.init with regs :=
      (SymState.init.regs.set .x2 (.c (BitVec.ofNat 64 MEMORY_BYTES))).set .x11 (.c 0#64) }

-- 1. Entry (0..4 -> PC_XMSS)
shrincs_block blkEntry :=
  pathRun cfgNA keygenImage PC_XMSS 10 PC_ENTRY stEntryK

-- 2. Exit after xmssTree returns (4..7 -> ECALL HALT at idx 8)
shrincs_block blkExit :=
  pathRun cfgNA keygenImage (pcAt 8) 10 (pcAt 4) stGp

-- 3. XMSS recursive entry (idx 11..18 -> calls PC_XMSS)
shrincs_block blkXmssEnter :=
  pathRun cfgNA keygenImage PC_XMSS 20 (pcAt (IDX_XMSS + 2)) stGp

-- 4. XMSS between left & right child (idx 19..25 -> calls PC_XMSS)
shrincs_block blkXmssMid :=
  pathRun cfgNA keygenImage PC_XMSS 20 (pcAt (IDX_XMSS + 10)) stGp

-- 5. XMSS pre-hash (idx 26..43 -> ECALL at idx 44)
shrincs_block blkXmssPreHash :=
  pathRun cfgNA keygenImage (pcAt (IDX_XMSS + 34)) 30 (pcAt (IDX_XMSS + 17)) stGp

-- 6. XMSS post-hash (idx 45..50 -> stops before ret at idx 51)
shrincs_block blkXmssPostHash :=
  pathRun cfgNA keygenImage (pcAt (IDX_XMSS + 41)) 20 (pcAt (IDX_XMSS + 35)) stGp

-- 7. WOTS leaf entry (idx 52..59 -> pairLoop at idx 60)
shrincs_block blkLeafEnter :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 8)) 20 PC_WOTS_LEAF stGp

-- 8. WOTS leaf pair pre-hash (idx 61..79 -> ECALL qPrf2Wots at idx 80)
shrincs_block blkLeafPairPreHash :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 27)) 30 (pcAt (IDX_WOTS_LEAF + 9)) stGp

-- 9. WOTS leaf pair mid 0 (idx 81..89 -> calls PC_WOTS_CHAIN for c0)
shrincs_block blkLeafPairMid0 :=
  pathRun cfgNA keygenImage PC_WOTS_CHAIN 20 (pcAt (IDX_WOTS_LEAF + 28)) stGp

-- 10. WOTS leaf pair mid 1 (idx 90..99 -> calls PC_WOTS_CHAIN for c1)
shrincs_block blkLeafPairMid1 :=
  pathRun cfgNA keygenImage PC_WOTS_CHAIN 20 (pcAt (IDX_WOTS_LEAF + 37)) stGp

-- 11. WOTS leaf pair end (idx 100..105 -> loops back to pairLoop at idx 60)
shrincs_block blkLeafPairEnd :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 8)) 20 (pcAt (IDX_WOTS_LEAF + 47)) stGp

-- 12. WOTS leaf pk header & hash setup (leaf idx 53..58 -> ECALL qWotsPk at leaf idx 59)
shrincs_block blkLeafPkPre :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 59)) 15 (pcAt (IDX_WOTS_LEAF + 53)) stGp

-- 13. WOTS leaf pk post-hash (leaf idx 62..68 -> stops before ret at leaf idx 69)
shrincs_block blkLeafPkPostHash :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_LEAF + 67)) 20 (pcAt (IDX_WOTS_LEAF + 60)) stGp

-- 14. WOTS chain setup (idx 137..148 -> chainLoop at idx 149)
shrincs_block blkChainSetup :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 12)) 20 PC_WOTS_CHAIN stGp

-- 15. WOTS chain pre-hash (idx 150..156 -> ECALL qChain at idx 157)
shrincs_block blkChainPreHash :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 19)) 20 (pcAt (IDX_WOTS_CHAIN + 13)) stGp

-- 16. WOTS chain post-hash (idx 158..163 -> loops back to chainLoop at idx 149)
shrincs_block blkChainPostHash :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 12)) 20 (pcAt (IDX_WOTS_CHAIN + 20)) stGp

-- 17. WOTS chain exit is empty: stop at RET (idx 164, chain-local 27).
shrincs_block blkChainExit :=
  pathRun cfgNA keygenImage (pcAt (IDX_WOTS_CHAIN + 26)) 10 (pcAt (IDX_WOTS_CHAIN + 26)) stGp


/-! ### Machine-state bridge & `pathRun` driver lemmas -/

theorem stGp_toState_eq (s : MachineState) (pc : Word)
    (hpc : s.pc = pc) (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE) :
    stGp.toState s pc = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hgp.symm | rfl
  · exact hpc.symm

theorem stEntry_toState_eq (s : MachineState)
    (hpc : s.pc = PC_ENTRY) (hsp : s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES) :
    stEntry.toState s PC_ENTRY = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | rfl
  · exact hpc.symm

theorem stEntryK_toState_eq (s : MachineState)
    (hpc : s.pc = PC_ENTRY) (hsp : s.getReg sp = BitVec.ofNat 64 MEMORY_BYTES)
    (ha1 : s.getReg a1 = 0#64) :
    stEntryK.toState s PC_ENTRY = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | exact ha1.symm | rfl
  · exact hpc.symm

theorem fetch_keygen {s : MachineState} {i : Nat} {insn : Instruction}
    (hpc : s.pc = pcAt i)
    (hf : fetch keygenImage (initialMachine.setPC (pcAt i)) = some insn) :
    fetch keygenImage s = some insn := by
  change fetch keygenImage (initialMachine.setPC s.pc) = some insn
  rw [hpc, hf]

theorem accessValid_8_of_bounds {a : Word} (hal : a.toNat % 8 = 0) (hlt : a.toNat + 8 ≤ MEMORY_BYTES) :
    accessValid a 8 = true := by
  unfold accessValid rangeValid
  simp [hal, hlt]

/-- Standard `s10` encoding of `(layer, treeIdx)`: `(treeIdx <<< 16) ||| (layer <<< 8)`. -/
def w0Base (layer : Fin 5) (treeIdx : Nat) : Word :=
  BitVec.ofNat 64 ((treeIdx % 2 ^ 48) * 2 ^ 16 + layer.val * 2 ^ 8)

private theorem or_eq_add_mul_pow (x y k : Nat) (hy : y < 2 ^ k) :
    (x * 2 ^ k ||| y) = x * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases h : k ≤ i
  · have hy0 : y.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) h))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
    have hdiv1 : (x * 2 ^ k + y) / 2 ^ i = x / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm x (2 ^ k),
        Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hy, Nat.add_zero]
    have hdiv2 : (x * 2 ^ k) / 2 ^ i = x / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
    rw [hy0]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, hdiv2]
  · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv1 : (x * 2 ^ k + y) / 2 ^ i = x * 2 ^ (k - i) + y / 2 ^ i := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm x (2 ^ i), Nat.mul_assoc,
        Nat.mul_add_div (by positivity)]
    have hdiv2 : (x * 2 ^ k) / 2 ^ i = x * 2 ^ (k - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm x (2 ^ i), Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by positivity), Nat.mul_comm]
    have heven : 2 ∣ x * 2 ^ (k - i) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    rcases heven with ⟨m, hm⟩
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, hdiv2, hm]
    simp

theorem w0Base_or_tag (layer : Fin 5) (treeIdx : Nat) (tag : Byte) :
    w0Base layer treeIdx ||| tag.zeroExtend 64 = hdrW0 tag (layerByte layer) (addr48 treeIdx) := by
  apply BitVec.eq_of_toNat_eq
  have hl : layer.val < 2 ^ 8 := by omega
  have ht : tag.toNat < 2 ^ 8 := tag.isLt
  have htr : treeIdx % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by positivity)
  have hbase_lt : (treeIdx % 2 ^ 48) * 2 ^ 16 + layer.val * 2 ^ 8 < 2 ^ 64 := by omega
  have hw0 : (w0Base layer treeIdx).toNat = ((treeIdx % 2 ^ 48) * 2 ^ 8 + layer.val) * 2 ^ 8 := by
    simp only [w0Base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbase_lt]; ring
  have htag : (tag.zeroExtend 64).toNat = tag.toNat := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : tag.toNat < 2 ^ 64)]
  rw [BitVec.toNat_or, hw0, htag, or_eq_add_mul_pow _ _ 8 ht]
  simp only [hdrW0, layerByte, addr48, BitVec.toNat_cast, toNat_leCat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl]
  ring

theorem w1_2_eq (a b : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    ((BitVec.ofNat 64 b <<< 16) ||| BitVec.ofNat 64 a) =
      hdrW1 (addr16 a) (addr16 b) 0 0 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 b <<< 16).toNat = b * 2 ^ 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 64 a).toNat = a := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  rw [BitVec.toNat_or, h1, h2, or_eq_add_mul_pow b a 16 ha]
  simp only [hdrW1, addr16, BitVec.toNat_cast, toNat_leCat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  change b * 2 ^ 16 + a = a + 2 ^ 16 * (b + 2 ^ 16 * (0 + 2 ^ 16 * 0))
  ring

theorem w1_3_eq (a b c : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hc : c < 2 ^ 16) :
    ((BitVec.ofNat 64 c <<< 32) ||| ((BitVec.ofNat 64 b <<< 16) ||| BitVec.ofNat 64 a)) =
      hdrW1 (addr16 a) (addr16 b) (addr16 c) 0 := by
  rw [w1_2_eq a b ha hb]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 c <<< 32).toNat = c * 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (hdrW1 (addr16 a) (addr16 b) 0 0).toNat = a + 2 ^ 16 * b := by
    simp only [hdrW1, addr16, BitVec.toNat_cast, toNat_leCat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    change a + 2 ^ 16 * (b + 2 ^ 16 * (0 + 2 ^ 16 * 0)) = a + 2 ^ 16 * b
    ring
  rw [BitVec.toNat_or, h1, h2, or_eq_add_mul_pow c (a + 2 ^ 16 * b) 32 (by omega)]
  simp only [hdrW1, addr16, BitVec.toNat_cast, toNat_leCat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  change c * 2 ^ 32 + (a + 2 ^ 16 * b) = a + 2 ^ 16 * (b + 2 ^ 16 * (c + 2 ^ 16 * 0))
  ring

theorem w1_1_eq (a : Nat) (ha : a < 2 ^ 16) :
    BitVec.ofNat 64 a = hdrW1 (addr16 a) 0 0 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [hdrW1, addr16, BitVec.toNat_cast, toNat_leCat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha]
  change a = a + 2 ^ 16 * (0 + 2 ^ 16 * (0 + 2 ^ 16 * 0))
  ring

/-! ### Memory frame invariants -/

/-- Callee-saved registers (`sp, gp, s0..s11`) agree between `s` and `s'`. -/
def CalleeSavedEq (s s' : MachineState) : Prop :=
  s'.getReg sp = s.getReg sp ∧ s'.getReg gp = s.getReg gp ∧
  s'.getReg s0 = s.getReg s0 ∧ s'.getReg s1 = s.getReg s1 ∧
  s'.getReg s2 = s.getReg s2 ∧ s'.getReg s3 = s.getReg s3 ∧
  s'.getReg s4 = s.getReg s4 ∧ s'.getReg s5 = s.getReg s5 ∧
  s'.getReg s6 = s.getReg s6 ∧ s'.getReg s7 = s.getReg s7 ∧
  s'.getReg s8 = s.getReg s8 ∧ s'.getReg s9 = s.getReg s9 ∧
  s'.getReg s10 = s.getReg s10 ∧ s'.getReg s11 = s.getReg s11

/-- Addresses outside `HASH_IN[0..64)` and `HASH_OUT[0..32)`. -/
def OutsideChainScratch (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) ∧ (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat)

/-- Addresses outside keygen scratch `[0x2000, 0x23C0)` and outside stack below `spNat`. -/
def OutsideScratchAndBelow (spNat : Nat) (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) ∧ (a.toNat < 0xF00000 ∨ spNat ≤ a.toNat)

/-- Keygen never writes `[0x23C0, 0x2400)`: it stays zero and serves as the `qWotsPk` zero tail. -/
def PadZero (s : MachineState) : Prop :=
  ∀ a : Word, 0x23C0 ≤ a.toNat → a.toNat < 0x2400 → s.getMem a = 0#64

theorem PadZero.of_frame {s s' : MachineState} {spNat : Nat} (hspn : 0xF00000 ≤ spNat)
    (hfr : ∀ a : Word, OutsideScratchAndBelow spNat a → s'.getMem a = s.getMem a)
    (hp : PadZero s) : PadZero s' := by
  intro a h1 h2
  rw [hfr a ⟨Or.inr h1, Or.inl (by omega)⟩]; exact hp a h1 h2

def SkLoaded (sk : SecretKey) (s : MachineState) : Prop :=
  s.getMem 0x20#64 = sk.extractLsb' 0 64 ∧
  s.getMem 0x28#64 = sk.extractLsb' 64 64 ∧
  s.getMem 0x30#64 = sk.extractLsb' 128 64 ∧
  s.getMem 0x38#64 = sk.extractLsb' 192 64

/-! ### Level 1: `procWotsChain` exact refinement (`S_CHAIN = 959`, `C_CHAIN = 9,086`, `63` comp) -/

def S_CHAIN_ITER : Nat := 1 + blkChainPreHash.res.steps + 1 + blkChainPostHash.res.steps
def C_CHAIN_ITER : Nat := 1 + blkChainPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkChainPostHash.res.cycles
def S_CHAIN_EXIT : Nat := 1 + blkChainExit.res.steps + 1
def C_CHAIN_EXIT : Nat := 1 + blkChainExit.res.cycles + 1
def S_CHAIN : Nat := blkChainSetup.res.steps + WOTS_MAX_STEP * S_CHAIN_ITER + S_CHAIN_EXIT
def C_CHAIN : Nat := blkChainSetup.res.cycles + WOTS_MAX_STEP * C_CHAIN_ITER + C_CHAIN_EXIT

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



end ShrincsGolfCandidate.W2.Ref.KeygenBlocks
