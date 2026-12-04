import ShrincsGolfCandidate.W3.Ref.SignBlocks
import ShrincsGolfCandidate.W3.Ref.SignWotsGrind
import ShrincsGolfCandidate.W3.Ref.SignHt
import ShrincsGolfCandidate.W3.Ref.SignXmss
import ShrincsGolfCandidate.W3.Spec.Scheme

/-!
# Wave 3 (`B2`, `S = 3,939 B`) Sign Refinement — Hypertree Driver, Aligned Wire Encoding & Halts (`idx 213..275`)

Proves exact refinement and universal cycle/step bounds for the hypertree driver loop and halt
exits of `signImage`:
1. Word-aligned byte/wire bridges (`PreSigWordsLoaded`, `LayerNodesLoaded`, `HtNodesLoaded`,
   `TailWordsLoaded`, `readBuffer_encodeSig`). Every single write to `signature` (`[0x0080..0x0FE0]`)
   is 8-byte aligned!
2. `exec_haltOk_sign` (`idx 252..272`: packs 19B tail into 3 aligned `sd`s + halts with `0`)
   and `exec_haltFail_sign` (`idx 273..275`).
3. `exec_htLayerSign` (`idx 213..251`) matching `W3.Spec.htLayerSign` for symbolic `l : Fin 5`.
4. `exec_htSign_and_halt` (`idx 213..275`) matching `W3.Spec.htSign` across all 5 layers
   `(9, 9, 9, 8, 8)` with exact wire-format proof and universal `C_HT_SIGN_MAX` ceiling.
-/

namespace ShrincsGolfCandidate.W3.Ref.SignHtDriver
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolfCandidate.W3.Ref.SignWotsGrind
open ShrincsGolfCandidate.W3.Ref.SignHt
open ShrincsGolfCandidate.W3.Ref.SignXmss

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### 1. Byte / word memory bridges and `readBuffer` wire-codec theorems -/

theorem extractByte_eq_extractLsb' (w : Word) (pos : Nat) (_hpos : pos < 8) :
    extractByte w pos = w.extractLsb' (8 * pos) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.mul_comm pos 8]

theorem getByte_eq_extractLsb'_of_getMem (s : MachineState) (wa v : Word)
    (hal : wa.toNat % 8 = 0) (_hlt : wa.toNat + 8 ≤ 2 ^ 64)
    (hm : s.getMem wa = v) (pos : Nat) (hpos : pos < 8) :
    s.getByte (wa + BitVec.ofNat 64 pos) = v.extractLsb' (8 * pos) 8 := by
  obtain ⟨ha, hb⟩ := alignToDword_add_lt8 hal hpos (by omega)
  unfold MachineState.getByte
  rw [ha, hb, hm]
  exact extractByte_eq_extractLsb' v pos hpos

theorem extractLsb'_slice_byte {n off len i : Nat} (v : Bytes n)
    (_hle : off + len ≤ n) (hlo : off ≤ i) (hhi : i < off + len) :
    (v.extractLsb' (8 * off) (8 * len)).extractLsb' (8 * (i - off)) 8 =
      v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  have hlt : 8 * (i - off) + k < 8 * len := by omega
  have heq : 8 * off + (8 * (i - off) + k) = 8 * i + k := by omega
  simp [hlt, heq]

theorem getByte_bytes16_of_lohi (s : MachineState) (base : Nat) (x : Bytes 16)
    (hal : base % 8 = 0) (hlt : base + 16 ≤ 2 ^ 64)
    (hlo : s.getMem (BitVec.ofNat 64 base) = lo64 x)
    (hhi : s.getMem (BitVec.ofNat 64 (base + 8)) = hi64 x)
    (k : Nat) (hk : k < 16) :
    s.getByte (BitVec.ofNat 64 (base + k)) = x.extractLsb' (8 * k) 8 := by
  by_cases hk8 : k < 8
  · have hwa : (BitVec.ofNat 64 base).toNat = base := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have haddr : BitVec.ofNat 64 (base + k) = BitVec.ofNat 64 base + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [haddr, getByte_eq_extractLsb'_of_getMem s (BitVec.ofNat 64 base) (lo64 x)
      (by rw [hwa]; exact hal) (by rw [hwa]; omega) hlo k hk8]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lo64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      show 8 * k + b < 64 by omega, Nat.zero_add]
  · have hwa : (BitVec.ofNat 64 (base + 8)).toNat = base + 8 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have haddr : BitVec.ofNat 64 (base + k) =
        BitVec.ofNat 64 (base + 8) + BitVec.ofNat 64 (k - 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr, getByte_eq_extractLsb'_of_getMem s (BitVec.ofNat 64 (base + 8)) (hi64 x)
      (by rw [hwa]; omega) (by rw [hwa]; omega) hhi (k - 8) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [hi64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      show 8 * (k - 8) + b < 64 by omega, show 64 + (8 * (k - 8) + b) = 8 * k + b by omega]

theorem getByte_vec16 {n : Nat} (s : MachineState) (base : Nat) (v : Fin n → Bytes 16)
    (hal : base % 8 = 0) (hlt : base + 16 * n ≤ 2 ^ 64)
    (hm : ∀ j : Fin n,
      s.getMem (BitVec.ofNat 64 (base + 16 * j.val)) = lo64 (v j) ∧
      s.getMem (BitVec.ofNat 64 (base + 16 * j.val + 8)) = hi64 (v j))
    (i : Nat) (hi : i < 16 * n) :
    s.getByte (BitVec.ofNat 64 (base + i)) = (leCatVec v).extractLsb' (8 * i) 8 := by
  have hj : i / 16 < n := by omega
  have hk : i % 16 < 16 := by omega
  have h1 := getByte_bytes16_of_lohi s (base + 16 * (i / 16)) (v ⟨i / 16, hj⟩)
    (by omega) (by omega) (hm ⟨i / 16, hj⟩).1 (hm ⟨i / 16, hj⟩).2 (i % 16) hk
  rw [show base + 16 * (i / 16) + i % 16 = base + i by omega] at h1
  rw [h1]
  have hcat := extractLsb'_leCatVec v ⟨i / 16, hj⟩
  rw [← hcat]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  have hlt128 : 8 * (i % 16) + b < 128 := by omega
  have heq : (i / 16) * 128 + (8 * (i % 16) + b) = 8 * i + b := by omega
  simp [hlt128, heq]

theorem WotsDigitsLoaded_to_Mem {dig : BitVec 256} {s : MachineState}
    (h : WotsDigitsLoaded dig s) : WotsDigitsMem (wotsDigit dig) s := by
  intro j
  have hj := h j
  have haddr : (0x2400#64 : Word) + BitVec.ofNat 64 j.val =
      BitVec.ofNat 64 (ADDR_WOTS_DIGITS + j.val) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : j.val < 20 := j.isLt
    simp only [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  rw [← haddr]
  exact hj

theorem readBuffer_eq_of_bytes (s : MachineState) (base n : Nat) (v : Bytes n)
    (hb : ∀ i < n, s.getByte (BitVec.ofNat 64 (base + i)) = v.extractLsb' (8 * i) 8) :
    readBuffer s base n = v := by
  unfold readBuffer
  have hsum : ∀ m (w : Bytes m),
      (∀ i < m, s.getByte (BitVec.ofNat 64 (base + i)) = w.extractLsb' (8 * i) 8) →
      ∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) = w.toNat := by
    intro m
    induction m with
    | zero =>
      intro w _
      simp only [Finset.range_zero, Finset.sum_empty]
      have hw : w.toNat < 2 ^ (8 * 0) := w.isLt
      omega
    | succ k ih =>
      intro w hw
      rw [Finset.sum_range_succ]
      let wLo : Bytes k := w.extractLsb' 0 (8 * k)
      have hwLo : ∀ i < k, s.getByte (BitVec.ofNat 64 (base + i)) = wLo.extractLsb' (8 * i) 8 := by
        intro i hi
        rw [hw i (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro b hlt
        simp only [wLo, BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and,
          show 8 * i + b < 8 * k by omega, Nat.zero_add]
      rw [ih wLo hwLo, hw k (by omega)]
      have hlo_nat : wLo.toNat = w.toNat % 2 ^ (8 * k) := by
        simp only [wLo, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
      have hhi_nat : (w.extractLsb' (8 * k) 8).toNat = w.toNat / 2 ^ (8 * k) := by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        have hw_lt : w.toNat < 2 ^ (8 * (k + 1)) := w.isLt
        have hpow : 2 ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by
          rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
        have hdiv_lt : w.toNat / 2 ^ (8 * k) < 2 ^ 8 :=
          (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity))).2 (by rw [← hpow]; exact hw_lt)
        exact Nat.mod_eq_of_lt hdiv_lt
      rw [hlo_nat, hhi_nat, Nat.mul_comm (w.toNat / 2 ^ (8 * k)) (2 ^ (8 * k)),
        Nat.add_comm, Nat.div_add_mod]
  rw [hsum n v hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ### 2. 8-byte-aligned wire-layout predicates & `readBuffer_encodeSig` -/

/-- Pre-HT signature words loaded in `[0x0080 .. 0x06E0)`: `R_lo[16] || chain[9*16] || oct[92*16]`. -/
def PreSigWordsLoaded (rlo : Bytes 16) (cp : CpSig) (s : MachineState) : Prop :=
  s.getMem 0x0080#64 = lo64 rlo ∧
  s.getMem 0x0088#64 = hi64 rlo ∧
  (∀ j : Fin 9,
    s.getMem (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val)) = lo64 (cp.chain j) ∧
    s.getMem (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val + 8)) = hi64 (cp.chain j)) ∧
  (∀ i : Fin 92,
    s.getMem (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_OCT + 16 * i.val)) = lo64 (cp.oct i) ∧
    s.getMem (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_OCT + 16 * i.val + 8)) = hi64 (cp.oct i))

/-- One HT layer's aligned node words loaded at `[base .. base + layerNodeBytes hp)`. -/
def LayerNodesLoaded {hp : Nat} (base : Nat) (ls : LayerSig hp) (s : MachineState) : Prop :=
  (∀ j : Fin 20,
    s.getMem (BitVec.ofNat 64 (base + 16 * j.val)) = lo64 (ls.wotsSig j) ∧
    s.getMem (BitVec.ofNat 64 (base + 16 * j.val + 8)) = hi64 (ls.wotsSig j)) ∧
  (∀ k : Fin hp,
    s.getMem (BitVec.ofNat 64 (base + 320 + 16 * k.val)) = lo64 (ls.xmssAuth k) ∧
    s.getMem (BitVec.ofNat 64 (base + 320 + 16 * k.val + 8)) = hi64 (ls.xmssAuth k))

/-- All 5 HT layers' node words loaded at `[0x06E0 .. 0x0FD0)`. -/
def HtNodesLoaded (ht : HtSig) (s : MachineState) : Prop :=
  LayerNodesLoaded (ADDR_SIGNATURE + OFF_HT_L0) ht.l0 s ∧
  LayerNodesLoaded (ADDR_SIGNATURE + OFF_HT_L1) ht.l1 s ∧
  LayerNodesLoaded (ADDR_SIGNATURE + OFF_HT_L2) ht.l2 s ∧
  LayerNodesLoaded (ADDR_SIGNATURE + OFF_HT_L3) ht.l3 s ∧
  LayerNodesLoaded (ADDR_SIGNATURE + OFF_HT_L4) ht.l4 s

/-- 19-byte tail (`rhc[4] || wotsCtr[0..4][15]`) packed into 3 aligned 64-bit words at `0x0FD0..0x0FE0`. -/
def TailWordsLoaded (rhc : Bytes 4) (ht : HtSig) (s : MachineState) : Prop :=
  s.getMem 0x0FD0#64 =
    ((rhc.zeroExtend 64 ||| (ht.l0.wotsCtr.zeroExtend 64 <<< 32)) |||
      (ht.l1.wotsCtr.zeroExtend 64 <<< 56)) ∧
  s.getMem 0x0FD8#64 =
    (((ht.l1.wotsCtr.zeroExtend 64 >>> 8) ||| (ht.l2.wotsCtr.zeroExtend 64 <<< 16)) |||
      (ht.l3.wotsCtr.zeroExtend 64 <<< 40)) ∧
  s.getMem 0x0FE0#64 = ht.l4.wotsCtr.zeroExtend 64

private theorem bv_getLsbD_ge' {n : Nat} (x : BitVec n) {i : Nat} (h : n ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem getByte_layerNodes {hp : Nat} (base : Nat) (ls : LayerSig hp) (s : MachineState)
    (hal : base % 8 = 0) (hlt : base + layerNodeBytes hp ≤ 2 ^ 64)
    (hl : LayerNodesLoaded base ls s) (i : Nat) (hi : i < layerNodeBytes hp) :
    s.getByte (BitVec.ofNat 64 (base + i)) = (encodeLayerNodes ls).extractLsb' (8 * i) 8 := by
  have hnb : layerNodeBytes hp = 320 + 16 * hp := by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
  by_cases h320 : i < 320
  · have h1 := getByte_vec16 s base ls.wotsSig hal (by omega) hl.1 i h320
    rw [h1]; unfold encodeLayerNodes
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
      Bool.true_and, show 8 * i + b < 20 * 128 by omega, ite_true]
  · have h1 := getByte_vec16 s (base + 320) ls.xmssAuth (by omega) (by omega) hl.2 (i - 320) (by omega)
    rw [show base + 320 + (i - 320) = base + i by omega] at h1
    rw [h1]; unfold encodeLayerNodes
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
      Bool.true_and, show ¬ (8 * i + b < 20 * 128) by omega, ite_false,
      show 8 * i + b - 20 * 128 = 8 * (i - 320) + b by omega]

private theorem getByte_htNodes (ht : HtSig) (s : MachineState) (hht : HtNodesLoaded ht s)
    (i : Nat) (hi : i < HT_NODE_BYTES) :
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0 + i)) =
      (encodeHtNodes ht).extractLsb' (8 * i) 8 := by
  have hl9 : 8 * layerNodeBytes 9 = 3712 := by decide
  have hl8 : 8 * layerNodeBytes 8 = 3584 := by decide
  unfold encodeHtNodes
  by_cases h0 : i < 464
  · have h := getByte_layerNodes (ADDR_SIGNATURE + OFF_HT_L0) ht.l0 s (by decide) (by decide) hht.1 i h0
    rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
      Bool.true_and, hl9]
    rw [if_pos (by omega)]
  · by_cases h1 : i < 928
    · have h := getByte_layerNodes (ADDR_SIGNATURE + OFF_HT_L1) ht.l1 s (by decide) (by decide) hht.2.1 (i - 464) (by omega)
      rw [show ADDR_SIGNATURE + OFF_HT_L1 + (i - 464) = ADDR_SIGNATURE + OFF_HT_L0 + i by
        unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L1; omega] at h
      rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
        Bool.true_and, hl9]
      rw [if_neg (by omega), if_pos (by omega), show 8 * i + b - 3712 = 8 * (i - 464) + b by omega]
    · by_cases h2 : i < 1392
      · have h := getByte_layerNodes (ADDR_SIGNATURE + OFF_HT_L2) ht.l2 s (by decide) (by decide) hht.2.2.1 (i - 928) (by omega)
        rw [show ADDR_SIGNATURE + OFF_HT_L2 + (i - 928) = ADDR_SIGNATURE + OFF_HT_L0 + i by
          unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L2; omega] at h
        rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
          Bool.true_and, hl9]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 8 * i + b - 3712 - 3712 = 8 * (i - 928) + b by omega]
      · by_cases h3 : i < 1840
        · have h := getByte_layerNodes (ADDR_SIGNATURE + OFF_HT_L3) ht.l3 s (by decide) (by decide) hht.2.2.2.1 (i - 1392) (by omega)
          rw [show ADDR_SIGNATURE + OFF_HT_L3 + (i - 1392) = ADDR_SIGNATURE + OFF_HT_L0 + i by
            unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L3; omega] at h
          rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
            Bool.true_and, hl9, hl8]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show 8 * i + b - 3712 - 3712 - 3712 = 8 * (i - 1392) + b by omega]
        · have h := getByte_layerNodes (ADDR_SIGNATURE + OFF_HT_L4) ht.l4 s (by decide) (by decide) hht.2.2.2.2 (i - 1840) (by unfold HT_NODE_BYTES at hi; omega)
          rw [show ADDR_SIGNATURE + OFF_HT_L4 + (i - 1840) = ADDR_SIGNATURE + OFF_HT_L0 + i by
            unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L4; omega] at h
          rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
            Bool.true_and, hl9, hl8]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show 8 * i + b - 3712 - 3712 - 3712 - 3584 = 8 * (i - 1840) + b by omega]

private theorem getByte_tailWords (rhc : Bytes 4) (ht : HtSig) (s : MachineState)
    (htail : TailWordsLoaded rhc ht s) (i : Nat) (hi : i < 19) :
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_RHC + i)) =
      (leCat rhc (encodeCtrs ht)).extractLsb' (8 * i) 8 := by
  have hbase : ADDR_SIGNATURE + OFF_RHC = 0x0FD0 := rfl
  rw [hbase]
  rcases htail with ⟨hw0, hw1, hw2⟩
  by_cases hi8 : i < 8
  · have haddr : BitVec.ofNat 64 (0x0FD0 + i) = 0x0FD0#64 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [haddr, getByte_eq_extractLsb'_of_getMem s 0x0FD0#64 _ (by decide) (by decide) hw0 i hi8]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, getLsbD_leCat, encodeCtrs,
      BitVec.getLsbD_cast, hb, decide_true, Bool.true_and, show 8 * i + b < 64 by omega]
    by_cases h4 : i < 4
    · rw [if_pos (by omega)]
      simp only [show 8 * i + b < 32 by omega, show 8 * i + b < 56 by omega,
        decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    · by_cases h7 : i < 7
      · have hrhc0 : rhc.getLsbD (8 * i + b) = false := bv_getLsbD_ge' rhc (by omega)
        rw [if_neg (by omega), if_pos (by omega)]
        simp only [hrhc0, show ¬ (8 * i + b < 32) by omega, show 8 * i + b < 56 by omega,
          show 8 * i + b - 32 < 64 by omega, decide_true, decide_false, Bool.not_true,
          Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      · have hrhc0 : rhc.getLsbD (8 * i + b) = false := bv_getLsbD_ge' rhc (by omega)
        have hc0 : ht.l0.wotsCtr.getLsbD (8 * i + b - 32) = false := bv_getLsbD_ge' _ (by omega)
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp only [hrhc0, hc0, show ¬ (8 * i + b < 32) by omega, show ¬ (8 * i + b < 56) by omega,
          show 8 * i + b - 32 < 64 by omega, show 8 * i + b - 56 < 64 by omega,
          decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_or]
        rw [show 8 * i + b - 56 = 8 * i + b - 8 * 4 - 8 * 3 by omega]
  · by_cases hi16 : i < 16
    · have haddr : BitVec.ofNat 64 (0x0FD0 + i) = 0x0FD8#64 + BitVec.ofNat 64 (i - 8) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr, getByte_eq_extractLsb'_of_getMem s 0x0FD8#64 _ (by decide) (by decide) hw1 (i - 8) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        getLsbD_leCat, encodeCtrs, BitVec.getLsbD_cast, hb, decide_true, Bool.true_and,
        show 8 * (i - 8) + b < 64 by omega]
      by_cases h10 : i < 10
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp only [show 8 + (8 * (i - 8) + b) < 64 by omega,
          show 8 * (i - 8) + b < 16 by omega, show 8 * (i - 8) + b < 40 by omega,
          decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]
        rw [show 8 + (8 * (i - 8) + b) = 8 * i + b - 8 * 4 - 8 * 3 by omega]
      · by_cases h13 : i < 13
        · have hc1 : ht.l1.wotsCtr.getLsbD (8 + (8 * (i - 8) + b)) = false := bv_getLsbD_ge' _ (by omega)
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          simp only [hc1, show 8 + (8 * (i - 8) + b) < 64 by omega,
            show ¬ (8 * (i - 8) + b < 16) by omega, show 8 * (i - 8) + b < 40 by omega,
            show 8 * (i - 8) + b - 16 < 64 by omega, decide_true, decide_false, Bool.not_true,
            Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
          rw [show 8 * (i - 8) + b - 16 = 8 * i + b - 8 * 4 - 8 * 3 - 8 * 3 by omega]
        · have hc1 : ht.l1.wotsCtr.getLsbD (8 + (8 * (i - 8) + b)) = false := bv_getLsbD_ge' _ (by omega)
          have hc2 : ht.l2.wotsCtr.getLsbD (8 * (i - 8) + b - 16) = false := bv_getLsbD_ge' _ (by omega)
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          simp only [hc1, hc2,
            show ¬ (8 * (i - 8) + b < 16) by omega, show ¬ (8 * (i - 8) + b < 40) by omega,
            show 8 * (i - 8) + b - 16 < 64 by omega, show 8 * (i - 8) + b - 40 < 64 by omega,
            decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_or]
          rw [show 8 * (i - 8) + b - 40 = 8 * i + b - 8 * 4 - 8 * 3 - 8 * 3 - 8 * 3 by omega]
    · have haddr : BitVec.ofNat 64 (0x0FD0 + i) = 0x0FE0#64 + BitVec.ofNat 64 (i - 16) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr, getByte_eq_extractLsb'_of_getMem s 0x0FE0#64 _ (by decide) (by decide) hw2 (i - 16) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        getLsbD_leCat, encodeCtrs, BitVec.getLsbD_cast, hb, decide_true, Bool.true_and,
        show 8 * (i - 16) + b < 64 by omega]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 8 * (i - 16) + b = 8 * i + b - 8 * 4 - 8 * 3 - 8 * 3 - 8 * 3 - 8 * 3 by omega]

theorem readBuffer_encodeSig (rlo : Bytes 16) (cp : CpSig) (ht : HtSig) (rhc : Bytes 4)
    (s : MachineState)
    (hpre : PreSigWordsLoaded rlo cp s)
    (hht : HtNodesLoaded ht s)
    (htail : TailWordsLoaded rhc ht s) :
    readBuffer s ADDR_SIGNATURE SIG_BYTES = encodeSig ⟨rlo, cp, ht, rhc⟩ := by
  have hcpb : 8 * CP_BYTES = 12928 := by decide
  have hhtb : 8 * HT_NODE_BYTES = 18304 := by decide
  apply readBuffer_eq_of_bytes
  intro i hi
  unfold encodeSig
  by_cases h16 : i < 16
  · have h := getByte_bytes16_of_lohi s ADDR_SIGNATURE rlo (by decide) (by decide) hpre.1 hpre.2.1 i h16
    rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
      Bool.true_and]
    rw [if_pos (by omega)]
  · by_cases h160 : i < 160
    · have h := getByte_vec16 s (ADDR_SIGNATURE + OFF_CP_CHAIN) cp.chain (by decide) (by decide)
        hpre.2.2.1 (i - 16) (by omega)
      rw [show ADDR_SIGNATURE + OFF_CP_CHAIN + (i - 16) = ADDR_SIGNATURE + i by
        unfold ADDR_SIGNATURE OFF_CP_CHAIN; omega] at h
      rw [h]; unfold encodeCp
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
        Bool.true_and, hcpb]
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega),
        show 8 * i + b - 8 * 16 = 8 * (i - 16) + b by omega]
    · by_cases h1632 : i < 1632
      · have h := getByte_vec16 s (ADDR_SIGNATURE + OFF_CP_OCT) cp.oct (by decide) (by decide)
          hpre.2.2.2 (i - 160) (by omega)
        rw [show ADDR_SIGNATURE + OFF_CP_OCT + (i - 160) = ADDR_SIGNATURE + i by
          unfold ADDR_SIGNATURE OFF_CP_OCT; omega] at h
        rw [h]; unfold encodeCp
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
          Bool.true_and, hcpb]
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
          show 8 * i + b - 8 * 16 - 9 * 128 = 8 * (i - 160) + b by omega]
      · by_cases h3920 : i < 3920
        · have h := getByte_htNodes ht s hht (i - 1632) (by unfold HT_NODE_BYTES; omega)
          rw [show ADDR_SIGNATURE + OFF_HT_L0 + (i - 1632) = ADDR_SIGNATURE + i by
            unfold ADDR_SIGNATURE OFF_HT_L0; omega] at h
          rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb, decide_true,
            Bool.true_and, hcpb, hhtb]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show 8 * i + b - 8 * 16 - 12928 = 8 * (i - 1632) + b by omega]
        · have h := getByte_tailWords rhc ht s htail (i - 3920) (by unfold SIG_BYTES at hi; omega)
          rw [show ADDR_SIGNATURE + OFF_RHC + (i - 3920) = ADDR_SIGNATURE + i by
            unfold ADDR_SIGNATURE OFF_RHC; omega] at h
          rw [h]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, hb, decide_true, Bool.true_and]
          conv_rhs =>
            rw [getLsbD_leCat, if_neg (by omega),
                getLsbD_leCat, if_neg (by omega),
                getLsbD_leCat, if_neg (by omega),
                show 8 * i + b - 8 * 16 - 8 * CP_BYTES - 8 * HT_NODE_BYTES = 8 * (i - 3920) + b by omega]

/-! ### 3. Halt helpers (`exec_haltOk_sign`, `exec_haltFail_sign`) -/

def S_HALT_OK_SIGN : Nat := blkSignHaltOk.res.steps + 1
def C_HALT_OK_SIGN : Nat := blkSignHaltOk.res.cycles + 1

private theorem blkSignHaltOk_regs (s : MachineState) :
    (blkSignHaltOk.res.toState s).pc = pcAt 272 ∧
    (blkSignHaltOk.res.toState s).getReg t0 = 1#64 ∧
    (blkSignHaltOk.res.toState s).getReg a0 = 0#64 :=
  ⟨rfl, rfl, rfl⟩

private theorem blkSignHaltOk_mem (s : MachineState) (hs8 : s.getReg s8 = 0x0FD0#64) :
    (blkSignHaltOk.res.toState s).getMem 0x0FD0#64 =
      ((s.getMem 0x3318#64 ||| (s.getMem 0x3480#64 <<< 32)) ||| (s.getMem 0x3488#64 <<< 56)) ∧
    (blkSignHaltOk.res.toState s).getMem 0x0FD8#64 =
      (((s.getMem 0x3488#64 >>> 8) ||| (s.getMem 0x3490#64 <<< 16)) ||| (s.getMem 0x3498#64 <<< 40)) ∧
    (blkSignHaltOk.res.toState s).getMem 0x0FE0#64 = s.getMem 0x34A0#64 ∧
    (∀ a : Word, a.toNat < 0x0FD0 → (blkSignHaltOk.res.toState s).getMem a = s.getMem a) := by
  have h0 : s.getReg s8 + 0#64 = 0x0FD0#64 := by rw [hs8]; decide
  have h8 : s.getReg s8 + 8#64 = 0x0FD8#64 := by rw [hs8]; decide
  have h16 : s.getReg s8 + 16#64 = 0x0FE0#64 := by rw [hs8]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignHaltOk.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h16]; decide),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h8]; decide),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h0])]
    rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignHaltOk.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h16]; decide),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h8])]
    rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignHaltOk.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h16])]
    rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkSignHaltOk.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h16]
          intro heq; simp at heq; omega),
        memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h8]
          intro heq; simp at heq; omega),
        memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x24 = s8 from rfl, h0]
          intro heq; simp at heq; omega)]
    rfl

theorem exec_haltOk_sign (s : MachineState) (fuel : Nat)
    (hpc : s.pc = pcAt IDX_htDone)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs8 : s.getReg s8 = 0x0FD0#64) :
    Riscv.execute signImage (fuel + S_HALT_OK_SIGN) s =
      pure { exit := .success,
             state := blkSignHaltOk.res.toState s,
             cycles := C_HALT_OK_SIGN,
             compressions := 0 } := by
  have hblk := (pathRun_sound cfgNA signImage (pcAt 272) s 30 (pcAt IDX_htDone) stGpS11
    blkSignHaltOk.res blkSignHaltOk (by
      simp only [blkSignHaltOk.res, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Oblig.holds, Addr.eval, E.eval]
      rw [show Reg.x24 = s8 from rfl, hs8]; decide)).1
  rw [stGpS11_toState_eq s (pcAt IDX_htDone) hpc hgp hs11] at hblk
  have hreg := blkSignHaltOk_regs s
  have hf272 : fetch signImage (blkSignHaltOk.res.toState s) = some (.base .ECALL) :=
    fetch_sign (i := 272) hreg.1 rfl
  rw [show fuel + S_HALT_OK_SIGN = (fuel + 1) + blkSignHaltOk.res.steps by unfold S_HALT_OK_SIGN; omega,
      Steps.execute hblk (fuel + 1),
      execute_halt fuel hf272 hreg.2.1]
  simp [hreg.2.2, Execution.charge, C_HALT_OK_SIGN]

theorem exec_haltFail_sign (s : MachineState) (fuel : Nat)
    (hpc : s.pc = pcAt IDX_haltFail) :
    Riscv.execute signImage (fuel + 3) s =
      pure { exit := .failure,
             state := ((s.setReg t0 1#64).setReg a0 1#64).setPC (pcAt 275),
             cycles := 3,
             compressions := 0 } := by
  have hf273 : fetch signImage s = some (.base (.ADDI t0 zero 1#12)) :=
    fetch_sign (i := IDX_haltFail) hpc rfl
  have h273 : Steps signImage s 1 1 ((s.setReg t0 1#64).setPC (pcAt 274)) :=
    (step_addi hf273).of_state_eq (by
      rw [getReg_zero, signExtend12_one, BitVec.zero_add, hpc]; congr 1)
  set s1 := (s.setReg t0 1#64).setPC (pcAt 274)
  have hf274 : fetch signImage s1 = some (.base (.ADDI a0 zero 1#12)) :=
    fetch_sign (i := 274) rfl rfl
  have h274 : Steps signImage s1 1 1 (((s.setReg t0 1#64).setReg a0 1#64).setPC (pcAt 275)) :=
    (step_addi hf274).of_state_eq (by
      simp only [s1, getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC',
        setReg_setPC, setPC_setPC]; congr 1)
  set s2 := ((s.setReg t0 1#64).setReg a0 1#64).setPC (pcAt 275)
  have hf275 : fetch signImage s2 = some (.base .ECALL) :=
    fetch_sign (i := 275) rfl rfl
  have ht0 : s2.getReg t0 = 1#64 := by
    simp only [s2, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have ha0 : s2.getReg a0 = 1#64 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have h12 : Steps signImage s 2 2 s2 := Steps.trans h273 h274
  rw [show fuel + 3 = (fuel + 1) + 2 by omega, Steps.execute h12 (fuel + 1),
      execute_halt fuel hf275 ht0]
  simp [ha0, Execution.charge]

/-! ### 4. Symbolic block accessor lemmas for `htLoop` (`idx 213..251`) -/

private theorem blkSignHtPreGrind_regs (s : MachineState) :
    let s1 := blkSignHtPreGrind.res.toState s
    let leaf := s.getReg s7 &&&
      (((1#64 : Word) <<< ((s.getReg s6).toNat % 64)) + 0xffffffffffffffff#64)
    let tree := s.getReg s7 >>> ((s.getReg s6).toNat % 64)
    s1.pc = pcAt IDX_procWotsGrind ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg ra = pcAt 229 ∧
    s1.getReg s4 = s.getReg s4 ∧
    s1.getReg s5 = leaf ∧
    s1.getReg s6 = s.getReg s6 ∧
    s1.getReg s7 = tree ∧
    s1.getReg s8 = s.getReg s8 ∧
    s1.getReg s9 = s.getReg s9 ∧
    s1.getReg s10 = ((tree <<< ((16#64 : Word).toNat % 64)) |||
      (s.getReg s9 <<< ((8#64 : Word).toNat % 64))) ∧
    s1.getReg a0 = leaf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtPreGrind_mem (s : MachineState) :
    let s1 := blkSignHtPreGrind.res.toState s
    let leaf := s.getReg s7 &&&
      (((1#64 : Word) <<< ((s.getReg s6).toNat % 64)) + 0xffffffffffffffff#64)
    s1.getMem 0x3368#64 = leaf ∧
    (∀ a : Word, a ≠ 0x3368#64 → s1.getMem a = s.getMem a) := by
  refine ⟨?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignHtPreGrind.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkSignHtPreGrind.res]
    rw [memEval_const_ne _ _ _ _ _ ha]; rfl

private theorem blkSignHtCallXmss_regs (s : MachineState) :
    (blkSignHtCallXmss.res.toState s).pc = pcAt IDX_procXmssTreeSign ∧
    (blkSignHtCallXmss.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkSignHtCallXmss.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkSignHtCallXmss.res.toState s).getReg sp = s.getReg sp ∧
    (blkSignHtCallXmss.res.toState s).getReg ra = pcAt 237 ∧
    (blkSignHtCallXmss.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkSignHtCallXmss.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkSignHtCallXmss.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkSignHtCallXmss.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkSignHtCallXmss.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkSignHtCallXmss.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkSignHtCallXmss.res.toState s).getReg s10 = s.getReg s10 ∧
    (blkSignHtCallXmss.res.toState s).getReg a0 = s.getReg s6 ∧
    (blkSignHtCallXmss.res.toState s).getReg a1 = 0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCallXmss_mem (s : MachineState) (l : Fin 5)
    (hs9 : s.getReg s9 = BitVec.ofNat 64 l.val) :
    (blkSignHtCallXmss.res.toState s).getMem (BitVec.ofNat 64 (0x3480 + 8 * l.val)) =
      s.getMem 0x3358#64 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x3480 + 8 * l.val) →
      (blkSignHtCallXmss.res.toState s).getMem a = s.getMem a) := by
  have haddr : BinOp.sll.eval (s.getReg s9) 3#64 + 13440#64 =
      BitVec.ofNat 64 (0x3480 + 8 * l.val) := by
    rw [hs9]; fin_cases l <;> decide
  refine ⟨?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignHtCallXmss.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x25 = s9 from rfl, haddr])]
    rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkSignHtCallXmss.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
      dsimp only [Addr.eval, E.eval]; rw [show Reg.x25 = s9 from rfl, haddr]
      exact fun heq => ha (BitVec.eq_of_toNat_eq heq))]
    rfl

private theorem blkSignHtCopyWots_regs (s : MachineState) :
    (blkSignHtCopyWots.res.toState s).pc = pcAt IDX_procMemcpyWords ∧
    (blkSignHtCopyWots.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkSignHtCopyWots.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkSignHtCopyWots.res.toState s).getReg sp = s.getReg sp ∧
    (blkSignHtCopyWots.res.toState s).getReg ra = pcAt 243 ∧
    (blkSignHtCopyWots.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkSignHtCopyWots.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkSignHtCopyWots.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkSignHtCopyWots.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkSignHtCopyWots.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkSignHtCopyWots.res.toState s).getReg a0 = s.getReg s8 ∧
    (blkSignHtCopyWots.res.toState s).getReg a1 = 0x3000#64 ∧
    (blkSignHtCopyWots.res.toState s).getReg a2 = 40#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCopyWots_mem (s : MachineState) :
    (blkSignHtCopyWots.res.toState s).getMem 0x3340#64 = s.getReg a0 ∧
    (blkSignHtCopyWots.res.toState s).getMem 0x3348#64 = s.getReg a1 ∧
    (∀ a : Word, a ≠ 0x3340#64 → a ≠ 0x3348#64 →
      (blkSignHtCopyWots.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, ?_, fun a h1 h2 => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignHtCopyWots.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignHtCopyWots.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignHtCopyWots.res]
    rw [memEval_const_ne _ _ _ _ _ h2, memEval_const_ne _ _ _ _ _ h1]; rfl

private theorem blkSignHtCopyAuth_regs (s : MachineState) :
    (blkSignHtCopyAuth.res.toState s).pc = pcAt IDX_procMemcpyWords ∧
    (blkSignHtCopyAuth.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkSignHtCopyAuth.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkSignHtCopyAuth.res.toState s).getReg sp = s.getReg sp ∧
    (blkSignHtCopyAuth.res.toState s).getReg ra = pcAt 248 ∧
    (blkSignHtCopyAuth.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkSignHtCopyAuth.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkSignHtCopyAuth.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkSignHtCopyAuth.res.toState s).getReg s8 = s.getReg s8 + 320#64 ∧
    (blkSignHtCopyAuth.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkSignHtCopyAuth.res.toState s).getReg a0 = s.getReg s8 + 320#64 ∧
    (blkSignHtCopyAuth.res.toState s).getReg a1 = 0x3140#64 ∧
    (blkSignHtCopyAuth.res.toState s).getReg a2 = (s.getReg s6 <<< ((1#64 : Word).toNat % 64)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCopyAuth_mem (s : MachineState) (a : Word) :
    (blkSignHtCopyAuth.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; rfl

private theorem blkSignHtNext_regs (s : MachineState) :
    (blkSignHtNext.res.toState s).pc = pcAt IDX_htLoop ∧
    (blkSignHtNext.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkSignHtNext.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkSignHtNext.res.toState s).getReg sp = s.getReg sp ∧
    (blkSignHtNext.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkSignHtNext.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkSignHtNext.res.toState s).getReg s8 = s.getReg s8 + (s.getReg s6 <<< ((4#64 : Word).toNat % 64)) ∧
    (blkSignHtNext.res.toState s).getReg s9 = s.getReg s9 + 1#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtNext_mem (s : MachineState) (a : Word) :
    (blkSignHtNext.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; rfl

/-! ### 5. Single hypertree layer refinement `exec_htLayerSign` (`idx 213..251`) -/

def S_HT_LAYER_MAX (hp : Nat) : Nat :=
  5 + blkSignHtPreGrind.res.steps + S_WOTS_GRIND_MAX + 1 +
  blkSignHtCallXmss.res.steps + S_XMSS_S_MAX hp +
  blkSignHtCopyWots.res.steps + (7 * 40 + 2) +
  blkSignHtCopyAuth.res.steps + (7 * (2 * hp) + 2) +
  blkSignHtNext.res.steps

def C_HT_LAYER_MAX (hp : Nat) : Nat :=
  5 + blkSignHtPreGrind.res.cycles + C_WOTS_GRIND_MAX + 1 +
  blkSignHtCallXmss.res.cycles + C_XMSS_S_MAX hp +
  blkSignHtCopyWots.res.cycles + (7 * 40 + 2) +
  blkSignHtCopyAuth.res.cycles + (7 * (2 * hp) + 2) +
  blkSignHtNext.res.cycles

private theorem bitvec_and_mask_eq (x hp : Nat) (_hx : x < 2 ^ 64) (hhp : hp ≤ 9) :
    (BitVec.ofNat 64 x &&& (((1#64 : Word) <<< ((BitVec.ofNat 64 hp).toNat % 64)) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (x % 2 ^ hp) := by
  have hsh : (BitVec.ofNat 64 hp).toNat % 64 = hp := by rw [BitVec.toNat_ofNat]; omega
  rw [hsh]
  have hpow : ((1#64 : Word) <<< hp) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hp - 1) := by
    have : hp = 0 ∨ hp = 1 ∨ hp = 2 ∨ hp = 3 ∨ hp = 4 ∨ hp = 5 ∨ hp = 6 ∨ hp = 7 ∨ hp = 8 ∨ hp = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hpow]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (i < hp) <;> simp

private theorem bitvec_ushr_eq_div (x hp : Nat) (hx : x < 2 ^ 64) (hhp : hp ≤ 9) :
    (BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 hp).toNat % 64)) = BitVec.ofNat 64 (x / 2 ^ hp) := by
  have hsh : (BitVec.ofNat 64 hp).toNat % 64 = hp := by rw [BitVec.toNat_ofNat]; omega
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self x (2 ^ hp)) hx)]

private theorem or_eq_add_pow16 (x y : Nat) (hy : y < 2 ^ 16) :
    (x * 2 ^ 16 ||| y) = x * 2 ^ 16 + y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases h : 16 ≤ i
  · have hy0 : y.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) h))
    have hpow : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
    have hdiv1 : (x * 2 ^ 16 + y) / 2 ^ i = x / 2 ^ (i - 16) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm x (2 ^ 16),
        Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hy, Nat.add_zero]
    have hdiv2 : (x * 2 ^ 16) / 2 ^ i = x / 2 ^ (i - 16) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
    rw [hy0]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, hdiv2, Bool.or_false]
  · have hpow : 2 ^ 16 = 2 ^ i * 2 ^ (16 - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv1 : (x * 2 ^ 16 + y) / 2 ^ i = x * 2 ^ (16 - i) + y / 2 ^ i := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (x * 2 ^ i) (2 ^ (16 - i)),
        Nat.mul_comm x (2 ^ i), ← Nat.mul_assoc, Nat.mul_comm (2 ^ (16 - i)) (2 ^ i),
        Nat.mul_assoc (2 ^ i) (2 ^ (16 - i)) x, Nat.mul_add_div (by positivity), Nat.mul_comm]
    have hdiv2 : (x * 2 ^ 16) / 2 ^ i = x * 2 ^ (16 - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (x * 2 ^ i) (2 ^ (16 - i)),
        Nat.mul_comm x (2 ^ i), ← Nat.mul_assoc, Nat.mul_comm (2 ^ (16 - i)) (2 ^ i),
        Nat.mul_assoc (2 ^ i) (2 ^ (16 - i)) x, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_comm]
    have heven : 2 ∣ 2 ^ (16 - i) := by
      refine ⟨2 ^ (16 - i - 1), ?_⟩
      conv_lhs => rw [show 16 - i = (16 - i - 1) + 1 by omega]
      rw [Nat.pow_succ']
    have hm2 : (x * 2 ^ (16 - i)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right heven x)
    have hand1 : ∀ m : Nat, (1 &&& m) = m % 2 := fun m => by
      rw [Nat.and_comm, Nat.and_one_is_mod]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, hdiv2, hand1]
    rw [Nat.add_mod, hm2, Nat.zero_add, Nat.mod_mod]
    simp

private theorem layer_w0Base_eq (l : Fin 5) (treeIdx : Nat) (htree : treeIdx < 2 ^ 43) :
    ((BitVec.ofNat 64 treeIdx <<< ((16#64 : Word).toNat % 64)) |||
      (BitVec.ofNat 64 l.val <<< ((8#64 : Word).toNat % 64))) =
      w0Base l treeIdx := by
  have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have h8 : (8#64 : Word).toNat % 64 = 8 := rfl
  rw [h16, h8]
  unfold w0Base
  have htmod : treeIdx % 2 ^ 48 = treeIdx := Nat.mod_eq_of_lt (by omega)
  have hlt_l : l.val < 5 := l.isLt
  rw [htmod]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 treeIdx <<< 16).toNat = treeIdx * 2 ^ 16 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : treeIdx < 2 ^ 64),
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 64 l.val <<< 8).toNat = l.val * 2 ^ 8 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.val < 2 ^ 64),
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_or, h1, h2, or_eq_add_pow16 treeIdx (l.val * 2 ^ 8) (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Exact refinement of one `htLoop` iteration (`idx 213..251`) matching `W3.Spec.htLayerSign`. -/
theorem exec_htLayerSign {α : Type} (l : Fin 5) (remPos dst : Nat)
    (sk : SecretKey) (curRoot : Bytes 16)
    (hremPos : remPos < 2 ^ 43)
    (hdst_al : dst % 8 = 0)
    (hdst_lo : ADDR_SIGNATURE + OFF_HT_L0 ≤ dst)
    (hdst_hi : dst + layerNodeBytes (layerHeight l) ≤ 0x0FD0)
    (s : MachineState) (fuel : Nat)
    (k : Execution → α) (cont : (Option (Bytes 16 × LayerSig (layerHeight l)) × Nat) → OracleComp HashSpec α)
    (hpc : s.pc = pcAt IDX_htLoop)
    (hsp_lo : 0xF00000 + 48 * (layerHeight l) + 32 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs4 : s.getReg s4 = 5#64)
    (hs7 : s.getReg s7 = BitVec.ofNat 64 remPos)
    (hs8 : s.getReg s8 = BitVec.ofNat 64 dst)
    (hs9 : s.getReg s9 = BitVec.ofNat 64 l.val)
    (hsk : SkLoaded sk s)
    (hmr0 : s.getMem 0x3340#64 = lo64 curRoot)
    (hmr1 : s.getMem 0x3348#64 = hi64 curRoot)
    (hcont : ∀ (res : Option (Bytes 16 × LayerSig (layerHeight l)) × Nat)
      (st : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' → cyc ≤ C_HT_LAYER_MAX (layerHeight l) →
      (match res.1 with
       | none => st.pc = pcAt IDX_haltFail
       | some (nextRoot, lsig) =>
         st.pc = pcAt IDX_htLoop ∧
         st.getReg sp = s.getReg sp ∧
         st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
         st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
         st.getReg s4 = 5#64 ∧
         st.getReg s7 = BitVec.ofNat 64 (remPos / 2 ^ (layerHeight l)) ∧
         st.getReg s8 = BitVec.ofNat 64 (dst + layerNodeBytes (layerHeight l)) ∧
         st.getReg s9 = BitVec.ofNat 64 (l.val + 1) ∧
         st.getMem 0x3340#64 = lo64 nextRoot ∧
         st.getMem 0x3348#64 = hi64 nextRoot ∧
         SkLoaded sk st ∧
         LayerNodesLoaded dst lsig st ∧
         st.getMem (BitVec.ofNat 64 (0x3480 + 8 * l.val)) = lsig.wotsCtr.zeroExtend 64 ∧
         st.getMem 0x3318#64 = s.getMem 0x3318#64 ∧
         (∀ j : Fin 5, j.val < l.val →
           st.getMem (BitVec.ofNat 64 (0x3480 + 8 * j.val)) =
             s.getMem (BitVec.ofNat 64 (0x3480 + 8 * j.val))) ∧
         (∀ a : Word, a.toNat < dst → st.getMem a = s.getMem a)) →
      (fun r => k (r.charge cyc res.2)) <$> Riscv.execute signImage fuel' st = cont res) :
    k <$> Riscv.execute signImage (fuel + S_HT_LAYER_MAX (layerHeight l)) s =
      htLayerSign l (layerHeight l) (remPos / 2 ^ (layerHeight l)) (remPos % 2 ^ (layerHeight l)) sk curRoot >>= cont := by
  let hp := layerHeight l
  have hhp_le9 : hp ≤ 9 := by dsimp only [hp]; fin_cases l <;> decide
  have hhp_ge8 : 8 ≤ hp := by dsimp only [hp]; fin_cases l <;> decide
  have hremPos64 : remPos < 2 ^ 64 := lt_trans hremPos (by decide)
  have htree_lt43 : remPos / 2 ^ hp < 2 ^ 43 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
  have hleaf_lt9 : remPos % 2 ^ hp < 2 ^ 9 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) hhp_le9)
  have hleaf_lt16 : remPos % 2 ^ hp < 2 ^ 16 := lt_trans hleaf_lt9 (by decide)
  -- Phase 1: idx 213..217 -> pcAt IDX_htHpOk with s6 = hp
  have hf213 : fetch signImage s = some (.base (.BEQ s9 s4 0x9C#13)) :=
    fetch_sign (i := IDX_htLoop) hpc rfl
  have hs9_ne_s4 : s.getReg s9 ≠ s.getReg s4 := by
    rw [hs9, hs4]; fin_cases l <;> decide
  have h213 : Steps signImage s 1 1 (s.setPC (pcAt 214)) :=
    (step_beq_not_taken hf213 hs9_ne_s4).of_state_eq (by rw [hpc]; congr 1)
  have hphase1 : ∃ s_hp n1, n1 ≤ 5 ∧ Steps signImage s n1 n1 s_hp ∧
      s_hp.pc = pcAt IDX_htHpOk ∧
      s_hp.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      s_hp.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      s_hp.getReg sp = s.getReg sp ∧
      s_hp.getReg s4 = 5#64 ∧
      s_hp.getReg s6 = BitVec.ofNat 64 hp ∧
      s_hp.getReg s7 = BitVec.ofNat 64 remPos ∧
      s_hp.getReg s8 = BitVec.ofNat 64 dst ∧
      s_hp.getReg s9 = BitVec.ofNat 64 l.val ∧
      (∀ a : Word, s_hp.getMem a = s.getMem a) := by
    set sa := s.setPC (pcAt 214)
    have hf214 : fetch signImage sa = some (.base (.ADDI s6 zero 9#12)) :=
      fetch_sign (i := 214) rfl rfl
    have h214 : Steps signImage sa 1 1 ((sa.setReg s6 9#64).setPC (pcAt 215)) :=
      (step_addi hf214).of_state_eq (by
        simp only [sa, getReg_zero, BitVec.zero_add, pc_setPC']; congr 1)
    set sb := (sa.setReg s6 9#64).setPC (pcAt 215)
    have hf215 : fetch signImage sb = some (.base (.ADDI t0 zero 3#12)) :=
      fetch_sign (i := 215) rfl rfl
    have h215 : Steps signImage sb 1 1 ((sb.setReg t0 3#64).setPC (pcAt 216)) :=
      (step_addi hf215).of_state_eq (by
        simp only [sb, getReg_zero, BitVec.zero_add, pc_setPC']; congr 1)
    set sc := (sb.setReg t0 3#64).setPC (pcAt 216)
    have hf216 : fetch signImage sc = some (.base (.BLTU s9 t0 8#13)) :=
      fetch_sign (i := 216) rfl rfl
    have hsc_s9 : sc.getReg s9 = BitVec.ofNat 64 l.val := by
      simp only [sc, sb, sa, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs9]
    have hsc_t0 : sc.getReg t0 = 3#64 := by
      simp only [sc, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    by_cases hl3 : l.val < 3
    · have hl_lt : l.val < 5 := l.isLt
      have hhp9 : hp = 9 := by
        dsimp only [hp]; rcases l with ⟨v, hv⟩; dsimp only at hl3
        match v with | 0 | 1 | 2 => rfl | 3 | 4 => omega
      have hblt : BitVec.ult (sc.getReg s9) (sc.getReg t0) = true := by
        rw [hsc_s9, hsc_t0]; simp [BitVec.ult]; omega
      have h216 : Steps signImage sc 1 1 (sc.setPC (pcAt IDX_htHpOk)) :=
        (step_bltu_taken hf216 hblt).of_state_eq (by congr 1)
      refine ⟨sc.setPC (pcAt IDX_htHpOk), 4, by omega,
        Steps.of_eq (Steps.trans h213 (Steps.trans h214 (Steps.trans h215 h216))) (by omega) (by omega),
        rfl,
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hgp],
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs11],
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC],
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs4],
        by rw [hhp9]; simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_eq (by decide)],
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs7],
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs8],
        by simp only [sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs9],
        fun a => by simp only [sc, sb, sa, getMem_setPC, getMem_setReg]⟩
    · have hl_lt : l.val < 5 := l.isLt
      have hhp8 : hp = 8 := by
        dsimp only [hp]; rcases l with ⟨v, hv⟩; dsimp only at hl3
        match v with | 0 | 1 | 2 => omega | 3 | 4 => rfl
      have hnb : BitVec.ult (sc.getReg s9) (sc.getReg t0) = false := by
        rw [hsc_s9, hsc_t0]; simp [BitVec.ult]; omega
      have h216 : Steps signImage sc 1 1 (sc.setPC (pcAt 217)) :=
        (step_bltu_not_taken hf216 hnb).of_state_eq (by congr 1)
      set sd := sc.setPC (pcAt 217)
      have hf217 : fetch signImage sd = some (.base (.ADDI s6 zero 8#12)) :=
        fetch_sign (i := 217) rfl rfl
      have h217 : Steps signImage sd 1 1 ((sd.setReg s6 8#64).setPC (pcAt IDX_htHpOk)) :=
        (step_addi hf217).of_state_eq (by
          simp only [sd, getReg_zero, BitVec.zero_add, pc_setPC']; congr 1)
      refine ⟨(sd.setReg s6 8#64).setPC (pcAt IDX_htHpOk), 5, by omega,
        Steps.of_eq (Steps.trans h213 (Steps.trans h214 (Steps.trans h215 (Steps.trans h216 h217)))) (by omega) (by omega),
        rfl,
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hgp],
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs11],
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC],
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs4],
        by rw [hhp8]; simp only [getReg_setPC]; rw [getReg_setReg_eq (by decide)],
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs7],
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs8],
        by simp only [sd, sc, sb, sa, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs9],
        fun a => by simp only [sd, sc, sb, sa, getMem_setPC, getMem_setReg]⟩
  rcases hphase1 with ⟨s1, n1, hn1, hstep1, h1_pc, h1_gp, h1_s11, h1_sp, h1_s4, h1_s6,
    h1_s7, h1_s8, h1_s9, h1_mem⟩
  -- Phase 2: blkSignHtPreGrind -> procWotsGrind
  have hblkPre := (pathRun_sound cfgNA signImage (pcAt IDX_procWotsGrind) s1 20 (pcAt IDX_htHpOk)
    stGpS11 blkSignHtPreGrind.res blkSignHtPreGrind (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s1 (pcAt IDX_htHpOk) h1_pc h1_gp h1_s11] at hblkPre
  set s2 := blkSignHtPreGrind.res.toState s1
  have hr2 := blkSignHtPreGrind_regs s1
  have hm2 := blkSignHtPreGrind_mem s1
  have hs2_s5 : s2.getReg s5 = BitVec.ofNat 64 (remPos % 2 ^ hp) := by
    rw [hr2.2.2.2.2.2.2.1, h1_s7, h1_s6]; exact bitvec_and_mask_eq remPos hp hremPos64 hhp_le9
  have hs2_a0 : s2.getReg a0 = BitVec.ofNat 64 (remPos % 2 ^ hp) := by
    rw [hr2.2.2.2.2.2.2.2.2.2.2.2.2, h1_s7, h1_s6]; exact bitvec_and_mask_eq remPos hp hremPos64 hhp_le9
  have hs2_s7 : s2.getReg s7 = BitVec.ofNat 64 (remPos / 2 ^ hp) := by
    rw [hr2.2.2.2.2.2.2.2.2.1, h1_s7, h1_s6]; exact bitvec_ushr_eq_div remPos hp hremPos64 hhp_le9
  have hs2_s10 : s2.getReg s10 = w0Base l (remPos / 2 ^ hp) := by
    rw [hr2.2.2.2.2.2.2.2.2.2.2.2.1, h1_s7, h1_s6, h1_s9, bitvec_ushr_eq_div remPos hp hremPos64 hhp_le9]
    exact layer_w0Base_eq l (remPos / 2 ^ hp) htree_lt43
  have hs2_tLeaf : s2.getMem 0x3368#64 = BitVec.ofNat 64 (remPos % 2 ^ hp) := by
    rw [hm2.1, h1_s7, h1_s6]; exact bitvec_and_mask_eq remPos hp hremPos64 hhp_le9
  have hs2_mem_ne : ∀ a : Word, a ≠ 0x3368#64 → s2.getMem a = s.getMem a := fun a ha =>
    (hm2.2 a ha).trans (h1_mem a)
  have hstep12 := Steps.trans hstep1 hblkPre
  -- Rewrite htLayerSign and step to procWotsGrind
  unfold htLayerSign
  simp only [bind_assoc]
  let fuel_g := fuel + (S_HT_LAYER_MAX hp - n1 - blkSignHtPreGrind.res.steps - S_WOTS_GRIND_MAX)
  have hfuel_split : fuel + S_HT_LAYER_MAX hp = (fuel_g + S_WOTS_GRIND_MAX) + (n1 + blkSignHtPreGrind.res.steps) := by
    dsimp only [fuel_g]; unfold S_HT_LAYER_MAX; omega
  rw [hfuel_split, SignHt.map_execute_steps hstep12]
  -- Phase 3: exec_wotsGrind
  exact exec_wotsGrind l (remPos / 2 ^ hp) (remPos % 2 ^ hp) curRoot hleaf_lt16 s2 fuel_g
    (fun r => k (r.charge (n1 + blkSignHtPreGrind.res.cycles) 0)) _
    hr2.1 hr2.2.1 hr2.2.2.1 hs2_s10 hs2_a0
    (by rw [hr2.2.2.2.2.1]; decide)
    (by rw [hs2_mem_ne 0x3340#64 (by decide)]; exact hmr0)
    (by rw [hs2_mem_ne 0x3348#64 (by decide)]; exact hmr1)
    (fun res3 s3 fuel3 cyc3 hfuel3 hcyc3 h3_pc h3_cs h3_mem h3_res => by
      have hch3 : (fun r : Execution => k ((r.charge cyc3 res3.2).charge (n1 + blkSignHtPreGrind.res.cycles) 0)) =
          (fun r : Execution => k (r.charge (n1 + blkSignHtPreGrind.res.cycles + cyc3) res3.2)) := by
        funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
      rw [hch3]
      have hs3_pc : s3.pc = pcAt 229 := by rw [h3_pc, hr2.2.2.2.2.1]
      have hf229 : fetch signImage s3 = some (.base (.BEQ a0 zero 0xB0#13)) :=
        fetch_sign (i := 229) hs3_pc rfl
      cases hres3 : res3.1 with
      | none =>
        rw [hres3] at h3_res; simp only [pure_bind]
        have h229 : Steps signImage s3 1 1 (s3.setPC (pcAt IDX_haltFail)) :=
          (step_beq_taken hf229 (by rw [h3_res, getReg_zero])).of_state_eq
            (by rw [hs3_pc]; congr 1)
        have hfuel3' : fuel3 = (fuel3 - 1) + 1 := by
          dsimp only [fuel_g] at hfuel3; unfold S_HT_LAYER_MAX at hfuel3; omega
        rw [hfuel3', SignHt.map_execute_steps h229]
        have hch3f : (fun r : Execution => k ((r.charge 1 0).charge (n1 + blkSignHtPreGrind.res.cycles + cyc3) res3.2)) =
            (fun r : Execution => k (r.charge (n1 + blkSignHtPreGrind.res.cycles + cyc3 + 1) res3.2)) := by
          funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
        rw [hch3f]
        exact hcont (none, res3.2) (s3.setPC (pcAt IDX_haltFail)) (fuel3 - 1)
          (n1 + blkSignHtPreGrind.res.cycles + cyc3 + 1)
          (by dsimp only [fuel_g] at hfuel3; unfold S_HT_LAYER_MAX at hfuel3; omega)
          (by unfold C_HT_LAYER_MAX; omega) rfl
      | some p3 =>
        rcases p3 with ⟨wotsCtr, dig⟩
        rw [hres3] at h3_res; simp only [bind_assoc]
        rcases h3_res with ⟨h3_a0, h3_ctr, h3_digs⟩
        have h229 : Steps signImage s3 1 1 (s3.setPC (pcAt 230)) :=
          (step_beq_not_taken hf229 (by rw [h3_a0, getReg_zero]; decide)).of_state_eq
            (by rw [hs3_pc]; congr 1)
        set s3b := s3.setPC (pcAt 230)
        -- Callee-saved regs preserved across procWotsGrind
        have hs3_sp : s3.getReg sp = s.getReg sp := h3_cs.1.trans (hr2.2.2.2.1.trans h1_sp)
        have hs3_gp : s3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h3_cs.2.1.trans hr2.2.1
        have hs3_s11 : s3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
          h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.1
        have hs3_s4 : s3.getReg s4 = 5#64 :=
          h3_cs.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.1.trans h1_s4)
        have hs3_s5 : s3.getReg s5 = BitVec.ofNat 64 (remPos % 2 ^ hp) :=
          h3_cs.2.2.2.2.2.2.2.1.trans hs2_s5
        have hs3_s6 : s3.getReg s6 = BitVec.ofNat 64 hp :=
          h3_cs.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.1.trans h1_s6)
        have hs3_s7 : s3.getReg s7 = BitVec.ofNat 64 (remPos / 2 ^ hp) :=
          h3_cs.2.2.2.2.2.2.2.2.2.1.trans hs2_s7
        have hs3_s8 : s3.getReg s8 = BitVec.ofNat 64 dst :=
          h3_cs.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.1.trans h1_s8)
        have hs3_s9 : s3.getReg s9 = BitVec.ofNat 64 l.val :=
          h3_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.1.trans h1_s9)
        have hs3_s10 : s3.getReg s10 = w0Base l (remPos / 2 ^ hp) :=
          h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs2_s10
        -- Phase 4: blkSignHtCallXmss (230 -> procXmssTreeSign), saves wotsCtr to 0x3480 + 8*l
        have hblkXmss := (pathRun_sound cfgNA signImage (pcAt IDX_procXmssTreeSign) s3b 15
          (pcAt 230) stGpS11 blkSignHtCallXmss.res blkSignHtCallXmss (by
            simp only [blkSignHtCallXmss.res, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq, Oblig.holds, Addr.eval, E.eval]
            have : s3b.getReg s9 = BitVec.ofNat 64 l.val := by simp [s3b, hs3_s9]
            rw [show Reg.x25 = s9 from rfl, this]; fin_cases l <;> decide)).1
        rw [stGpS11_toState_eq s3b (pcAt 230) rfl
          (by simp [s3b, hs3_gp]) (by simp [s3b, hs3_s11])] at hblkXmss
        set s4st := blkSignHtCallXmss.res.toState s3b
        have hr4 := blkSignHtCallXmss_regs s3b
        have hm4 := blkSignHtCallXmss_mem s3b l (by simp [s3b, hs3_s9])
        have hstep34 := Steps.trans h229 hblkXmss
        have hfuel34 : fuel3 = (fuel3 - 1 - blkSignHtCallXmss.res.steps) +
            (1 + blkSignHtCallXmss.res.steps) := by
          dsimp only [fuel_g] at hfuel3; unfold S_HT_LAYER_MAX at hfuel3; omega
        rw [hfuel34, SignHt.map_execute_steps hstep34]
        let fuel4 := fuel3 - 1 - blkSignHtCallXmss.res.steps
        -- Phase 5: exec_xmssTreeSign
        have hs4_sk : SkLoaded sk s4st := by
          have h0 : s4st.getMem 0x20#64 = s.getMem 0x20#64 :=
            (hm4.2 0x20#64 (by fin_cases l <;> decide)).trans ((h3_mem 0x20#64 (by unfold OutsideGrindMem; decide)).trans (hs2_mem_ne 0x20#64 (by decide)))
          have h1 : s4st.getMem 0x28#64 = s.getMem 0x28#64 :=
            (hm4.2 0x28#64 (by fin_cases l <;> decide)).trans ((h3_mem 0x28#64 (by unfold OutsideGrindMem; decide)).trans (hs2_mem_ne 0x28#64 (by decide)))
          have h2 : s4st.getMem 0x30#64 = s.getMem 0x30#64 :=
            (hm4.2 0x30#64 (by fin_cases l <;> decide)).trans ((h3_mem 0x30#64 (by unfold OutsideGrindMem; decide)).trans (hs2_mem_ne 0x30#64 (by decide)))
          have h3' : s4st.getMem 0x38#64 = s.getMem 0x38#64 :=
            (hm4.2 0x38#64 (by fin_cases l <;> decide)).trans ((h3_mem 0x38#64 (by unfold OutsideGrindMem; decide)).trans (hs2_mem_ne 0x38#64 (by decide)))
          exact ⟨h0.trans hsk.1, h1.trans hsk.2.1, h2.trans hsk.2.2.1, h3'.trans hsk.2.2.2⟩
        have hs4_digs : WotsDigitsMem (wotsDigit dig) s4st :=
          WotsDigitsMem_of_mem_eq (WotsDigitsLoaded_to_Mem h3_digs) (fun a hlo hhi =>
            hm4.2 a (by
              fin_cases l <;> (intro heq; have ht := congrArg BitVec.toNat heq; simp at ht; omega)))
        have hs4_tLeaf : s4st.getMem 0x3368#64 = BitVec.ofNat 64 (remPos % 2 ^ hp) :=
          (hm4.2 0x3368#64 (by fin_cases l <;> decide)).trans
            ((h3_mem 0x3368#64 (by unfold OutsideGrindMem; decide)).trans hs2_tLeaf)
        exact exec_xmssTreeSign l (remPos / 2 ^ hp) (remPos % 2 ^ hp) sk (wotsDigit dig)
          hleaf_lt9 hp 0 s4st fuel4
          (fun r => k ((r.charge (1 + blkSignHtCallXmss.res.cycles) 0).charge
            (n1 + blkSignHtPreGrind.res.cycles + cyc3) res3.2)) _
          hhp_le9 (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hhp_le9; omega) (Nat.zero_mod _)
          (by dsimp only [fuel4, fuel_g] at hfuel3 ⊢; unfold S_HT_LAYER_MAX at hfuel3; omega)
          hr4.1
          (by rw [hr4.2.2.2.1]; simp only [s3b, getReg_setPC]; rw [hs3_sp]; exact hsp_lo)
          (by rw [hr4.2.2.2.1]; simp only [s3b, getReg_setPC]; rw [hs3_sp]; exact hsp_hi)
          (by rw [hr4.2.2.2.1]; simp only [s3b, getReg_setPC]; rw [hs3_sp]; exact hsp_al)
          hr4.2.1 hr4.2.2.1
          (by rw [hr4.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s10)
          (by rw [hr4.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s6)
          hr4.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by rw [hr4.2.2.2.2.1]; decide)
          hs4_sk hs4_tLeaf hs4_digs
          (fun root auth sigOpt s5 steps5 cyc5 hsteps5 hcyc5 h5_pc h5_a0 h5_a1
            h5_cs h5_harv h5_mem _ => by
            rcases h5_harv ⟨Nat.zero_le _, by simpa using Nat.mod_lt remPos (by positivity : 0 < 2 ^ hp)⟩ with
              ⟨h5_auth, wsig, hsig_eq, h5_wsig⟩
            subst hsig_eq
            simp only [Option.getD_some, pure_bind]
            -- Flatten charge
            have hch5 : (fun r : Execution => k (((r.charge cyc5 (xmssTreeCompressions hp)).charge
                (1 + blkSignHtCallXmss.res.cycles) 0).charge
                (n1 + blkSignHtPreGrind.res.cycles + cyc3) res3.2)) =
                (fun r : Execution => k (r.charge
                  (n1 + blkSignHtPreGrind.res.cycles + cyc3 + 1 + blkSignHtCallXmss.res.cycles + cyc5)
                  (res3.2 + xmssTreeCompressions hp))) := by
              funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
            rw [hch5]
            have hs5_pc : s5.pc = pcAt 237 := by rw [h5_pc, hr4.2.2.2.2.1]
            have hs5_sp : s5.getReg sp = s.getReg sp := by
              rw [h5_cs.1, hr4.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_sp
            have hs5_gp : s5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1.trans hr4.2.1
            have hs5_s11 : s5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
              h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr4.2.2.1
            have hs5_s4 : s5.getReg s4 = 5#64 := by
              rw [h5_cs.2.2.2.2.2.2.1, hr4.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s4
            have hs5_s6 : s5.getReg s6 = BitVec.ofNat 64 hp := by
              rw [h5_cs.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s6
            have hs5_s7 : s5.getReg s7 = BitVec.ofNat 64 (remPos / 2 ^ hp) := by
              rw [h5_cs.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s7
            have hs5_s8 : s5.getReg s8 = BitVec.ofNat 64 dst := by
              rw [h5_cs.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s8
            have hs5_s9 : s5.getReg s9 = BitVec.ofNat 64 l.val := by
              rw [h5_cs.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.1]; simp only [s3b, getReg_setPC]; exact hs3_s9
            -- Phase 6: blkSignHtCopyWots -> procMemcpyWords (40 words: 0x3000 -> dst)
            have hblkCW := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyWords) s5 15
              (pcAt 237) stGpS11 blkSignHtCopyWots.res blkSignHtCopyWots (by intro _ h; cases h)).1
            rw [stGpS11_toState_eq s5 (pcAt 237) hs5_pc hs5_gp hs5_s11] at hblkCW
            set s6st := blkSignHtCopyWots.res.toState s5
            have hr6 := blkSignHtCopyWots_regs s5
            have hm6 := blkSignHtCopyWots_mem s5
            have hdst_toNat : (BitVec.ofNat 64 dst).toNat = dst := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have h6_a0 : s6st.getReg a0 = BitVec.ofNat 64 dst := hr6.2.2.2.2.2.2.2.2.2.2.1.trans hs5_s8
            have hcopyW := procMemcpyWords_spec codeAt_sign_memcpyWords 40 s6st
              hr6.1 hr6.2.2.2.2.2.2.2.2.2.2.2.2
              (by rw [h6_a0, hdst_toNat]; exact hdst_al)
              (by rw [hr6.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
              (by rw [h6_a0, hdst_toNat]; unfold MEMORY_BYTES; omega)
              (by rw [hr6.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
              (Or.inl (by rw [h6_a0, hdst_toNat, hr6.2.2.2.2.2.2.2.2.2.2.2.1]; change dst + 8 * 40 ≤ 0x3000; omega))
              (by rw [hr6.2.2.2.2.1]; decide)
            rcases hcopyW with ⟨s7st, hstepW, h7_pc, h7_regs, h7_in, h7_out⟩
            -- Phase 7: blkSignHtCopyAuth -> procMemcpyWords (2*hp words: 0x3140 -> dst + 320)
            have hs7_pc : s7st.pc = pcAt 243 := by rw [h7_pc, hr6.2.2.2.2.1]
            have hs7_gp : s7st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
              (h7_regs gp (by decide) (by decide) (by decide) (by decide)).trans hr6.2.1
            have hs7_s11 : s7st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
              (h7_regs s11 (by decide) (by decide) (by decide) (by decide)).trans hr6.2.2.1
            have hs7_s8 : s7st.getReg s8 = BitVec.ofNat 64 dst :=
              (h7_regs s8 (by decide) (by decide) (by decide) (by decide)).trans (hr6.2.2.2.2.2.2.2.2.1.trans hs5_s8)
            have hs7_s6 : s7st.getReg s6 = BitVec.ofNat 64 hp :=
              (h7_regs s6 (by decide) (by decide) (by decide) (by decide)).trans (hr6.2.2.2.2.2.2.1.trans hs5_s6)
            have hblkCA := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyWords) s7st 15
              (pcAt 243) stGpS11 blkSignHtCopyAuth.res blkSignHtCopyAuth (by intro _ h; cases h)).1
            rw [stGpS11_toState_eq s7st (pcAt 243) hs7_pc hs7_gp hs7_s11] at hblkCA
            set s8st := blkSignHtCopyAuth.res.toState s7st
            have hr8 := blkSignHtCopyAuth_regs s7st
            have hdst320 : BitVec.ofNat 64 dst + 320#64 = BitVec.ofNat 64 (dst + 320) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              exact (Nat.mod_eq_of_lt (by omega)).symm
            have hdst320_toNat : (BitVec.ofNat 64 (dst + 320)).toNat = dst + 320 := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have h2hp : BitVec.ofNat 64 hp <<< ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (2 * hp) := by
              change BitVec.ofNat 64 hp <<< 1 = _
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
            have h8_a0 : s8st.getReg a0 = BitVec.ofNat 64 (dst + 320) := by
              rw [hr8.2.2.2.2.2.2.2.2.2.2.1, hs7_s8, hdst320]
            have hcopyA := procMemcpyWords_spec codeAt_sign_memcpyWords (2 * hp) s8st
              hr8.1
              (by rw [hr8.2.2.2.2.2.2.2.2.2.2.2.2, hs7_s6, h2hp])
              (by rw [h8_a0, hdst320_toNat]; omega)
              (by rw [hr8.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
              (by rw [h8_a0, hdst320_toNat]; unfold MEMORY_BYTES; omega)
              (by rw [hr8.2.2.2.2.2.2.2.2.2.2.2.1]; unfold MEMORY_BYTES; change 0x3140 + 8 * (2 * hp) ≤ 2 ^ 24; omega)
              (Or.inl (by rw [h8_a0, hdst320_toNat, hr8.2.2.2.2.2.2.2.2.2.2.2.1]; change dst + 320 + 8 * (2 * hp) ≤ 0x3140; omega))
              (by rw [hr8.2.2.2.2.1]; decide)
            rcases hcopyA with ⟨s9st, hstepA, h9_pc, h9_regs, h9_in, h9_out⟩
            -- Phase 8: blkSignHtNext (248 -> IDX_htLoop)
            have hs9_pc : s9st.pc = pcAt 248 := by rw [h9_pc, hr8.2.2.2.2.1]
            have hs9_gp : s9st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
              (h9_regs gp (by decide) (by decide) (by decide) (by decide)).trans hr8.2.1
            have hs9_s11 : s9st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
              (h9_regs s11 (by decide) (by decide) (by decide) (by decide)).trans hr8.2.2.1
            have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_htLoop) s9st 10
              (pcAt 248) stGpS11 blkSignHtNext.res blkSignHtNext (by intro _ h; cases h)).1
            rw [stGpS11_toState_eq s9st (pcAt 248) hs9_pc hs9_gp hs9_s11] at hblkN
            set sEnd := blkSignHtNext.res.toState s9st
            have hrE := blkSignHtNext_regs s9st
            have htailSteps := Steps.trans (Steps.trans (Steps.trans (Steps.trans hblkCW hstepW) hblkCA) hstepA) hblkN
            let tailS := blkSignHtCopyWots.res.steps + (7 * 40 + 2) + blkSignHtCopyAuth.res.steps +
              (7 * (2 * hp) + 2) + blkSignHtNext.res.steps
            let tailC := blkSignHtCopyWots.res.cycles + (7 * 40 + 2) + blkSignHtCopyAuth.res.cycles +
              (7 * (2 * hp) + 2) + blkSignHtNext.res.cycles
            have hfuel5_split : fuel4 - steps5 = (fuel4 - steps5 - tailS) + tailS := by
              dsimp only [tailS, fuel4, fuel_g] at hfuel3 hsteps5 ⊢
              unfold S_HT_LAYER_MAX at hfuel3; omega
            rw [hfuel5_split, SignHt.map_execute_steps htailSteps]
            have hchE : (fun r : Execution => k ((r.charge tailC 0).charge
                (n1 + blkSignHtPreGrind.res.cycles + cyc3 + 1 + blkSignHtCallXmss.res.cycles + cyc5)
                (res3.2 + xmssTreeCompressions hp))) =
                (fun r : Execution => k (r.charge
                  (n1 + blkSignHtPreGrind.res.cycles + cyc3 + 1 + blkSignHtCallXmss.res.cycles + cyc5 + tailC)
                  (res3.2 + xmssTreeCompressions hp))) := by
              funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
            rw [hchE]
            -- Prove memory preservation helper from s5 -> sEnd for addresses outside [dst, dst+layerNodeBytes hp) and ≠ 0x3340/0x3348
            have hmem_s5_sEnd : ∀ a : Word,
                (a.toNat < dst ∨ dst + layerNodeBytes hp ≤ a.toNat) →
                a ≠ 0x3340#64 → a ≠ 0x3348#64 →
                sEnd.getMem a = s5.getMem a := by
              intro a ha h40 h48
              have hnb : layerNodeBytes hp = 320 + 16 * hp := by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
              have hneA : a.toNat < dst + 320 ∨ dst + 320 + 8 * (2 * hp) ≤ a.toNat := by omega
              have hneW : a.toNat < dst ∨ dst + 8 * 40 ≤ a.toNat := by omega
              rw [blkSignHtNext_mem,
                  h9_out a (by rw [h8_a0, hdst320_toNat]; exact hneA),
                  blkSignHtCopyAuth_mem,
                  h7_out a (by rw [h6_a0, hdst_toNat]; exact hneW),
                  hm6.2.2 a h40 h48]
            -- Prove LayerNodesLoaded dst ⟨wotsCtr, wsig, auth⟩ sEnd
            have hlayer_loaded : LayerNodesLoaded dst ⟨wotsCtr, wsig, auth⟩ sEnd := by
              have hnb : layerNodeBytes hp = 320 + 16 * hp := by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
              constructor
              · intro j
                have h2j : 2 * j.val < 40 := by omega
                have h2j1 : 2 * j.val + 1 < 40 := by omega
                have hlo_addr : s6st.getReg a0 + BitVec.ofNat 64 (8 * (2 * j.val)) =
                    BitVec.ofNat 64 (dst + 16 * j.val) := by
                  rw [h6_a0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hhi_addr : s6st.getReg a0 + BitVec.ofNat 64 (8 * (2 * j.val + 1)) =
                    BitVec.ofNat 64 (dst + 16 * j.val + 8) := by
                  rw [h6_a0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hsrc_lo : s6st.getReg a1 + BitVec.ofNat 64 (8 * (2 * j.val)) =
                    BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val) := by
                  rw [hr6.2.2.2.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
                  unfold SIGN_SCRATCH_BASE; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hsrc_hi : s6st.getReg a1 + BitVec.ofNat 64 (8 * (2 * j.val + 1)) =
                    BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8) := by
                  rw [hr6.2.2.2.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
                  unfold SIGN_SCRATCH_BASE; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                constructor
                · rw [blkSignHtNext_mem,
                      h9_out _ (Or.inl (by rw [h8_a0, hdst320_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
                      blkSignHtCopyAuth_mem, ← hlo_addr, h7_in (2 * j.val) h2j, hsrc_lo,
                      hm6.2.2 _ (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)
                        (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)]
                  exact (h5_wsig j j.isLt).1
                · rw [blkSignHtNext_mem,
                      h9_out _ (Or.inl (by rw [h8_a0, hdst320_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
                      blkSignHtCopyAuth_mem, ← hhi_addr, h7_in (2 * j.val + 1) h2j1, hsrc_hi,
                      hm6.2.2 _ (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)
                        (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)]
                  exact (h5_wsig j j.isLt).2
              · intro kk
                have h2k : 2 * kk.val < 2 * hp := by omega
                have h2k1 : 2 * kk.val + 1 < 2 * hp := by omega
                have hlo_addr : s8st.getReg a0 + BitVec.ofNat 64 (8 * (2 * kk.val)) =
                    BitVec.ofNat 64 (dst + 320 + 16 * kk.val) := by
                  rw [h8_a0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hhi_addr : s8st.getReg a0 + BitVec.ofNat 64 (8 * (2 * kk.val + 1)) =
                    BitVec.ofNat 64 (dst + 320 + 16 * kk.val + 8) := by
                  rw [h8_a0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hsrc_lo : s8st.getReg a1 + BitVec.ofNat 64 (8 * (2 * kk.val)) =
                    BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * kk.val) := by
                  rw [hr8.2.2.2.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
                  unfold SIGN_SCRATCH_BASE; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hsrc_hi : s8st.getReg a1 + BitVec.ofNat 64 (8 * (2 * kk.val + 1)) =
                    BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * kk.val + 8) := by
                  rw [hr8.2.2.2.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
                  unfold SIGN_SCRATCH_BASE; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                constructor
                · rw [blkSignHtNext_mem, ← hlo_addr, h9_in (2 * kk.val) h2k, blkSignHtCopyAuth_mem,
                      h7_out _ (Or.inr (by rw [h6_a0, hdst_toNat, hsrc_lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold SIGN_SCRATCH_BASE; omega)]; unfold SIGN_SCRATCH_BASE; omega)),
                      hsrc_lo,
                      hm6.2.2 _ (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)
                        (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)]
                  exact (h5_auth kk).1
                · rw [blkSignHtNext_mem, ← hhi_addr, h9_in (2 * kk.val + 1) h2k1, blkSignHtCopyAuth_mem,
                      h7_out _ (Or.inr (by rw [h6_a0, hdst_toNat, hsrc_hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold SIGN_SCRATCH_BASE; omega)]; unfold SIGN_SCRATCH_BASE; omega)),
                      hsrc_hi,
                      hm6.2.2 _ (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)
                        (by intro h; have := congrArg BitVec.toNat h; unfold SIGN_SCRATCH_BASE at this; simp [BitVec.toNat_ofNat] at this; omega)]
                  exact (h5_auth kk).2
            -- Apply continuation hcont
            have hsEnd_s8 : sEnd.getReg s8 = BitVec.ofNat 64 (dst + layerNodeBytes hp) := by
              rw [hrE.2.2.2.2.2.2.1,
                  h9_regs s8 (by decide) (by decide) (by decide) (by decide),
                  hr8.2.2.2.2.2.2.2.2.1, hs7_s8,
                  h9_regs s6 (by decide) (by decide) (by decide) (by decide),
                  hr8.2.2.2.2.2.2.1, hs7_s6]
              change (BitVec.ofNat 64 dst + 320#64) + (BitVec.ofNat 64 hp <<< 4) = _
              apply BitVec.eq_of_toNat_eq
              unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL
              simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
              omega
            have hsEnd_s9 : sEnd.getReg s9 = BitVec.ofNat 64 (l.val + 1) := by
              rw [hrE.2.2.2.2.2.2.2,
                  (h9_regs s9 (by decide) (by decide) (by decide) (by decide)).trans
                    (hr8.2.2.2.2.2.2.2.2.2.1.trans
                      ((h7_regs s9 (by decide) (by decide) (by decide) (by decide)).trans
                        (hr6.2.2.2.2.2.2.2.2.2.1.trans hs5_s9)))]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hpres_3318 : sEnd.getMem 0x3318#64 = s.getMem 0x3318#64 := by
              rw [hmem_s5_sEnd 0x3318#64 (Or.inr (by dsimp only [hp]; rw [show (0x3318#64 : Word).toNat = 0x3318 by decide]; omega))
                    (by decide) (by decide),
                  h5_mem 0x3318#64 (by
                    unfold OutsideXmssSign
                    have : (0x3318#64 : Word).toNat = 0x3318 := by decide
                    refine ⟨Or.inr (by omega), Or.inr (by omega), by decide, Or.inl (by omega)⟩),
                  hm4.2 0x3318#64 (by fin_cases l <;> decide)]
              simp only [s3b, getMem_setPC]
              rw [h3_mem 0x3318#64 (by unfold OutsideGrindMem; decide),
                  hs2_mem_ne 0x3318#64 (by decide)]
            have hctr_saved : sEnd.getMem (BitVec.ofNat 64 (0x3480 + 8 * l.val)) = wotsCtr.zeroExtend 64 := by
              have hnat : (BitVec.ofNat 64 (0x3480 + 8 * l.val)).toNat = 0x3480 + 8 * l.val := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              rw [hmem_s5_sEnd _ (Or.inr (by dsimp only [hp]; rw [hnat]; omega))
                    (by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega)
                    (by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega),
                  h5_mem _ (by
                    unfold OutsideXmssSign
                    refine ⟨Or.inr (by rw [hnat]; omega), Or.inr (by rw [hnat]; omega),
                      by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega,
                      Or.inl (by rw [hnat]; omega)⟩),
                  hm4.1]
              exact h3_ctr
            have hprev_ctrs : ∀ j : Fin 5, j.val < l.val →
                sEnd.getMem (BitVec.ofNat 64 (0x3480 + 8 * j.val)) =
                  s.getMem (BitVec.ofNat 64 (0x3480 + 8 * j.val)) := by
              intro j hjl
              have hnat : (BitVec.ofNat 64 (0x3480 + 8 * j.val)).toNat = 0x3480 + 8 * j.val := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              have hne_l : BitVec.ofNat 64 (0x3480 + 8 * j.val) ≠ BitVec.ofNat 64 (0x3480 + 8 * l.val) := by
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x3480 + 8 * j.val < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 0x3480 + 8 * l.val < 2 ^ 64)] at this
                omega
              rw [hmem_s5_sEnd _ (Or.inr (by dsimp only [hp]; rw [hnat]; omega))
                    (by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega)
                    (by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega),
                  h5_mem _ (by
                    unfold OutsideXmssSign
                    refine ⟨Or.inr (by rw [hnat]; omega), Or.inr (by rw [hnat]; omega),
                      by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega,
                      Or.inl (by rw [hnat]; omega)⟩),
                  hm4.2 _ hne_l]
              simp only [s3b, getMem_setPC]
              rw [h3_mem _ (by unfold OutsideGrindMem; rw [hnat]; omega),
                  hs2_mem_ne _ (by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega)]
            have hlt_dst : ∀ a : Word, a.toNat < dst → sEnd.getMem a = s.getMem a := by
              intro a ha
              rw [hmem_s5_sEnd a (Or.inl ha)
                    (by intro h; subst h; simp at ha; omega)
                    (by intro h; subst h; simp at ha; omega),
                  h5_mem a (by
                    unfold OutsideXmssSign
                    refine ⟨Or.inl (by omega), Or.inl (by omega),
                      by intro h; subst h; simp at ha; omega, Or.inl (by omega)⟩),
                  hm4.2 a (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; omega)]
              simp only [s3b, getMem_setPC]
              rw [h3_mem a (by unfold OutsideGrindMem; omega),
                  hs2_mem_ne a (by intro h; subst h; simp at ha; omega)]
            have hsk_end : SkLoaded sk sEnd := by
              exact ⟨(hlt_dst 0x20#64 (by rw [show (0x20#64 : Word).toNat = 0x20 by decide]; unfold ADDR_SIGNATURE OFF_HT_L0 at *; omega)).trans hsk.1,
                     (hlt_dst 0x28#64 (by rw [show (0x28#64 : Word).toNat = 0x28 by decide]; unfold ADDR_SIGNATURE OFF_HT_L0 at *; omega)).trans hsk.2.1,
                     (hlt_dst 0x30#64 (by rw [show (0x30#64 : Word).toNat = 0x30 by decide]; unfold ADDR_SIGNATURE OFF_HT_L0 at *; omega)).trans hsk.2.2.1,
                     (hlt_dst 0x38#64 (by rw [show (0x38#64 : Word).toNat = 0x38 by decide]; unfold ADDR_SIGNATURE OFF_HT_L0 at *; omega)).trans hsk.2.2.2⟩
            have hmr0_end : sEnd.getMem 0x3340#64 = lo64 root := by
              rw [blkSignHtNext_mem,
                  h9_out 0x3340#64 (Or.inr (by rw [h8_a0, hdst320_toNat, show (0x3340#64 : Word).toNat = 0x3340 by decide]; omega)),
                  blkSignHtCopyAuth_mem,
                  h7_out 0x3340#64 (Or.inr (by rw [h6_a0, hdst_toNat, show (0x3340#64 : Word).toNat = 0x3340 by decide]; omega)),
                  hm6.1, h5_a0]
            have hmr1_end : sEnd.getMem 0x3348#64 = hi64 root := by
              rw [blkSignHtNext_mem,
                  h9_out 0x3348#64 (Or.inr (by rw [h8_a0, hdst320_toNat, show (0x3348#64 : Word).toNat = 0x3348 by decide]; omega)),
                  blkSignHtCopyAuth_mem,
                  h7_out 0x3348#64 (Or.inr (by rw [h6_a0, hdst_toNat, show (0x3348#64 : Word).toNat = 0x3348 by decide]; omega)),
                  hm6.2.1, h5_a1]
            exact hcont (some (root, ⟨wotsCtr, wsig, auth⟩), res3.2 + xmssTreeCompressions hp)
              sEnd (fuel4 - steps5 - tailS)
              (n1 + blkSignHtPreGrind.res.cycles + cyc3 + 1 + blkSignHtCallXmss.res.cycles + cyc5 + tailC)
              (by dsimp only [tailS, fuel4, fuel_g] at hfuel3 hsteps5 ⊢; unfold S_HT_LAYER_MAX at hfuel3; omega)
              (by dsimp only [tailC, hp] at hcyc5 ⊢; unfold C_HT_LAYER_MAX; omega)
              ⟨hrE.1,
               (hrE.2.2.2.1.trans ((h9_regs sp (by decide) (by decide) (by decide) (by decide)).trans (hr8.2.2.2.1.trans ((h7_regs sp (by decide) (by decide) (by decide) (by decide)).trans (hr6.2.2.2.1.trans hs5_sp))))),
               hrE.2.1, hrE.2.2.1,
               (hrE.2.2.2.2.1.trans ((h9_regs s4 (by decide) (by decide) (by decide) (by decide)).trans (hr8.2.2.2.2.2.1.trans ((h7_regs s4 (by decide) (by decide) (by decide) (by decide)).trans (hr6.2.2.2.2.2.1.trans hs5_s4))))),
               (hrE.2.2.2.2.2.1.trans ((h9_regs s7 (by decide) (by decide) (by decide) (by decide)).trans (hr8.2.2.2.2.2.2.2.1.trans ((h7_regs s7 (by decide) (by decide) (by decide) (by decide)).trans (hr6.2.2.2.2.2.2.2.1.trans hs5_s7))))),
               hsEnd_s8, hsEnd_s9, hmr0_end, hmr1_end, hsk_end, hlayer_loaded,
               hctr_saved, hpres_3318, hprev_ctrs, hlt_dst⟩))

/-! ### 6. Full 5-layer hypertree driver + halt (`exec_htSign_and_halt`, `idx 213..275`) -/

def S_HT_SIGN_MAX : Nat :=
  3 * S_HT_LAYER_MAX 9 + 2 * S_HT_LAYER_MAX 8 + 1 + S_HALT_OK_SIGN

def C_HT_SIGN_MAX : Nat :=
  3 * C_HT_LAYER_MAX 9 + 2 * C_HT_LAYER_MAX 8 + 1 + C_HALT_OK_SIGN

private theorem exec_htSign_fail_helper {α : Type}
    (st : MachineState) (fuel_rem cyc_acc comp_acc : Nat)
    (k : Execution → α) (f : Option HtSig × Nat → α)
    (hfuel : 3 ≤ fuel_rem) (hcyc : cyc_acc + 3 ≤ C_HT_SIGN_MAX)
    (hpc : st.pc = pcAt IDX_haltFail)
    (hfail : ∀ (comp : Nat) (exec : Execution),
      exec.exit = .failure → exec.cycles ≤ C_HT_SIGN_MAX → exec.compressions = comp →
      k exec = f (none, comp)) :
    (fun r => k (r.charge cyc_acc comp_acc)) <$> Riscv.execute signImage fuel_rem st =
      pure (f (none, comp_acc)) := by
  rw [show fuel_rem = (fuel_rem - 3) + 3 by omega,
      exec_haltFail_sign st (fuel_rem - 3) hpc, map_pure]
  congr 1
  exact hfail comp_acc _ rfl (by simp only [Execution.charge]; omega)
    (by simp only [Execution.charge, Nat.add_zero])

private theorem layerPos_succ_eq (pos : BitVec 43) :
    layerPos pos (0 : Fin 5) = pos.toNat ∧
    layerPos pos (0 : Fin 5) / 2 ^ 9 = layerPos pos (1 : Fin 5) ∧
    layerPos pos (1 : Fin 5) / 2 ^ 9 = layerPos pos (2 : Fin 5) ∧
    layerPos pos (2 : Fin 5) / 2 ^ 9 = layerPos pos (3 : Fin 5) ∧
    layerPos pos (3 : Fin 5) / 2 ^ 8 = layerPos pos (4 : Fin 5) := by
  simp only [layerPos, layerPosShift, Nat.pow_zero, Nat.div_one, Nat.div_div_eq_div_mul]
  exact ⟨trivial, trivial, rfl, rfl, rfl⟩

/-- Full 5-layer hypertree signing + halt (`idx 213..275`), matching `W3.Spec.htSign` with
exact 8B-aligned wire encoding (`HtNodesLoaded` + `TailWordsLoaded`) and universal `C_HT_SIGN_MAX`. -/
theorem exec_htSign_and_halt {α : Type}
    (sk : SecretKey) (pos : BitVec 43) (cpRoot : Bytes 16) (rhc : Bytes 4)
    (s : MachineState) (fuel : Nat)
    (k : Execution → α) (f : Option HtSig × Nat → α)
    (hpc : s.pc = pcAt IDX_htLoop)
    (hsp_lo : 0xF00000 + 48 * 9 + 32 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs4 : s.getReg s4 = 5#64)
    (hs7 : s.getReg s7 = pos.zeroExtend 64)
    (hs8 : s.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0))
    (hs9 : s.getReg s9 = 0#64)
    (hsk : SkLoaded sk s)
    (hmr0 : s.getMem 0x3340#64 = lo64 cpRoot)
    (hmr1 : s.getMem 0x3348#64 = hi64 cpRoot)
    (hrhc : s.getMem 0x3318#64 = rhc.zeroExtend 64)
    (hfail : ∀ (comp : Nat) (exec : Execution),
      exec.exit = .failure →
      exec.cycles ≤ C_HT_SIGN_MAX →
      exec.compressions = comp →
      k exec = f (none, comp))
    (hok : ∀ (htSig : HtSig) (comp : Nat) (exec : Execution),
      exec.exit = .success →
      exec.cycles ≤ C_HT_SIGN_MAX →
      exec.compressions = comp →
      HtNodesLoaded htSig exec.state →
      TailWordsLoaded rhc htSig exec.state →
      (∀ a : Word, a.toNat < ADDR_SIGNATURE + OFF_HT_L0 → exec.state.getMem a = s.getMem a) →
      k exec = f (some htSig, comp)) :
    k <$> Riscv.execute signImage (fuel + S_HT_SIGN_MAX) s = f <$> htSign sk pos cpRoot := by
  have hpos_lt : pos.toNat < 2 ^ 43 := pos.isLt
  have hpos_eq := layerPos_succ_eq pos
  have hpos1_lt : layerPos pos (1 : Fin 5) < 2 ^ 43 := by
    rw [← hpos_eq.2.1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [hpos_eq.1]; exact hpos_lt)
  have hpos2_lt : layerPos pos (2 : Fin 5) < 2 ^ 43 := by
    rw [← hpos_eq.2.2.1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos1_lt
  have hpos3_lt : layerPos pos (3 : Fin 5) < 2 ^ 43 := by
    rw [← hpos_eq.2.2.2.1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos2_lt
  have hpos4_lt : layerPos pos (4 : Fin 5) < 2 ^ 43 := by
    rw [← hpos_eq.2.2.2.2]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos3_lt
  have hs7_0 : s.getReg s7 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5)) := by
    rw [hs7, hpos_eq.1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hoff1 : ADDR_SIGNATURE + OFF_HT_L0 + layerNodeBytes 9 = ADDR_SIGNATURE + OFF_HT_L1 := by decide
  have hoff2 : ADDR_SIGNATURE + OFF_HT_L1 + layerNodeBytes 9 = ADDR_SIGNATURE + OFF_HT_L2 := by decide
  have hoff3 : ADDR_SIGNATURE + OFF_HT_L2 + layerNodeBytes 9 = ADDR_SIGNATURE + OFF_HT_L3 := by decide
  have hoff4 : ADDR_SIGNATURE + OFF_HT_L3 + layerNodeBytes 8 = ADDR_SIGNATURE + OFF_HT_L4 := by decide
  have hdst_end : ADDR_SIGNATURE + OFF_HT_L4 + layerNodeBytes 8 = 0x0FD0 := by decide
  have hHaltS_ge : 3 ≤ S_HALT_OK_SIGN := by decide
  have hHaltC_ge : 3 ≤ C_HALT_OK_SIGN := by decide
  have hmap_rhs : f <$> htSign sk pos cpRoot = htSign sk pos cpRoot >>= (fun x => pure (f x)) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmap_rhs]
  unfold htSign
  simp only [bind_assoc]
  -- Layer 0 (hp = 9)
  let fuel0 := fuel + S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 8 + S_HT_LAYER_MAX 8 + 1 + S_HALT_OK_SIGN
  rw [show fuel + S_HT_SIGN_MAX = fuel0 + S_HT_LAYER_MAX 9 by dsimp only [fuel0]; unfold S_HT_SIGN_MAX; omega]
  exact exec_htLayerSign (0 : Fin 5) (layerPos pos (0 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L0) sk cpRoot
    (by rw [hpos_eq.1]; exact hpos_lt) (by decide) (le_refl _) (by decide) s fuel0 k _
    hpc hsp_lo hsp_hi hsp_al hgp hs11 hs4 hs7_0 hs8 hs9 hsk hmr0 hmr1
    (fun r0 st1 fuel1 cyc0 hfuel1 hcyc0 h1_post => by
      have hcyc0' : cyc0 ≤ C_HT_LAYER_MAX 9 := hcyc0
      cases h0 : r0.1 with
      | none =>
        rw [h0] at h1_post; simp only [pure_bind]
        exact exec_htSign_fail_helper st1 fuel1 cyc0 r0.2 k f
          (by dsimp only [fuel0] at hfuel1; omega)
          (by unfold C_HT_SIGN_MAX; omega) h1_post hfail
      | some p0 =>
        rcases p0 with ⟨root0, l0⟩
        rw [h0] at h1_post; simp only [bind_assoc]
        rcases h1_post with ⟨h1_pc, h1_sp, h1_gp, h1_s11, h1_s4, h1_s7, h1_s8, h1_s9,
          h1_r0, h1_r1, h1_sk, h1_l0, h1_c0, h1_rhc, _, h1_m0⟩
        change st1.getReg s7 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5) / 2 ^ 9) at h1_s7
        change st1.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0 + layerNodeBytes 9) at h1_s8
        rw [hpos_eq.2.1] at h1_s7; rw [hoff1] at h1_s8
        -- Layer 1 (hp = 9)
        let fuel1b := fuel1 - S_HT_LAYER_MAX 9
        rw [show fuel1 = fuel1b + S_HT_LAYER_MAX 9 by dsimp only [fuel1b, fuel0] at hfuel1 ⊢; omega]
        exact exec_htLayerSign (1 : Fin 5) (layerPos pos (1 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L1) sk root0
          hpos1_lt (by decide) (by decide) (by decide) st1 fuel1b (fun r => k (r.charge cyc0 r0.2)) _
          h1_pc (by rw [h1_sp]; exact hsp_lo) (by rw [h1_sp]; exact hsp_hi) (by rw [h1_sp]; exact hsp_al)
          h1_gp h1_s11 h1_s4 h1_s7 h1_s8 h1_s9 h1_sk h1_r0 h1_r1
          (fun r1 st2 fuel2 cyc1 hfuel2 hcyc1 h2_post => by
            have hcyc1' : cyc1 ≤ C_HT_LAYER_MAX 9 := hcyc1
            have hch1 : (fun r : Execution => k ((r.charge cyc1 r1.2).charge cyc0 r0.2)) =
                (fun r : Execution => k (r.charge (cyc0 + cyc1) (r0.2 + r1.2))) := by
              funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
            rw [hch1]
            cases h1 : r1.1 with
            | none =>
              rw [h1] at h2_post; simp only [pure_bind]
              exact exec_htSign_fail_helper st2 fuel2 (cyc0 + cyc1) (r0.2 + r1.2) k f
                (by dsimp only [fuel1b, fuel0] at hfuel1 hfuel2; omega)
                (by unfold C_HT_SIGN_MAX; omega) h2_post hfail
            | some p1 =>
              rcases p1 with ⟨root1, l1⟩
              rw [h1] at h2_post; simp only [bind_assoc]
              rcases h2_post with ⟨h2_pc, h2_sp, h2_gp, h2_s11, h2_s4, h2_s7, h2_s8, h2_s9,
                h2_r0, h2_r1, h2_sk, h2_l1, h2_c1, h2_rhc, h2_prev, h2_m1⟩
              change st2.getReg s7 = BitVec.ofNat 64 (layerPos pos (1 : Fin 5) / 2 ^ 9) at h2_s7
              change st2.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1 + layerNodeBytes 9) at h2_s8
              rw [hpos_eq.2.2.1] at h2_s7; rw [hoff2] at h2_s8
              -- Layer 2 (hp = 9)
              let fuel2b := fuel2 - S_HT_LAYER_MAX 9
              rw [show fuel2 = fuel2b + S_HT_LAYER_MAX 9 by
                dsimp only [fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 ⊢; omega]
              exact exec_htLayerSign (2 : Fin 5) (layerPos pos (2 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L2) sk root1
                hpos2_lt (by decide) (by decide) (by decide) st2 fuel2b
                (fun r => k (r.charge (cyc0 + cyc1) (r0.2 + r1.2))) _
                h2_pc (by rw [h2_sp, h1_sp]; exact hsp_lo) (by rw [h2_sp, h1_sp]; exact hsp_hi)
                (by rw [h2_sp, h1_sp]; exact hsp_al)
                h2_gp h2_s11 h2_s4 h2_s7 h2_s8 h2_s9 h2_sk h2_r0 h2_r1
                (fun r2 st3 fuel3 cyc2 hfuel3 hcyc2 h3_post => by
                  have hcyc2' : cyc2 ≤ C_HT_LAYER_MAX 9 := hcyc2
                  have hch2 : (fun r : Execution => k ((r.charge cyc2 r2.2).charge (cyc0 + cyc1) (r0.2 + r1.2))) =
                      (fun r : Execution => k (r.charge (cyc0 + cyc1 + cyc2) (r0.2 + r1.2 + r2.2))) := by
                    funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
                  rw [hch2]
                  cases h2 : r2.1 with
                  | none =>
                    rw [h2] at h3_post; simp only [pure_bind]
                    exact exec_htSign_fail_helper st3 fuel3 (cyc0 + cyc1 + cyc2) (r0.2 + r1.2 + r2.2) k f
                      (by dsimp only [fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3; omega)
                      (by unfold C_HT_SIGN_MAX; omega) h3_post hfail
                  | some p2 =>
                    rcases p2 with ⟨root2, l2⟩
                    rw [h2] at h3_post; simp only [bind_assoc]
                    rcases h3_post with ⟨h3_pc, h3_sp, h3_gp, h3_s11, h3_s4, h3_s7, h3_s8, h3_s9,
                      h3_r0, h3_r1, h3_sk, h3_l2, h3_c2, h3_rhc, h3_prev, h3_m2⟩
                    change st3.getReg s7 = BitVec.ofNat 64 (layerPos pos (2 : Fin 5) / 2 ^ 9) at h3_s7
                    change st3.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2 + layerNodeBytes 9) at h3_s8
                    rw [hpos_eq.2.2.2.1] at h3_s7; rw [hoff3] at h3_s8
                    -- Layer 3 (hp = 8)
                    let fuel3b := fuel3 - S_HT_LAYER_MAX 8
                    rw [show fuel3 = fuel3b + S_HT_LAYER_MAX 8 by
                      dsimp only [fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 ⊢; omega]
                    exact exec_htLayerSign (3 : Fin 5) (layerPos pos (3 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L3) sk root2
                      hpos3_lt (by decide) (by decide) (by decide) st3 fuel3b
                      (fun r => k (r.charge (cyc0 + cyc1 + cyc2) (r0.2 + r1.2 + r2.2))) _
                      h3_pc (by rw [h3_sp, h2_sp, h1_sp]; change 0xF00000 + 48 * 8 + 32 ≤ _; omega)
                      (by rw [h3_sp, h2_sp, h1_sp]; exact hsp_hi)
                      (by rw [h3_sp, h2_sp, h1_sp]; exact hsp_al)
                      h3_gp h3_s11 h3_s4 h3_s7 h3_s8 h3_s9 h3_sk h3_r0 h3_r1
                      (fun r3 st4 fuel4 cyc3 hfuel4 hcyc3 h4_post => by
                        have hcyc3' : cyc3 ≤ C_HT_LAYER_MAX 8 := hcyc3
                        have hch3 : (fun r : Execution => k ((r.charge cyc3 r3.2).charge (cyc0 + cyc1 + cyc2)
                            (r0.2 + r1.2 + r2.2))) =
                            (fun r : Execution => k (r.charge (cyc0 + cyc1 + cyc2 + cyc3)
                              (r0.2 + r1.2 + r2.2 + r3.2))) := by
                          funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
                        rw [hch3]
                        cases h3 : r3.1 with
                        | none =>
                          rw [h3] at h4_post; simp only [pure_bind]
                          exact exec_htSign_fail_helper st4 fuel4
                            (cyc0 + cyc1 + cyc2 + cyc3) (r0.2 + r1.2 + r2.2 + r3.2) k f
                            (by dsimp only [fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 hfuel4; omega)
                            (by unfold C_HT_SIGN_MAX; omega) h4_post hfail
                        | some p3 =>
                          rcases p3 with ⟨root3, l3⟩
                          rw [h3] at h4_post; simp only [bind_assoc]
                          rcases h4_post with ⟨h4_pc, h4_sp, h4_gp, h4_s11, h4_s4, h4_s7, h4_s8, h4_s9,
                            h4_r0, h4_r1, h4_sk, h4_l3, h4_c3, h4_rhc, h4_prev, h4_m3⟩
                          change st4.getReg s7 = BitVec.ofNat 64 (layerPos pos (3 : Fin 5) / 2 ^ 8) at h4_s7
                          change st4.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3 + layerNodeBytes 8) at h4_s8
                          rw [hpos_eq.2.2.2.2] at h4_s7; rw [hoff4] at h4_s8
                          -- Layer 4 (hp = 8)
                          let fuel4b := fuel4 - S_HT_LAYER_MAX 8
                          rw [show fuel4 = fuel4b + S_HT_LAYER_MAX 8 by
                            dsimp only [fuel4b, fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 hfuel4 ⊢; omega]
                          exact exec_htLayerSign (4 : Fin 5) (layerPos pos (4 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L4) sk root3
                            hpos4_lt (by decide) (by decide) (by decide) st4 fuel4b
                            (fun r => k (r.charge (cyc0 + cyc1 + cyc2 + cyc3) (r0.2 + r1.2 + r2.2 + r3.2))) _
                            h4_pc (by rw [h4_sp, h3_sp, h2_sp, h1_sp]; change 0xF00000 + 48 * 8 + 32 ≤ _; omega)
                            (by rw [h4_sp, h3_sp, h2_sp, h1_sp]; exact hsp_hi)
                            (by rw [h4_sp, h3_sp, h2_sp, h1_sp]; exact hsp_al)
                            h4_gp h4_s11 h4_s4 h4_s7 h4_s8 h4_s9 h4_sk h4_r0 h4_r1
                            (fun r4 st5 fuel5 cyc4 hfuel5 hcyc4 h5_post => by
                              have hcyc4' : cyc4 ≤ C_HT_LAYER_MAX 8 := hcyc4
                              have hch4 : (fun r : Execution => k ((r.charge cyc4 r4.2).charge
                                  (cyc0 + cyc1 + cyc2 + cyc3) (r0.2 + r1.2 + r2.2 + r3.2))) =
                                  (fun r : Execution => k (r.charge (cyc0 + cyc1 + cyc2 + cyc3 + cyc4)
                                    (r0.2 + r1.2 + r2.2 + r3.2 + r4.2))) := by
                                funext r; congr 1; simp only [Execution.charge]; congr 1 <;> omega
                              rw [hch4]
                              cases h4 : r4.1 with
                              | none =>
                                rw [h4] at h5_post; simp only [pure_bind]
                                exact exec_htSign_fail_helper st5 fuel5
                                  (cyc0 + cyc1 + cyc2 + cyc3 + cyc4)
                                  (r0.2 + r1.2 + r2.2 + r3.2 + r4.2) k f
                                  (by dsimp only [fuel4b, fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 hfuel4 hfuel5; omega)
                                  (by unfold C_HT_SIGN_MAX; omega) h5_post hfail
                              | some p4 =>
                                rcases p4 with ⟨_root4, l4⟩
                                rw [h4] at h5_post; simp only [pure_bind]
                                rcases h5_post with ⟨h5_pc, _, h5_gp, h5_s11, h5_s4, _, h5_s8, h5_s9,
                                  _, _, _, h5_l4, h5_c4, h5_rhc, h5_prev, h5_m4⟩
                                change st5.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4 + layerNodeBytes 8) at h5_s8
                                rw [hdst_end] at h5_s8
                                -- Final loop exit: idx 213 beq s9 s4 TAKEN (5 = 5) -> htDone (252)
                                have hf213 : fetch signImage st5 = some (.base (.BEQ s9 s4 0x9C#13)) :=
                                  fetch_sign (i := IDX_htLoop) h5_pc rfl
                                have h213 : Steps signImage st5 1 1 (st5.setPC (pcAt IDX_htDone)) :=
                                  (step_beq_taken hf213 (by rw [h5_s9, h5_s4]; rfl)).of_state_eq
                                    (by rw [h5_pc]; congr 1)
                                have hfuel_end : fuel5 = ((fuel5 - 1 - S_HALT_OK_SIGN) + S_HALT_OK_SIGN) + 1 := by
                                  dsimp only [fuel4b, fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 hfuel4 hfuel5
                                  omega
                                rw [hfuel_end, SignHt.map_execute_steps h213,
                                    exec_haltOk_sign (st5.setPC (pcAt IDX_htDone)) (fuel5 - 1 - S_HALT_OK_SIGN)
                                      rfl (by simp [h5_gp]) (by simp [h5_s11]) (by simp [h5_s8]),
                                    map_pure]
                                congr 1
                                let stEnd := blkSignHaltOk.res.toState (st5.setPC (pcAt IDX_htDone))
                                have hEndMem := blkSignHaltOk_mem (st5.setPC (pcAt IDX_htDone)) (by simp [h5_s8])
                                -- Recover all 5 saved counters and rhc at st5
                                have hst5_rhc : st5.getMem 0x3318#64 = rhc.zeroExtend 64 :=
                                  h5_rhc.trans (h4_rhc.trans (h3_rhc.trans (h2_rhc.trans (h1_rhc.trans hrhc))))
                                have hst5_c0 : st5.getMem 0x3480#64 = l0.wotsCtr.zeroExtend 64 :=
                                  (h5_prev 0 (by decide)).trans ((h4_prev 0 (by decide)).trans
                                    ((h3_prev 0 (by decide)).trans ((h2_prev 0 (by decide)).trans h1_c0)))
                                have hst5_c1 : st5.getMem 0x3488#64 = l1.wotsCtr.zeroExtend 64 :=
                                  (h5_prev 1 (by decide)).trans ((h4_prev 1 (by decide)).trans
                                    ((h3_prev 1 (by decide)).trans h2_c1))
                                have hst5_c2 : st5.getMem 0x3490#64 = l2.wotsCtr.zeroExtend 64 :=
                                  (h5_prev 2 (by decide)).trans ((h4_prev 2 (by decide)).trans h3_c2)
                                have hst5_c3 : st5.getMem 0x3498#64 = l3.wotsCtr.zeroExtend 64 :=
                                  (h5_prev 3 (by decide)).trans h4_c3
                                have hst5_c4 : st5.getMem 0x34A0#64 = l4.wotsCtr.zeroExtend 64 := h5_c4
                                have htail : TailWordsLoaded rhc ⟨l0, l1, l2, l3, l4⟩ stEnd := by
                                  refine ⟨?_, ?_, ?_⟩
                                  · simpa [stEnd, hst5_rhc, hst5_c0, hst5_c1] using hEndMem.1
                                  · simpa [stEnd, hst5_c1, hst5_c2, hst5_c3] using hEndMem.2.1
                                  · simpa [stEnd, hst5_c4] using hEndMem.2.2.1
                                -- Helper to lift LayerNodesLoaded across subsequent layers
                                have hlift : ∀ {hp' : Nat} {base' : Nat} {ls' : LayerSig hp'} {sa sb : MachineState},
                                    LayerNodesLoaded base' ls' sa →
                                    (∀ a : Word, a.toNat < base' + layerNodeBytes hp' → sb.getMem a = sa.getMem a) →
                                    base' + layerNodeBytes hp' ≤ 2 ^ 64 →
                                    LayerNodesLoaded base' ls' sb := by
                                  intro hp' base' ls' sa sb hl hpres hbound
                                  have hnb : layerNodeBytes hp' = 320 + 16 * hp' := by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
                                  refine ⟨fun j => ⟨?_, ?_⟩, fun kk => ⟨?_, ?_⟩⟩
                                  · rw [hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]; exact (hl.1 j).1
                                  · rw [hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]; exact (hl.1 j).2
                                  · rw [hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]; exact (hl.2 kk).1
                                  · rw [hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]; exact (hl.2 kk).2
                                have hht_loaded : HtNodesLoaded ⟨l0, l1, l2, l3, l4⟩ stEnd := by
                                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                                  · exact hlift h1_l0 (fun a ha => by
                                      have ha' : a.toNat < ADDR_SIGNATURE + OFF_HT_L1 := by rw [← hoff1]; exact ha
                                      rw [hEndMem.2.2.2 a (by unfold ADDR_SIGNATURE OFF_HT_L1 at *; omega)]
                                      exact (h5_m4 a (by unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L4 at *; omega)).trans
                                        ((h4_m3 a (by unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L3 at *; omega)).trans
                                          ((h3_m2 a (by unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L2 at *; omega)).trans
                                            (h2_m1 a ha')))) (by decide)
                                  · exact hlift h2_l1 (fun a ha => by
                                      have ha' : a.toNat < ADDR_SIGNATURE + OFF_HT_L2 := by rw [← hoff2]; exact ha
                                      rw [hEndMem.2.2.2 a (by unfold ADDR_SIGNATURE OFF_HT_L2 at *; omega)]
                                      exact (h5_m4 a (by unfold ADDR_SIGNATURE OFF_HT_L2 OFF_HT_L4 at *; omega)).trans
                                        ((h4_m3 a (by unfold ADDR_SIGNATURE OFF_HT_L2 OFF_HT_L3 at *; omega)).trans
                                          (h3_m2 a ha'))) (by decide)
                                  · exact hlift h3_l2 (fun a ha => by
                                      have ha' : a.toNat < ADDR_SIGNATURE + OFF_HT_L3 := by rw [← hoff3]; exact ha
                                      rw [hEndMem.2.2.2 a (by unfold ADDR_SIGNATURE OFF_HT_L3 at *; omega)]
                                      exact (h5_m4 a (by unfold ADDR_SIGNATURE OFF_HT_L3 OFF_HT_L4 at *; omega)).trans
                                        (h4_m3 a ha')) (by decide)
                                  · exact hlift h4_l3 (fun a ha => by
                                      have ha' : a.toNat < ADDR_SIGNATURE + OFF_HT_L4 := by rw [← hoff4]; exact ha
                                      rw [hEndMem.2.2.2 a (by unfold ADDR_SIGNATURE OFF_HT_L4 at *; omega)]
                                      exact h5_m4 a ha') (by decide)
                                  · exact hlift h5_l4 (fun a ha => by
                                      rw [hEndMem.2.2.2 a (by rw [← hdst_end]; exact ha)]; rfl) (by decide)
                                exact hok ⟨l0, l1, l2, l3, l4⟩ (r0.2 + r1.2 + r2.2 + r3.2 + r4.2) _
                                  rfl
                                  (by simp only [Execution.charge]; unfold C_HT_SIGN_MAX; omega)
                                  (by simp only [Execution.charge, Nat.add_zero])
                                  hht_loaded htail
                                  (fun a ha => by
                                    simp only [Execution.charge]
                                    rw [hEndMem.2.2.2 a (by unfold ADDR_SIGNATURE OFF_HT_L0 at *; omega)]
                                    simp only [getMem_setPC]
                                    exact (h5_m4 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L4 at *; omega)).trans
                                      ((h4_m3 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L3 at *; omega)).trans
                                        ((h3_m2 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L2 at *; omega)).trans
                                          ((h2_m1 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L1 at *; omega)).trans
                                            (h1_m0 a ha))))))))))

end ShrincsGolfCandidate.W3.Ref.SignHtDriver

#print axioms ShrincsGolfCandidate.W3.Ref.SignHtDriver.exec_htSign_and_halt
#print axioms ShrincsGolfCandidate.W3.Ref.SignHtDriver.readBuffer_encodeSig
