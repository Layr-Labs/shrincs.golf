import ShrincsGolfCandidate.W2.Ref.SignBlocks
import ShrincsGolfCandidate.W2.Ref.SignFors
import ShrincsGolfCandidate.W2.Ref.SignHt
import ShrincsGolfCandidate.W2.Ref.SignXmss
import ShrincsGolfCandidate.W2.Spec.Scheme

/-!
# Wave 2 Sign Refinement — Hypertree Driver, Wire Encoding & Halts (`idx 151..196`)

Proves exact refinement and universal cycle/step bounds for the hypertree driver loop and halt
exits of `signImage`:
1. Byte/word memory bridges (`getByte_eq_extractLsb'_of_getMem`, `getMem_eq_of_getByte_eq`,
   `getByte_vec16`, `readBuffer_eq_of_bytes`, `LayerSigBytesLoaded`, `HtSigBytesLoaded`,
   `PreSigBytesLoaded`, `readBuffer_encodeSig`).
2. `exec_haltOk_sign` (`idx 191..193`) and `exec_haltFail_sign` (`idx 194..196`).
3. `exec_htLayerSign` (`idx 151..190`) matching `W2.Spec.htLayerSign` for symbolic `l : Fin 5`.
4. `exec_htSign_and_halt` (`idx 151..196`) matching `W2.Spec.htSign` across all 5 layers
   `(9, 9, 9, 9, 8)` with exact wire-format byte proof and universal `C_HT_SIGN_MAX` ceiling.
-/

namespace ShrincsGolfCandidate.W2.Ref.SignHtDriver
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolfCandidate.W2.Ref.SignFors
open ShrincsGolfCandidate.W2.Ref.SignHt
open ShrincsGolfCandidate.W2.Ref.SignXmss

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

theorem getByte_eq_of_getMem_eq {s1 s2 : MachineState} {a : Word}
    (hm : s2.getMem (alignToDword a) = s1.getMem (alignToDword a)) :
    s2.getByte a = s1.getByte a := by
  unfold MachineState.getByte
  rw [hm]

theorem getMem_eq_of_getByte_eq {s1 s2 : MachineState} {wa : Word}
    (hal : wa.toNat % 8 = 0) (hlt : wa.toNat + 8 ≤ 2 ^ 64)
    (hb : ∀ pos < 8, s2.getByte (wa + BitVec.ofNat 64 pos) = s1.getByte (wa + BitVec.ofNat 64 pos)) :
    s2.getMem wa = s1.getMem wa := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hpos : j / 8 < 8 := by omega
  have hbit : j % 8 < 8 := by omega
  have heq := hb (j / 8) hpos
  rw [getByte_eq_extractLsb'_of_getMem s2 wa (s2.getMem wa) hal hlt rfl (j / 8) hpos,
      getByte_eq_extractLsb'_of_getMem s1 wa (s1.getMem wa) hal hlt rfl (j / 8) hpos] at heq
  have hget := congrArg (fun b : BitVec 8 => b.getLsbD (j % 8)) heq
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and] at hget
  rw [show 8 * (j / 8) + j % 8 = j by omega] at hget
  exact hget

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
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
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
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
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

theorem getByte_wotsCtr_at_3358 (s : MachineState) (ctr : Bytes 3)
    (hm : s.getMem 0x3358#64 = ctr.zeroExtend 64) (i : Nat) (hi : i < 3) :
    s.getByte (0x3358#64 + BitVec.ofNat 64 i) = ctr.extractLsb' (8 * i) 8 := by
  rw [getByte_eq_extractLsb'_of_getMem s 0x3358#64 (ctr.zeroExtend 64) (by decide) (by decide)
    hm i (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, show 8 * i + b < 64 by omega]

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

/-! ### 2. Wire-layout byte predicates (`LayerSig`, `HtSig`, `PreSig`, full `Sig`) -/

def LayerSigBytesLoaded (base : Nat) {hp : Nat} (lsig : LayerSig hp) (s : MachineState) : Prop :=
  ∀ i < layerSigBytes hp,
    s.getByte (BitVec.ofNat 64 (base + i)) = (encodeLayerSig lsig).extractLsb' (8 * i) 8

def HtSigBytesLoaded (ht : HtSig) (s : MachineState) : Prop :=
  ∀ i < HT_SIG_BYTES,
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0 + i)) =
      (encodeHtSig ht).extractLsb' (8 * i) 8

def PreSigBytesLoaded (r : Bytes R_BYTES) (powCtr : Bytes POW_CTR_BYTES) (fors : ForsSig)
    (s : MachineState) : Prop :=
  (∀ i < R_BYTES,
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_R + i)) = r.extractLsb' (8 * i) 8) ∧
  (∀ i < POW_CTR_BYTES,
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_POW_CTR + i)) = powCtr.extractLsb' (8 * i) 8) ∧
  (∀ i < FORS_BYTES,
    s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_FORS + i)) =
      (encodeForsSig fors).extractLsb' (8 * i) 8)

theorem layerSigBytesLoaded_of_parts {hp : Nat} (base : Nat) (lsig : LayerSig hp)
    (s : MachineState)
    (hctr : ∀ i < 3,
      s.getByte (BitVec.ofNat 64 (base + i)) = lsig.wotsCtr.extractLsb' (8 * i) 8)
    (hwots : ∀ i < 320,
      s.getByte (BitVec.ofNat 64 (base + 3 + i)) = (leCatVec lsig.wotsSig).extractLsb' (8 * i) 8)
    (hauth : ∀ i < 16 * hp,
      s.getByte (BitVec.ofNat 64 (base + 323 + i)) =
        (leCatVec lsig.xmssAuth).extractLsb' (8 * i) 8) :
    LayerSigBytesLoaded base lsig s := by
  intro i hi
  have hlen : layerSigBytes hp = 3 + 320 + 16 * hp := by
    unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; ring
  by_cases h1 : i < 3
  · rw [hctr i h1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [encodeLayerSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      hb, decide_true, Bool.true_and, show 8 * i + b < 8 * 3 by omega, ite_true]
  · by_cases h2 : i < 323
    · have h := hwots (i - 3) (by omega)
      rw [show base + 3 + (i - 3) = base + i by omega] at h
      rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [encodeLayerSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        hb, decide_true, Bool.true_and]
      rw [if_neg (by omega), if_pos (by omega), show 8 * i + b - 8 * 3 = 8 * (i - 3) + b by omega]
    · have h := hauth (i - 323) (by omega)
      rw [show base + 323 + (i - 323) = base + i by omega] at h
      rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [encodeLayerSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        hb, decide_true, Bool.true_and]
      rw [if_neg (by omega), if_neg (by omega),
        show 8 * i + b - 8 * 3 - 20 * (8 * 16) = 8 * (i - 323) + b by omega]

theorem htSigBytesLoaded_of_layers (ht : HtSig) (s : MachineState)
    (h0 : LayerSigBytesLoaded (ADDR_SIGNATURE + OFF_HT_L0) ht.l0 s)
    (h1 : LayerSigBytesLoaded (ADDR_SIGNATURE + OFF_HT_L1) ht.l1 s)
    (h2 : LayerSigBytesLoaded (ADDR_SIGNATURE + OFF_HT_L2) ht.l2 s)
    (h3 : LayerSigBytesLoaded (ADDR_SIGNATURE + OFF_HT_L3) ht.l3 s)
    (h4 : LayerSigBytesLoaded (ADDR_SIGNATURE + OFF_HT_L4) ht.l4 s) :
    HtSigBytesLoaded ht s := by
  have hl9 : 8 * layerSigBytes 9 = 3736 := by decide
  have hl8 : 8 * layerSigBytes 8 = 3608 := by decide
  intro i hi
  by_cases c0 : i < 467
  · rw [h0 i (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [encodeHtSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      hb, decide_true, Bool.true_and, hl9]
    rw [if_pos (by omega)]
  · by_cases c1 : i < 934
    · have h := h1 (i - 467) (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)
      rw [show ADDR_SIGNATURE + OFF_HT_L1 + (i - 467) = ADDR_SIGNATURE + OFF_HT_L0 + i by
        unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L1; omega] at h
      rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [encodeHtSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        hb, decide_true, Bool.true_and, hl9]
      rw [if_neg (by omega), if_pos (by omega), show 8 * i + b - 3736 = 8 * (i - 467) + b by omega]
    · by_cases c2 : i < 1401
      · have h := h2 (i - 934) (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)
        rw [show ADDR_SIGNATURE + OFF_HT_L2 + (i - 934) = ADDR_SIGNATURE + OFF_HT_L0 + i by
          unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L2; omega] at h
        rw [h]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [encodeHtSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
          hb, decide_true, Bool.true_and, hl9]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 8 * i + b - 3736 - 3736 = 8 * (i - 934) + b by omega]
      · by_cases c3 : i < 1868
        · have h := h3 (i - 1401) (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)
          rw [show ADDR_SIGNATURE + OFF_HT_L3 + (i - 1401) = ADDR_SIGNATURE + OFF_HT_L0 + i by
            unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L3; omega] at h
          rw [h]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [encodeHtSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
            hb, decide_true, Bool.true_and, hl9, hl8]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show 8 * i + b - 3736 - 3736 - 3736 = 8 * (i - 1401) + b by omega]
        · have h := h4 (i - 1868) (by
            unfold HT_SIG_BYTES at hi
            unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; omega)
          rw [show ADDR_SIGNATURE + OFF_HT_L4 + (i - 1868) = ADDR_SIGNATURE + OFF_HT_L0 + i by
            unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L4; omega] at h
          rw [h]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [encodeHtSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
            hb, decide_true, Bool.true_and, hl9, hl8]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show 8 * i + b - 3736 - 3736 - 3736 - 3736 = 8 * (i - 1868) + b by omega]

theorem readBuffer_encodeSig (r : Bytes R_BYTES) (powCtr : Bytes POW_CTR_BYTES)
    (fors : ForsSig) (ht : HtSig) (s : MachineState)
    (hpre : PreSigBytesLoaded r powCtr fors s)
    (hht : HtSigBytesLoaded ht s) :
    readBuffer s ADDR_SIGNATURE SIG_BYTES = encodeSig ⟨r, powCtr, fors, ht⟩ := by
  apply readBuffer_eq_of_bytes
  intro i hi
  by_cases c0 : i < R_BYTES
  · have h := hpre.1 i c0
    simp only [OFF_R, Nat.add_zero] at h
    have hr := extractLsb'_encodeSig_r ⟨r, powCtr, fors, ht⟩
    dsimp only at hr
    calc s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + i))
        = r.extractLsb' (8 * i) 8 := h
      _ = ((encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * OFF_R) (8 * R_BYTES)).extractLsb'
            (8 * (i - OFF_R)) 8 := by rw [hr]; simp only [OFF_R, Nat.sub_zero]
      _ = (encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * i) 8 :=
          extractLsb'_slice_byte (off := OFF_R) (len := R_BYTES) (i := i) _
            (by decide) (by unfold OFF_R; omega) (by unfold OFF_R R_BYTES at *; omega)
  · by_cases c1 : i < OFF_FORS
    · have h := hpre.2.1 (i - OFF_POW_CTR)
        (by unfold OFF_FORS OFF_POW_CTR R_BYTES POW_CTR_BYTES at *; omega)
      rw [show ADDR_SIGNATURE + OFF_POW_CTR + (i - OFF_POW_CTR) = ADDR_SIGNATURE + i by
        unfold OFF_POW_CTR R_BYTES at *; omega] at h
      have hp := extractLsb'_encodeSig_powCtr ⟨r, powCtr, fors, ht⟩
      dsimp only at hp
      calc s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + i))
          = powCtr.extractLsb' (8 * (i - OFF_POW_CTR)) 8 := h
        _ = ((encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * OFF_POW_CTR)
              (8 * POW_CTR_BYTES)).extractLsb' (8 * (i - OFF_POW_CTR)) 8 := by rw [hp]
        _ = (encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * i) 8 :=
            extractLsb'_slice_byte (off := OFF_POW_CTR) (len := POW_CTR_BYTES) (i := i) _
              (by decide) (by unfold OFF_POW_CTR R_BYTES at *; omega)
              (by unfold OFF_FORS OFF_POW_CTR POW_CTR_BYTES at *; omega)
    · by_cases c2 : i < OFF_HT_L0
      · have h := hpre.2.2 (i - OFF_FORS)
          (by unfold OFF_HT_L0 OFF_FORS FORS_BYTES FORS_K_LONG FORS_K_SHORT FORS_TREE_BYTES FORS_TREE_BYTES_SHORT FORS_A FORS_A_SHORT at *; omega)
        rw [show ADDR_SIGNATURE + OFF_FORS + (i - OFF_FORS) = ADDR_SIGNATURE + i by omega] at h
        have hf := extractLsb'_encodeSig_fors ⟨r, powCtr, fors, ht⟩
        dsimp only at hf
        calc s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + i))
            = (encodeForsSig fors).extractLsb' (8 * (i - OFF_FORS)) 8 := h
          _ = ((encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * OFF_FORS)
                (8 * FORS_BYTES)).extractLsb' (8 * (i - OFF_FORS)) 8 := by rw [hf]
          _ = (encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * i) 8 :=
              extractLsb'_slice_byte (off := OFF_FORS) (len := FORS_BYTES) (i := i) _
                (by decide) (by omega)
                (by unfold OFF_HT_L0 OFF_FORS FORS_BYTES FORS_K_LONG FORS_K_SHORT FORS_TREE_BYTES FORS_TREE_BYTES_SHORT FORS_A FORS_A_SHORT at *; omega)
      · have h := hht (i - OFF_HT_L0)
          (by unfold SIG_BYTES HT_SIG_BYTES OFF_HT_L0 at *; omega)
        rw [show ADDR_SIGNATURE + OFF_HT_L0 + (i - OFF_HT_L0) = ADDR_SIGNATURE + i by omega] at h
        have hh := extractLsb'_encodeSig_ht ⟨r, powCtr, fors, ht⟩
        dsimp only at hh
        calc s.getByte (BitVec.ofNat 64 (ADDR_SIGNATURE + i))
            = (encodeHtSig ht).extractLsb' (8 * (i - OFF_HT_L0)) 8 := h
          _ = ((encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * OFF_HT_L0)
                (8 * HT_SIG_BYTES)).extractLsb' (8 * (i - OFF_HT_L0)) 8 := by rw [hh]
          _ = (encodeSig ⟨r, powCtr, fors, ht⟩).extractLsb' (8 * i) 8 :=
              extractLsb'_slice_byte (off := OFF_HT_L0) (len := HT_SIG_BYTES) (i := i) _
                (by decide) (by omega)
                (by unfold SIG_BYTES HT_SIG_BYTES OFF_HT_L0 at *; omega)

/-! ### 3. Halt helpers (`exec_haltOk_sign`, `exec_haltFail_sign`) -/

theorem exec_haltOk_sign (s : MachineState) (fuel : Nat) (hpc : s.pc = pcAt IDX_htDone) :
    Riscv.execute signImage (fuel + 3) s =
      pure { exit := .success,
             state := ((s.setReg t0 1#64).setReg a0 0#64).setPC (pcAt 193),
             cycles := 3, compressions := 0 } := by
  have hf0 : fetch signImage s = some (.base (.ADDI t0 zero 1#12)) :=
    fetch_sign (i := IDX_htDone) hpc rfl
  have h1 : Steps signImage s 1 1 ((s.setReg t0 1#64).setPC (pcAt 192)) :=
    (step_addi hf0).of_state_eq (by
      rw [getReg_zero, signExtend12_one, BitVec.zero_add, hpc]; congr 1)
  set s1 := (s.setReg t0 1#64).setPC (pcAt 192)
  have hf1 : fetch signImage s1 = some (.base (.ADDI a0 zero 0#12)) :=
    fetch_sign (i := 192) rfl rfl
  have h2 : Steps signImage s1 1 1 (((s.setReg t0 1#64).setReg a0 0#64).setPC (pcAt 193)) :=
    (step_addi hf1).of_state_eq (by
      simp only [s1, getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC',
        setReg_setPC, setPC_setPC]; congr 1)
  set s2 := ((s.setReg t0 1#64).setReg a0 0#64).setPC (pcAt 193)
  have h12 := Steps.trans h1 h2
  have hfe : fetch signImage s2 = some (.base .ECALL) :=
    fetch_sign (i := 193) rfl rfl
  have ht0 : s2.getReg t0 = 1#64 := by
    simp only [s2, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have ha0 : s2.getReg a0 = 0#64 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  rw [show fuel + 3 = (fuel + 1) + 2 by omega, Steps.execute h12 (fuel + 1),
    execute_halt fuel hfe ht0]
  simp [ha0, Execution.charge]

theorem exec_haltFail_sign (s : MachineState) (fuel : Nat) (hpc : s.pc = pcAt IDX_haltFail) :
    Riscv.execute signImage (fuel + 3) s =
      pure { exit := .failure,
             state := ((s.setReg t0 1#64).setReg a0 1#64).setPC (pcAt 196),
             cycles := 3, compressions := 0 } := by
  have hf0 : fetch signImage s = some (.base (.ADDI t0 zero 1#12)) :=
    fetch_sign (i := IDX_haltFail) hpc rfl
  have h1 : Steps signImage s 1 1 ((s.setReg t0 1#64).setPC (pcAt 195)) :=
    (step_addi hf0).of_state_eq (by
      rw [getReg_zero, signExtend12_one, BitVec.zero_add, hpc]; congr 1)
  set s1 := (s.setReg t0 1#64).setPC (pcAt 195)
  have hf1 : fetch signImage s1 = some (.base (.ADDI a0 zero 1#12)) :=
    fetch_sign (i := 195) rfl rfl
  have h2 : Steps signImage s1 1 1 (((s.setReg t0 1#64).setReg a0 1#64).setPC (pcAt 196)) :=
    (step_addi hf1).of_state_eq (by
      simp only [s1, getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC',
        setReg_setPC, setPC_setPC]; congr 1)
  set s2 := ((s.setReg t0 1#64).setReg a0 1#64).setPC (pcAt 196)
  have h12 := Steps.trans h1 h2
  have hfe : fetch signImage s2 = some (.base .ECALL) :=
    fetch_sign (i := 196) rfl rfl
  have ht0 : s2.getReg t0 = 1#64 := by
    simp only [s2, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have ha0 : s2.getReg a0 = 1#64 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  rw [show fuel + 3 = (fuel + 1) + 2 by omega, Steps.execute h12 (fuel + 1),
    execute_halt fuel hfe ht0]
  simp [ha0, Execution.charge]

/-! ### 4. Top-level HT block accessors and arithmetic helpers -/

private theorem ht_mask_and_eq (posRem hp : Nat) (hpos : posRem < 2 ^ 44) (hhp : hp ≤ 9) :
    BitVec.ofNat 64 posRem &&&
      (((1#64 : Word) <<< ((BitVec.ofNat 64 hp).toNat % 64)) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (posRem % 2 ^ hp) := by
  have hsh_nat : (BitVec.ofNat 64 hp).toNat % 64 = hp := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hsh_nat]
  have hpow_lt : 2 ^ hp < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow_pos : 1 ≤ 2 ^ hp := Nat.one_le_two_pow
  have hmask : ((1#64 : Word) <<< hp) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hp - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    have hff : (18446744073709551615 : Nat) % 2 ^ 64 = 2 ^ 64 - 1 := rfl
    rw [hff, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt hpow_lt, Nat.mod_eq_of_lt (by omega : 2 ^ hp - 1 < 2 ^ 64)]
    have hadd : (2 ^ hp + (2 ^ 64 - 1)) % 2 ^ 64 = 2 ^ hp - 1 := by
      have : 2 ^ hp + (2 ^ 64 - 1) = (2 ^ hp - 1) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hadd
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : posRem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ hp - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt posRem (by omega)) (by omega))]
  exact Nat.and_two_pow_sub_one_eq_mod posRem hp

private theorem ht_srl_eq (posRem hp : Nat) (hpos : posRem < 2 ^ 44) (hhp : hp ≤ 9) :
    BitVec.ofNat 64 posRem >>> ((BitVec.ofNat 64 hp).toNat % 64) =
      BitVec.ofNat 64 (posRem / 2 ^ hp) := by
  have hsh_nat : (BitVec.ofNat 64 hp).toNat % 64 = hp := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hsh_nat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : posRem < 2 ^ 64), Nat.mod_eq_of_lt (by
    have : posRem / 2 ^ hp ≤ posRem := Nat.div_le_self _ _; omega)]
  exact Nat.shiftRight_eq_div_pow posRem hp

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

private theorem ht_w0Base_eq (l : Fin 5) (treeIdx : Nat) (htree : treeIdx < 2 ^ 44) :
    (BitVec.ofNat 64 treeIdx <<< ((16#64 : Word).toNat % 64)) |||
      (BitVec.ofNat 64 l.val <<< ((8#64 : Word).toNat % 64)) = w0Base l treeIdx := by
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

private theorem sll4_hp_eq (hp : Nat) (hhp : hp ≤ 9) :
    BitVec.ofNat 64 hp <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * hp) := by
  have h4 : (4#64 : Word).toNat % 64 = 4 := rfl
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : hp * 2 ^ 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16 * hp < 2 ^ 64)]
  omega

private theorem add_word_nat (a b : Nat) (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hlt]

private theorem blkSignHtPreGrind_regs (s : MachineState) :
    let s1 := blkSignHtPreGrind.res.toState s
    let leaf := s.getReg s7 &&&
      (((1#64 : Word) <<< ((s.getReg s6).toNat % 64)) + 0xffffffffffffffff#64)
    let tree := s.getReg s7 >>> ((s.getReg s6).toNat % 64)
    s1.pc = pcAt IDX_procWotsGrind ∧
    s1.getReg ra = pcAt 167 ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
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
  · intro a hne
    rw [Result_toState_getMem]; dsimp only [blkSignHtPreGrind.res]
    rw [memEval_const_ne _ _ _ _ _ hne]; rfl

private theorem blkSignHtCallXmss_regs (s : MachineState) :
    let s1 := blkSignHtCallXmss.res.toState s
    s1.pc = pcAt IDX_procXmssTreeSign ∧
    s1.getReg ra = pcAt 171 ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    s1.getReg s4 = s.getReg s4 ∧
    s1.getReg s6 = s.getReg s6 ∧
    s1.getReg s7 = s.getReg s7 ∧
    s1.getReg s8 = s.getReg s8 ∧
    s1.getReg s9 = s.getReg s9 ∧
    s1.getReg s10 = s.getReg s10 ∧
    s1.getReg a0 = s.getReg s6 ∧
    s1.getReg a1 = 0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCallXmss_mem (s : MachineState) (a : Word) :
    (blkSignHtCallXmss.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; rfl

private theorem blkSignHtCopy1_regs (s : MachineState) :
    let s1 := blkSignHtCopy1.res.toState s
    s1.pc = pcAt IDX_procMemcpyBytes ∧
    s1.getReg ra = pcAt 177 ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    s1.getReg s4 = s.getReg s4 ∧
    s1.getReg s6 = s.getReg s6 ∧
    s1.getReg s7 = s.getReg s7 ∧
    s1.getReg s8 = s.getReg s8 ∧
    s1.getReg s9 = s.getReg s9 ∧
    s1.getReg a0 = s.getReg s8 ∧
    s1.getReg a1 = 0x3358#64 ∧
    s1.getReg a2 = 3#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCopy1_mem (s : MachineState) :
    let s1 := blkSignHtCopy1.res.toState s
    s1.getMem 0x3340#64 = s.getReg a0 ∧
    s1.getMem 0x3348#64 = s.getReg a1 ∧
    (∀ a : Word, a ≠ 0x3340#64 → a ≠ 0x3348#64 → s1.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkSignHtCopy1.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkSignHtCopy1.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a h0 h1
    rw [Result_toState_getMem]; dsimp only [blkSignHtCopy1.res]
    rw [memEval_const_ne _ _ _ _ _ h1, memEval_const_ne _ _ _ _ _ h0]; rfl

private theorem blkSignHtCopy2_regs (s : MachineState) :
    let s1 := blkSignHtCopy2.res.toState s
    s1.pc = pcAt IDX_procMemcpyBytes ∧
    s1.getReg ra = pcAt 182 ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    s1.getReg s4 = s.getReg s4 ∧
    s1.getReg s6 = s.getReg s6 ∧
    s1.getReg s7 = s.getReg s7 ∧
    s1.getReg s8 = s.getReg s8 + 3#64 ∧
    s1.getReg s9 = s.getReg s9 ∧
    s1.getReg a0 = s.getReg s8 + 3#64 ∧
    s1.getReg a1 = 0x3000#64 ∧
    s1.getReg a2 = 320#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCopy2_mem (s : MachineState) (a : Word) :
    (blkSignHtCopy2.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; rfl

private theorem blkSignHtCopy3_regs (s : MachineState) :
    let s1 := blkSignHtCopy3.res.toState s
    s1.pc = pcAt IDX_procMemcpyBytes ∧
    s1.getReg ra = pcAt 187 ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    s1.getReg s4 = s.getReg s4 ∧
    s1.getReg s6 = s.getReg s6 ∧
    s1.getReg s7 = s.getReg s7 ∧
    s1.getReg s8 = s.getReg s8 + 320#64 ∧
    s1.getReg s9 = s.getReg s9 ∧
    s1.getReg a0 = s.getReg s8 + 320#64 ∧
    s1.getReg a1 = 0x3140#64 ∧
    s1.getReg a2 = s.getReg s6 <<< ((4#64 : Word).toNat % 64) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtCopy3_mem (s : MachineState) (a : Word) :
    (blkSignHtCopy3.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; rfl

private theorem blkSignHtNext_regs (s : MachineState) :
    let s1 := blkSignHtNext.res.toState s
    s1.pc = pcAt IDX_htLoop ∧
    s1.getReg sp = s.getReg sp ∧
    s1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    s1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    s1.getReg s4 = s.getReg s4 ∧
    s1.getReg s7 = s.getReg s7 ∧
    s1.getReg s8 = s.getReg s8 + (s.getReg s6 <<< ((4#64 : Word).toNat % 64)) ∧
    s1.getReg s9 = s.getReg s9 + 1#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkSignHtNext_mem (s : MachineState) (a : Word) :
    (blkSignHtNext.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; rfl

/-! ### 5. Hoisted deterministic `Steps` helpers (`idx 151..156` and `idx 171..190`) -/

private theorem steps_htLoopSelect (l : Fin 5) (s : MachineState)
    (hpc : s.pc = pcAt IDX_htLoop)
    (hs4 : s.getReg s4 = 5#64)
    (hs9 : s.getReg s9 = BitVec.ofNat 64 l.val) :
    ∃ (steps : Nat) (st1 : MachineState),
      steps ≤ 5 ∧
      Steps signImage s steps steps st1 ∧
      st1.pc = pcAt IDX_htHpOk ∧
      st1.getReg s6 = BitVec.ofNat 64 (layerHeight l) ∧
      (∀ r, r ≠ s6 → r ≠ t0 → st1.getReg r = s.getReg r) ∧
      (∀ a : Word, st1.getMem a = s.getMem a) := by
  have hl_lt : l.val < 5 := l.isLt
  have hf151 : fetch signImage s = some (.base (.BEQ s9 s4 0xA0#13)) :=
    fetch_sign (i := IDX_htLoop) hpc rfl
  have hne151 : s.getReg s9 ≠ s.getReg s4 := by
    rw [hs9, hs4]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have h151 : Steps signImage s 1 1 (s.setPC (pcAt 152)) :=
    (step_beq_not_taken hf151 hne151).of_state_eq (by rw [hpc]; congr 1)
  set stA := s.setPC (pcAt 152)
  have hf152 : fetch signImage stA = some (.base (.ADDI s6 zero 9#12)) :=
    fetch_sign (i := 152) rfl rfl
  have h152 : Steps signImage stA 1 1 ((stA.setReg s6 9#64).setPC (pcAt 153)) :=
    (step_addi hf152).of_state_eq (by
      simp only [stA, getReg_zero, BitVec.zero_add, pc_setPC']; congr 1)
  set stB := (stA.setReg s6 9#64).setPC (pcAt 153)
  have hf153 : fetch signImage stB = some (.base (.ADDI t0 zero 4#12)) :=
    fetch_sign (i := 153) rfl rfl
  have h153 : Steps signImage stB 1 1 ((stB.setReg t0 4#64).setPC (pcAt 154)) :=
    (step_addi hf153).of_state_eq (by
      simp only [stB, getReg_zero, BitVec.zero_add, pc_setPC']; congr 1)
  set stC := (stB.setReg t0 4#64).setPC (pcAt 154)
  have hC_s9 : stC.getReg s9 = BitVec.ofNat 64 l.val := by
    simp only [stC, stB, stA, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC,
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, hs9]
  have hC_t0 : stC.getReg t0 = 4#64 := by
    simp only [stC, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have hf154 : fetch signImage stC = some (.base (.BLTU s9 t0 0x8#13)) :=
    fetch_sign (i := 154) rfl rfl
  by_cases hlt3 : l.val < 4
  · have hult : BitVec.ult (stC.getReg s9) (stC.getReg t0) = true := by
      rw [hC_s9, hC_t0]; simp [BitVec.ult]; omega
    have h154 : Steps signImage stC 1 1 (stC.setPC (pcAt IDX_htHpOk)) :=
      (step_bltu_taken hf154 hult).of_state_eq (by congr 1)
    have hhp : layerHeight l = 9 := by
      rcases l with ⟨v, hv⟩; dsimp only at hlt3
      match v with
      | 0 | 1 | 2 | 3 => rfl
      | 4 => omega
    refine ⟨4, stC.setPC (pcAt IDX_htHpOk), by omega,
      Steps.of_eq (Steps.trans h151 (Steps.trans h152 (Steps.trans h153 h154))) (by omega) (by omega),
      rfl, ?_, ?_, ?_⟩
    · rw [hhp]; simp only [stC, stB, stA, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_eq (by decide)]
    · intro r hr6 hrt0
      simp only [stC, stB, stA, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ hrt0.symm, getReg_setPC, getReg_setReg_ne _ _ _ _ hr6.symm, getReg_setPC]
    · intro a; simp only [stC, stB, stA, getMem_setPC, getMem_setReg]
  · have hult : BitVec.ult (stC.getReg s9) (stC.getReg t0) = false := by
      rw [hC_s9, hC_t0]; simp [BitVec.ult]; omega
    have h154 : Steps signImage stC 1 1 (stC.setPC (pcAt 155)) :=
      (step_bltu_not_taken hf154 hult).of_state_eq (by congr 1)
    set stD := stC.setPC (pcAt 155)
    have hf155 : fetch signImage stD = some (.base (.ADDI s6 zero 8#12)) :=
      fetch_sign (i := 155) rfl rfl
    have h155 : Steps signImage stD 1 1 ((stD.setReg s6 8#64).setPC (pcAt IDX_htHpOk)) :=
      (step_addi hf155).of_state_eq (by
        simp only [stD, getReg_zero, BitVec.zero_add, pc_setPC']; congr 1)
    have hhp : layerHeight l = 8 := by
      rcases l with ⟨v, hv⟩; dsimp only at hlt3
      match v with
      | 0 | 1 | 2 | 3 => omega
      | 4 => rfl
    refine ⟨5, (stD.setReg s6 8#64).setPC (pcAt IDX_htHpOk), by omega,
      Steps.of_eq (Steps.trans h151 (Steps.trans h152 (Steps.trans h153 (Steps.trans h154 h155))))
        (by omega) (by omega),
      rfl, ?_, ?_, ?_⟩
    · rw [hhp]; simp only [getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    · intro r hr6 hrt0
      simp only [stD, stC, stB, stA, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ hr6.symm, getReg_setPC, getReg_setPC,
        getReg_setReg_ne _ _ _ _ hrt0.symm, getReg_setPC, getReg_setReg_ne _ _ _ _ hr6.symm, getReg_setPC]
    · intro a; simp only [stD, stC, stB, stA, getMem_setPC, getMem_setReg]

def S_HT_LAYER_POST (hp : Nat) : Nat :=
  blkSignHtCopy1.res.steps + (7 * 3 + 2) +
  blkSignHtCopy2.res.steps + (7 * 320 + 2) +
  blkSignHtCopy3.res.steps + (7 * (16 * hp) + 2) +
  blkSignHtNext.res.steps

private theorem steps_htLayerCopy (l : Fin 5) (treeIdx dst : Nat)
    (sk : SecretKey) (root : Bytes 16) (wotsCtr : Bytes 3)
    (wsig : Fin 20 → Bytes 16) (auth : Fin (layerHeight l) → Bytes 16)
    (hdst_lo : ADDR_SIGNATURE + OFF_HT_L0 ≤ dst)
    (hdst_hi : dst + layerSigBytes (layerHeight l) ≤ 0x1104)
    (s : MachineState)
    (hpc : s.pc = pcAt 171)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs4 : s.getReg s4 = 5#64)
    (hs6 : s.getReg s6 = BitVec.ofNat 64 (layerHeight l))
    (hs7 : s.getReg s7 = BitVec.ofNat 64 treeIdx)
    (hs8 : s.getReg s8 = BitVec.ofNat 64 dst)
    (hs9 : s.getReg s9 = BitVec.ofNat 64 l.val)
    (ha0 : s.getReg a0 = lo64 root)
    (ha1 : s.getReg a1 = hi64 root)
    (hsk : SkLoaded sk s)
    (hctr : s.getMem 0x3358#64 = wotsCtr.zeroExtend 64)
    (hwsig : WotsSigMem wsig 20 s)
    (hauth : XmssAuthMem auth s) :
    ∃ st',
      Steps signImage s (S_HT_LAYER_POST (layerHeight l)) (S_HT_LAYER_POST (layerHeight l)) st' ∧
      st'.pc = pcAt IDX_htLoop ∧
      st'.getReg sp = s.getReg sp ∧
      st'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st'.getReg s4 = 5#64 ∧
      st'.getReg s7 = BitVec.ofNat 64 treeIdx ∧
      st'.getReg s8 = BitVec.ofNat 64 (dst + layerSigBytes (layerHeight l)) ∧
      st'.getReg s9 = BitVec.ofNat 64 (l.val + 1) ∧
      st'.getMem 0x3340#64 = lo64 root ∧
      st'.getMem 0x3348#64 = hi64 root ∧
      SkLoaded sk st' ∧
      LayerSigBytesLoaded dst ⟨wotsCtr, wsig, auth⟩ st' ∧
      (∀ a : Word, a.toNat < dst → st'.getByte a = s.getByte a) := by
  let hp := layerHeight l
  have hhp_le : hp ≤ 9 := by dsimp only [hp]; fin_cases l <;> decide
  have hlen_eq : layerSigBytes hp = 3 + 320 + 16 * hp := by
    unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; ring
  have hdst_ge : 0x7F5 ≤ dst := by unfold ADDR_SIGNATURE OFF_HT_L0 at hdst_lo; omega
  have hdst_toNat : (BitVec.ofNat 64 dst).toNat = dst := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- Block Copy1 (idx 171..176): write root -> 0x3340..0x3348, call procMemcpyBytes(dst, 0x3358, 3)
  have hblk1 := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) s 10 (pcAt 171) stGpS11
    blkSignHtCopy1.res blkSignHtCopy1 (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt 171) hpc hgp hs11] at hblk1
  set st1 := blkSignHtCopy1.res.toState s
  have hr1 := blkSignHtCopy1_regs s
  have hm1 := blkSignHtCopy1_mem s
  have h1_a0 : st1.getReg a0 = BitVec.ofNat 64 dst := hr1.2.2.2.2.2.2.2.2.2.2.1.trans hs8
  -- memcpy 1: 3 bytes wotsCtr (0x3358 -> dst)
  obtain ⟨st2, hmc1, h2_pc, h2_regs, h2_in, h2_out⟩ :=
    procMemcpyBytes_spec codeAt_sign_memcpyBytes 3 st1 hr1.1 hr1.2.2.2.2.2.2.2.2.2.2.2.2
      (by rw [h1_a0, hdst_toNat]; unfold MEMORY_BYTES; omega)
      (by rw [hr1.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
      (Or.inl (by rw [h1_a0, hdst_toNat, hr1.2.2.2.2.2.2.2.2.2.2.2.1]; change dst + 3 ≤ 0x3358; omega))
      (by rw [hr1.2.1]; decide)
  have h2_mem_hi : ∀ wa : Word, wa.toNat % 8 = 0 → 0x2000 ≤ wa.toNat → wa.toNat + 8 ≤ 2 ^ 64 →
      st2.getMem wa = st1.getMem wa := fun wa hal hge hlt =>
    getMem_eq_of_getByte_eq hal hlt fun pos hpos => h2_out _ (Or.inr (by
      rw [h1_a0, hdst_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have h2_mem_lo : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ 0x7F5 →
      st2.getMem wa = st1.getMem wa := fun wa hal hlt =>
    getMem_eq_of_getByte_eq hal (by omega) fun pos hpos => h2_out _ (Or.inl (by
      rw [h1_a0, hdst_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  -- Block Copy2 (idx 177..181): s8 += 3, call procMemcpyBytes(dst+3, 0x3000, 320)
  have h2_pc' : st2.pc = pcAt 177 := h2_pc.trans hr1.2.1
  have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
    (h2_regs gp (by decide) (by decide) (by decide) (by decide)).trans hr1.2.2.2.1
  have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    (h2_regs s11 (by decide) (by decide) (by decide) (by decide)).trans hr1.2.2.2.2.1
  have h2_s8 : st2.getReg s8 = BitVec.ofNat 64 dst :=
    (h2_regs s8 (by decide) (by decide) (by decide) (by decide)).trans (hr1.2.2.2.2.2.2.2.2.1.trans hs8)
  have hblk2 := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) st2 10 (pcAt 177) stGpS11
    blkSignHtCopy2.res blkSignHtCopy2 (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt 177) h2_pc' h2_gp h2_s11] at hblk2
  set st3 := blkSignHtCopy2.res.toState st2
  have hr3 := blkSignHtCopy2_regs st2
  have h3_s8 : st3.getReg s8 = BitVec.ofNat 64 (dst + 3) := by
    rw [hr3.2.2.2.2.2.2.2.2.1, h2_s8]; exact add_word_nat dst 3 (by omega)
  have h3_a0 : st3.getReg a0 = BitVec.ofNat 64 (dst + 3) := by
    rw [hr3.2.2.2.2.2.2.2.2.2.2.1, h2_s8]; exact add_word_nat dst 3 (by omega)
  have hdst3_toNat : (BitVec.ofNat 64 (dst + 3)).toNat = dst + 3 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- memcpy 2: 320 bytes wotsSig (0x3000 -> dst + 3)
  obtain ⟨st4, hmc2, h4_pc, h4_regs, h4_in, h4_out⟩ :=
    procMemcpyBytes_spec codeAt_sign_memcpyBytes 320 st3 hr3.1 hr3.2.2.2.2.2.2.2.2.2.2.2.2
      (by rw [h3_a0, hdst3_toNat]; unfold MEMORY_BYTES; omega)
      (by rw [hr3.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
      (Or.inl (by rw [h3_a0, hdst3_toNat, hr3.2.2.2.2.2.2.2.2.2.2.2.1]; change dst + 3 + 320 ≤ 0x3000; omega))
      (by rw [hr3.2.1]; decide)
  have h4_mem_hi : ∀ wa : Word, wa.toNat % 8 = 0 → 0x2000 ≤ wa.toNat → wa.toNat + 8 ≤ 2 ^ 64 →
      st4.getMem wa = st3.getMem wa := fun wa hal hge hlt =>
    getMem_eq_of_getByte_eq hal hlt fun pos hpos => h4_out _ (Or.inr (by
      rw [h3_a0, hdst3_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have h4_mem_lo : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ 0x7F5 →
      st4.getMem wa = st3.getMem wa := fun wa hal hlt =>
    getMem_eq_of_getByte_eq hal (by omega) fun pos hpos => h4_out _ (Or.inl (by
      rw [h3_a0, hdst3_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  -- Block Copy3 (idx 182..186): s8 += 320, call procMemcpyBytes(dst+323, 0x3140, 16*hp)
  have h4_pc' : st4.pc = pcAt 182 := h4_pc.trans hr3.2.1
  have h4_gp : st4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
    (h4_regs gp (by decide) (by decide) (by decide) (by decide)).trans hr3.2.2.2.1
  have h4_s11 : st4.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    (h4_regs s11 (by decide) (by decide) (by decide) (by decide)).trans hr3.2.2.2.2.1
  have h4_s6 : st4.getReg s6 = BitVec.ofNat 64 hp :=
    (h4_regs s6 (by decide) (by decide) (by decide) (by decide)).trans
      (hr3.2.2.2.2.2.2.1.trans ((h2_regs s6 (by decide) (by decide) (by decide) (by decide)).trans
        (hr1.2.2.2.2.2.2.1.trans hs6)))
  have h4_s8 : st4.getReg s8 = BitVec.ofNat 64 (dst + 3) :=
    (h4_regs s8 (by decide) (by decide) (by decide) (by decide)).trans h3_s8
  have hblk3 := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyBytes) st4 10 (pcAt 182) stGpS11
    blkSignHtCopy3.res blkSignHtCopy3 (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st4 (pcAt 182) h4_pc' h4_gp h4_s11] at hblk3
  set st5 := blkSignHtCopy3.res.toState st4
  have hr5 := blkSignHtCopy3_regs st4
  have h5_s8 : st5.getReg s8 = BitVec.ofNat 64 (dst + 323) := by
    rw [hr5.2.2.2.2.2.2.2.2.1, h4_s8]
    simpa only [show dst + 3 + 320 = dst + 323 by omega] using add_word_nat (dst + 3) 320 (by omega)
  have h5_a0 : st5.getReg a0 = BitVec.ofNat 64 (dst + 323) := by
    rw [hr5.2.2.2.2.2.2.2.2.2.2.1, h4_s8]
    simpa only [show dst + 3 + 320 = dst + 323 by omega] using add_word_nat (dst + 3) 320 (by omega)
  have h5_a2 : st5.getReg a2 = BitVec.ofNat 64 (16 * hp) := by
    rw [hr5.2.2.2.2.2.2.2.2.2.2.2.2, h4_s6]; exact sll4_hp_eq hp hhp_le
  have hdst323_toNat : (BitVec.ofNat 64 (dst + 323)).toNat = dst + 323 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- memcpy 3: 16 * hp bytes xmssAuth (0x3140 -> dst + 323)
  obtain ⟨st6, hmc3, h6_pc, h6_regs, h6_in, h6_out⟩ :=
    procMemcpyBytes_spec codeAt_sign_memcpyBytes (16 * hp) st5 hr5.1 h5_a2
      (by rw [h5_a0, hdst323_toNat]; unfold MEMORY_BYTES; omega)
      (by rw [hr5.2.2.2.2.2.2.2.2.2.2.2.1]; unfold MEMORY_BYTES; change 0x3140 + 16 * hp ≤ 2 ^ 24; omega)
      (Or.inl (by rw [h5_a0, hdst323_toNat, hr5.2.2.2.2.2.2.2.2.2.2.2.1]; change dst + 323 + 16 * hp ≤ 0x3140; omega))
      (by rw [hr5.2.1]; decide)
  have h6_mem_hi : ∀ wa : Word, wa.toNat % 8 = 0 → 0x2000 ≤ wa.toNat → wa.toNat + 8 ≤ 2 ^ 64 →
      st6.getMem wa = st5.getMem wa := fun wa hal hge hlt =>
    getMem_eq_of_getByte_eq hal hlt fun pos hpos => h6_out _ (Or.inr (by
      rw [h5_a0, hdst323_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  have h6_mem_lo : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ 0x7F5 →
      st6.getMem wa = st5.getMem wa := fun wa hal hlt =>
    getMem_eq_of_getByte_eq hal (by omega) fun pos hpos => h6_out _ (Or.inl (by
      rw [h5_a0, hdst323_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  -- Block Next (idx 187..190): s8 += 16*hp, s9 += 1, jump htLoop
  have h6_pc' : st6.pc = pcAt 187 := h6_pc.trans hr5.2.1
  have h6_gp : st6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
    (h6_regs gp (by decide) (by decide) (by decide) (by decide)).trans hr5.2.2.2.1
  have h6_s11 : st6.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    (h6_regs s11 (by decide) (by decide) (by decide) (by decide)).trans hr5.2.2.2.2.1
  have h6_s6 : st6.getReg s6 = BitVec.ofNat 64 hp :=
    (h6_regs s6 (by decide) (by decide) (by decide) (by decide)).trans (hr5.2.2.2.2.2.2.1.trans h4_s6)
  have h6_s8 : st6.getReg s8 = BitVec.ofNat 64 (dst + 323) :=
    (h6_regs s8 (by decide) (by decide) (by decide) (by decide)).trans h5_s8
  have hblkN := (pathRun_sound cfgNA signImage (pcAt IDX_htLoop) st6 10 (pcAt 187) stGpS11
    blkSignHtNext.res blkSignHtNext (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st6 (pcAt 187) h6_pc' h6_gp h6_s11] at hblkN
  set st7 := blkSignHtNext.res.toState st6
  have hr7 := blkSignHtNext_regs st6
  have h7_mem : ∀ a : Word, st7.getMem a = st6.getMem a := blkSignHtNext_mem st6
  have h7_byte : ∀ a : Word, st7.getByte a = st6.getByte a := fun a =>
    getByte_eq_of_getMem_eq (h7_mem _)
  -- Compose all 7 deterministic Steps
  have hsteps : Steps signImage s (S_HT_LAYER_POST hp) (S_HT_LAYER_POST hp) st7 :=
    Steps.of_eq
      (Steps.trans hblk1 (Steps.trans hmc1 (Steps.trans hblk2 (Steps.trans hmc2
        (Steps.trans hblk3 (Steps.trans hmc3 hblkN))))))
      (by unfold S_HT_LAYER_POST; omega)
      (by unfold S_HT_LAYER_POST
          simp only [show blkSignHtCopy1.res.cycles = blkSignHtCopy1.res.steps from rfl,
            show blkSignHtCopy2.res.cycles = blkSignHtCopy2.res.steps from rfl,
            show blkSignHtCopy3.res.cycles = blkSignHtCopy3.res.steps from rfl,
            show blkSignHtNext.res.cycles = blkSignHtNext.res.steps from rfl]; omega)
  -- Helper: high memory preservation across copy chain
  have hmem_hi_3 : ∀ wa : Word, wa.toNat % 8 = 0 → 0x2000 ≤ wa.toNat → wa.toNat + 8 ≤ 2 ^ 64 →
      st3.getMem wa = st1.getMem wa := fun wa hal hge hlt =>
    (blkSignHtCopy2_mem st2 wa).trans (h2_mem_hi wa hal hge hlt)
  have hmem_hi_5 : ∀ wa : Word, wa.toNat % 8 = 0 → 0x2000 ≤ wa.toNat → wa.toNat + 8 ≤ 2 ^ 64 →
      st5.getMem wa = st1.getMem wa := fun wa hal hge hlt =>
    (blkSignHtCopy3_mem st4 wa).trans ((h4_mem_hi wa hal hge hlt).trans (hmem_hi_3 wa hal hge hlt))
  have hmem_hi_7 : ∀ wa : Word, wa.toNat % 8 = 0 → 0x2000 ≤ wa.toNat → wa.toNat + 8 ≤ 2 ^ 64 →
      st7.getMem wa = st1.getMem wa := fun wa hal hge hlt =>
    (h7_mem wa).trans ((h6_mem_hi wa hal hge hlt).trans (hmem_hi_5 wa hal hge hlt))
  -- Helper: low memory preservation across copy chain (for SkLoaded at 0x20..0x3F)
  have hmem_lo_7 : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ 0x7F5 →
      st7.getMem wa = s.getMem wa := fun wa hal hlt => by
    have hne0 : wa ≠ 0x3340#64 := by intro he; subst he; simp at hlt
    have hne1 : wa ≠ 0x3348#64 := by intro he; subst he; simp at hlt
    exact (h7_mem wa).trans ((h6_mem_lo wa hal hlt).trans ((blkSignHtCopy3_mem st4 wa).trans
      ((h4_mem_lo wa hal hlt).trans ((blkSignHtCopy2_mem st2 wa).trans
        ((h2_mem_lo wa hal hlt).trans (hm1.2.2 wa hne0 hne1))))))
  -- Prove LayerSigBytesLoaded dst ⟨wotsCtr, wsig, auth⟩ st7
  have hlayer : LayerSigBytesLoaded dst ⟨wotsCtr, wsig, auth⟩ st7 := by
    apply layerSigBytesLoaded_of_parts dst ⟨wotsCtr, wsig, auth⟩ st7
    · -- wotsCtr (3 bytes at dst..dst+2)
      intro i hi
      rw [h7_byte]
      have hne3 : st6.getByte (BitVec.ofNat 64 (dst + i)) = st5.getByte (BitVec.ofNat 64 (dst + i)) :=
        h6_out _ (Or.inl (by rw [h5_a0, hdst323_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      have hne2 : st4.getByte (BitVec.ofNat 64 (dst + i)) = st3.getByte (BitVec.ofNat 64 (dst + i)) :=
        h4_out _ (Or.inl (by rw [h3_a0, hdst3_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      rw [hne3, getByte_eq_of_getMem_eq (blkSignHtCopy3_mem st4 _), hne2,
        getByte_eq_of_getMem_eq (blkSignHtCopy2_mem st2 _)]
      have haddr : BitVec.ofNat 64 (dst + i) = st1.getReg a0 + BitVec.ofNat 64 i := by
        rw [h1_a0]; exact (add_word_nat dst i (by omega)).symm
      rw [haddr, h2_in i hi, hr1.2.2.2.2.2.2.2.2.2.2.2.1]
      have h1_ctr : st1.getMem 0x3358#64 = wotsCtr.zeroExtend 64 :=
        (hm1.2.2 0x3358#64 (by decide) (by decide)).trans hctr
      exact getByte_wotsCtr_at_3358 st1 wotsCtr h1_ctr i hi
    · -- wotsSig (320 bytes at dst+3..dst+322)
      intro i hi
      rw [h7_byte]
      have hne3 : st6.getByte (BitVec.ofNat 64 (dst + 3 + i)) = st5.getByte (BitVec.ofNat 64 (dst + 3 + i)) :=
        h6_out _ (Or.inl (by rw [h5_a0, hdst323_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      rw [hne3, getByte_eq_of_getMem_eq (blkSignHtCopy3_mem st4 _)]
      have haddr : BitVec.ofNat 64 (dst + 3 + i) = st3.getReg a0 + BitVec.ofNat 64 i := by
        rw [h3_a0]; exact (add_word_nat (dst + 3) i (by omega)).symm
      rw [haddr, h4_in i hi, hr3.2.2.2.2.2.2.2.2.2.2.2.1]
      have hsrc : (0x3000#64 : Word) + BitVec.ofNat 64 i =
          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + i) := by
        change BitVec.ofNat 64 0x3000 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x3000 + i)
        exact add_word_nat 0x3000 i (by omega)
      rw [hsrc]
      have h3_wsig : ∀ j : Fin 20,
          st3.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)) = lo64 (wsig j) ∧
          st3.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)) = hi64 (wsig j) := by
        intro j
        have hj := j.isLt
        have ha0_nat : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)).toNat = 0x3000 + 16 * j.val := by
          unfold SIGN_SCRATCH_BASE; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have ha1_nat : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)).toNat = 0x3000 + 16 * j.val + 8 := by
          unfold SIGN_SCRATCH_BASE; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨?_, ?_⟩
        · rw [hmem_hi_3 _ (by rw [ha0_nat]; omega) (by rw [ha0_nat]; omega) (by rw [ha0_nat]; omega),
            hm1.2.2 _ (by intro he; have := congrArg BitVec.toNat he; rw [ha0_nat] at this; simp at this; omega)
                      (by intro he; have := congrArg BitVec.toNat he; rw [ha0_nat] at this; simp at this; omega)]
          exact (hwsig j hj).1
        · rw [hmem_hi_3 _ (by rw [ha1_nat]; omega) (by rw [ha1_nat]; omega) (by rw [ha1_nat]; omega),
            hm1.2.2 _ (by intro he; have := congrArg BitVec.toNat he; rw [ha1_nat] at this; simp at this; omega)
                      (by intro he; have := congrArg BitVec.toNat he; rw [ha1_nat] at this; simp at this; omega)]
          exact (hwsig j hj).2
      exact getByte_vec16 st3 SIGN_SCRATCH_BASE wsig (by decide) (by decide) h3_wsig i hi
    · -- xmssAuth (16 * hp bytes at dst+323..dst+323+16*hp-1)
      intro i hi
      rw [h7_byte]
      have haddr : BitVec.ofNat 64 (dst + 323 + i) = st5.getReg a0 + BitVec.ofNat 64 i := by
        rw [h5_a0]; exact (add_word_nat (dst + 323) i (by omega)).symm
      rw [haddr, h6_in i hi, hr5.2.2.2.2.2.2.2.2.2.2.2.1]
      have hsrc : (0x3140#64 : Word) + BitVec.ofNat 64 i =
          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + i) := by
        change BitVec.ofNat 64 0x3140 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x3140 + i)
        exact add_word_nat 0x3140 i (by omega)
      rw [hsrc]
      have h5_auth : ∀ j : Fin hp,
          st5.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val)) = lo64 (auth j) ∧
          st5.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8)) = hi64 (auth j) := by
        intro j
        have hj : j.val < 9 := lt_of_lt_of_le j.isLt hhp_le
        have ha0_nat : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val)).toNat =
            0x3140 + 16 * j.val := by
          unfold SIGN_SCRATCH_BASE; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have ha1_nat : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8)).toNat =
            0x3140 + 16 * j.val + 8 := by
          unfold SIGN_SCRATCH_BASE; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨?_, ?_⟩
        · rw [hmem_hi_5 _ (by rw [ha0_nat]; omega) (by rw [ha0_nat]; omega) (by rw [ha0_nat]; omega),
            hm1.2.2 _ (by intro he; have := congrArg BitVec.toNat he; rw [ha0_nat] at this; simp at this; omega)
                      (by intro he; have := congrArg BitVec.toNat he; rw [ha0_nat] at this; simp at this; omega)]
          exact (hauth j).1
        · rw [hmem_hi_5 _ (by rw [ha1_nat]; omega) (by rw [ha1_nat]; omega) (by rw [ha1_nat]; omega),
            hm1.2.2 _ (by intro he; have := congrArg BitVec.toNat he; rw [ha1_nat] at this; simp at this; omega)
                      (by intro he; have := congrArg BitVec.toNat he; rw [ha1_nat] at this; simp at this; omega)]
          exact (hauth j).2
      exact getByte_vec16 st5 (SIGN_SCRATCH_BASE + 0x140) auth (by decide)
        (by unfold SIGN_SCRATCH_BASE; omega) h5_auth i hi
  -- Assemble all postconditions
  refine ⟨st7, hsteps, hr7.1, ?_, hr7.2.2.1, hr7.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlayer, ?_⟩
  · -- sp
    exact hr7.2.1.trans ((h6_regs sp (by decide) (by decide) (by decide) (by decide)).trans
      (hr5.2.2.1.trans ((h4_regs sp (by decide) (by decide) (by decide) (by decide)).trans
        (hr3.2.2.1.trans ((h2_regs sp (by decide) (by decide) (by decide) (by decide)).trans hr1.2.2.1)))))
  · -- s4
    exact hr7.2.2.2.2.1.trans ((h6_regs s4 (by decide) (by decide) (by decide) (by decide)).trans
      (hr5.2.2.2.2.2.1.trans ((h4_regs s4 (by decide) (by decide) (by decide) (by decide)).trans
        (hr3.2.2.2.2.2.1.trans ((h2_regs s4 (by decide) (by decide) (by decide) (by decide)).trans
          (hr1.2.2.2.2.2.1.trans hs4))))))
  · -- s7
    exact hr7.2.2.2.2.2.1.trans ((h6_regs s7 (by decide) (by decide) (by decide) (by decide)).trans
      (hr5.2.2.2.2.2.2.2.1.trans ((h4_regs s7 (by decide) (by decide) (by decide) (by decide)).trans
        (hr3.2.2.2.2.2.2.2.1.trans ((h2_regs s7 (by decide) (by decide) (by decide) (by decide)).trans
          (hr1.2.2.2.2.2.2.2.1.trans hs7))))))
  · -- s8 = dst + layerSigBytes hp
    rw [hr7.2.2.2.2.2.2.1, h6_s8, h6_s6, sll4_hp_eq hp hhp_le, hlen_eq]
    simpa only [show dst + 323 + 16 * hp = dst + (3 + 320 + 16 * hp) by omega] using
      add_word_nat (dst + 323) (16 * hp) (by omega)
  · -- s9 = l.val + 1
    have h6_s9 : st6.getReg s9 = BitVec.ofNat 64 l.val :=
      (h6_regs s9 (by decide) (by decide) (by decide) (by decide)).trans
        (hr5.2.2.2.2.2.2.2.2.2.1.trans ((h4_regs s9 (by decide) (by decide) (by decide) (by decide)).trans
          (hr3.2.2.2.2.2.2.2.2.2.1.trans ((h2_regs s9 (by decide) (by decide) (by decide) (by decide)).trans
            (hr1.2.2.2.2.2.2.2.2.2.1.trans hs9)))))
    rw [hr7.2.2.2.2.2.2.2, h6_s9]
    have hl5 : l.val < 5 := l.isLt
    exact add_word_nat l.val 1 (by omega)
  · -- mem[0x3340] = lo64 root
    exact (hmem_hi_7 0x3340#64 (by decide) (by decide) (by decide)).trans (hm1.1.trans ha0)
  · -- mem[0x3348] = hi64 root
    exact (hmem_hi_7 0x3348#64 (by decide) (by decide) (by decide)).trans (hm1.2.1.trans ha1)
  · -- SkLoaded sk st7
    exact ⟨(hmem_lo_7 0x20#64 (by decide) (by decide)).trans hsk.1,
           (hmem_lo_7 0x28#64 (by decide) (by decide)).trans hsk.2.1,
           (hmem_lo_7 0x30#64 (by decide) (by decide)).trans hsk.2.2.1,
           (hmem_lo_7 0x38#64 (by decide) (by decide)).trans hsk.2.2.2⟩
  · -- All bytes strictly below dst preserved
    intro a ha
    rw [h7_byte]
    have ha3 := h6_out a (Or.inl (by rw [h5_a0, hdst323_toNat]; omega))
    have ha2 := h4_out a (Or.inl (by rw [h3_a0, hdst3_toNat]; omega))
    have ha1 := h2_out a (Or.inl (by rw [h1_a0, hdst_toNat]; omega))
    have hne0 : alignToDword a ≠ 0x3340#64 := by
      intro he; have := congrArg BitVec.toNat he; rw [alignToDword_toNat] at this; simp at this; omega
    have hne1 : alignToDword a ≠ 0x3348#64 := by
      intro he; have := congrArg BitVec.toNat he; rw [alignToDword_toNat] at this; simp at this; omega
    rw [ha3, getByte_eq_of_getMem_eq (blkSignHtCopy3_mem st4 _), ha2,
      getByte_eq_of_getMem_eq (blkSignHtCopy2_mem st2 _), ha1,
      getByte_eq_of_getMem_eq (hm1.2.2 _ hne0 hne1)]

/-! ### 6. Single-layer hypertree refinement (`exec_htLayerSign`, `idx 151..190`) -/

def S_HT_LAYER_MAX (hp : Nat) : Nat :=
  5 + blkSignHtPreGrind.res.steps + S_WOTS_GRIND_MAX + 1 +
  blkSignHtCallXmss.res.steps + S_XMSS_S_MAX hp + S_HT_LAYER_POST hp

def C_HT_LAYER_MAX (hp : Nat) : Nat :=
  5 + blkSignHtPreGrind.res.cycles + C_WOTS_GRIND_MAX + 1 +
  blkSignHtCallXmss.res.cycles + C_XMSS_S_MAX hp + S_HT_LAYER_POST hp

theorem exec_htLayerSign {α : Type} (l : Fin 5) (posRem dst : Nat)
    (sk : SecretKey) (msgRoot : Bytes 16)
    (hpos : posRem < 2 ^ 44)
    (hdst_lo : ADDR_SIGNATURE + OFF_HT_L0 ≤ dst)
    (hdst_hi : dst + layerSigBytes (layerHeight l) ≤ 0x1104)
    (s : MachineState) (fuel : Nat)
    (k : Execution → α)
    (cont : Option (Bytes 16 × LayerSig (layerHeight l)) × Nat → OracleComp HashSpec α)
    (hpc : s.pc = pcAt IDX_htLoop)
    (hsp_lo : 0xF00000 + 48 * 9 + 32 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs4 : s.getReg s4 = 5#64)
    (hs7 : s.getReg s7 = BitVec.ofNat 64 posRem)
    (hs8 : s.getReg s8 = BitVec.ofNat 64 dst)
    (hs9 : s.getReg s9 = BitVec.ofNat 64 l.val)
    (hsk : SkLoaded sk s)
    (hmr0 : s.getMem 0x3340#64 = lo64 msgRoot)
    (hmr1 : s.getMem 0x3348#64 = hi64 msgRoot)
    (hcont : ∀ (res : Option (Bytes 16 × LayerSig (layerHeight l)) × Nat)
        (s' : MachineState) (fuel' cyc : Nat),
      fuel ≤ fuel' →
      cyc ≤ C_HT_LAYER_MAX (layerHeight l) →
      (match res.1 with
        | none => s'.pc = pcAt IDX_haltFail
        | some (root, lsig) =>
            s'.pc = pcAt IDX_htLoop ∧
            s'.getReg sp = s.getReg sp ∧
            s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
            s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
            s'.getReg s4 = 5#64 ∧
            s'.getReg s7 = BitVec.ofNat 64 (posRem / 2 ^ layerHeight l) ∧
            s'.getReg s8 = BitVec.ofNat 64 (dst + layerSigBytes (layerHeight l)) ∧
            s'.getReg s9 = BitVec.ofNat 64 (l.val + 1) ∧
            s'.getMem 0x3340#64 = lo64 root ∧
            s'.getMem 0x3348#64 = hi64 root ∧
            SkLoaded sk s' ∧
            LayerSigBytesLoaded dst lsig s' ∧
            (∀ a : Word, a.toNat < dst → s'.getByte a = s.getByte a)) →
      (fun r => k (r.charge cyc res.2)) <$> Riscv.execute signImage fuel' s' = cont res) :
    k <$> Riscv.execute signImage (fuel + S_HT_LAYER_MAX (layerHeight l)) s =
      htLayerSign l (layerHeight l) (posRem / 2 ^ layerHeight l) (posRem % 2 ^ layerHeight l)
        sk msgRoot >>= cont := by
  let hp := layerHeight l
  let leafIdx := posRem % 2 ^ hp
  let treeIdx := posRem / 2 ^ hp
  have hhp_le : hp ≤ 9 := by dsimp only [hp]; fin_cases l <;> decide
  have hleaf_lt_hp : leafIdx < 2 ^ hp := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have hleaf_lt9 : leafIdx < 2 ^ 9 := lt_of_lt_of_le hleaf_lt_hp (Nat.pow_le_pow_right (by omega) hhp_le)
  have htree_lt : treeIdx < 2 ^ 44 := lt_of_le_of_lt (Nat.div_le_self _ _) hpos
  have hdst_lt_2000 : dst < 0x2000 := by
    have : layerSigBytes hp ≥ 3 := by unfold layerSigBytes WOTS_CTR_BYTES; omega
    omega
  -- Step 1: idx 151..156 (select hp = 9 or 8)
  obtain ⟨steps1, st1, hst1_le, hsteps1, h1_pc, h1_s6, h1_regs, h1_mem⟩ :=
    steps_htLoopSelect l s hpc hs4 hs9
  -- Step 2: blkSignHtPreGrind (idx 156..166)
  have h1_gp : st1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE :=
    (h1_regs gp (by decide) (by decide)).trans hgp
  have h1_s11 : st1.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    (h1_regs s11 (by decide) (by decide)).trans hs11
  have hblkP := (pathRun_sound cfgNA signImage (pcAt IDX_procWotsGrind) st1 20 (pcAt IDX_htHpOk)
    stGpS11 blkSignHtPreGrind.res blkSignHtPreGrind (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st1 (pcAt IDX_htHpOk) h1_pc h1_gp h1_s11] at hblkP
  set st2 := blkSignHtPreGrind.res.toState st1
  rcases blkSignHtPreGrind_regs st1 with
    ⟨h2_pc, h2_ra, h2_sp', h2_gp, h2_s11, h2_s4', _h2_s5', h2_s6', h2_s7', h2_s8', h2_s9', h2_s10', h2_a0'⟩
  have hm2 := blkSignHtPreGrind_mem st1
  have h1_s7 : st1.getReg s7 = BitVec.ofNat 64 posRem := (h1_regs s7 (by decide) (by decide)).trans hs7
  have h1_s9 : st1.getReg s9 = BitVec.ofNat 64 l.val := (h1_regs s9 (by decide) (by decide)).trans hs9
  have h2_leaf : st1.getReg s7 &&&
      (((1#64 : Word) <<< ((st1.getReg s6).toNat % 64)) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 leafIdx := by
    rw [h1_s7, h1_s6]; exact ht_mask_and_eq posRem hp hpos hhp_le
  have h2_tree : st1.getReg s7 >>> ((st1.getReg s6).toNat % 64) = BitVec.ofNat 64 treeIdx := by
    rw [h1_s7, h1_s6]; exact ht_srl_eq posRem hp hpos hhp_le
  have h2_s10 : st2.getReg s10 = w0Base l treeIdx := by
    rw [h2_s10', h2_tree, h1_s9]; exact ht_w0Base_eq l treeIdx htree_lt
  have h2_a0 : st2.getReg a0 = BitVec.ofNat 64 leafIdx := h2_a0'.trans h2_leaf
  have h2_tgt : st2.getMem 0x3368#64 = BitVec.ofNat 64 leafIdx := hm2.1.trans h2_leaf
  have h2_sp : st2.getReg sp = s.getReg sp :=
    h2_sp'.trans (h1_regs sp (by decide) (by decide))
  have h2_s4 : st2.getReg s4 = 5#64 :=
    h2_s4'.trans ((h1_regs s4 (by decide) (by decide)).trans hs4)
  have h2_s6 : st2.getReg s6 = BitVec.ofNat 64 hp := h2_s6'.trans h1_s6
  have h2_s7 : st2.getReg s7 = BitVec.ofNat 64 treeIdx := h2_s7'.trans h2_tree
  have h2_s8 : st2.getReg s8 = BitVec.ofNat 64 dst :=
    h2_s8'.trans ((h1_regs s8 (by decide) (by decide)).trans hs8)
  have h2_s9 : st2.getReg s9 = BitVec.ofNat 64 l.val := h2_s9'.trans h1_s9
  have h2_mem_ne : ∀ a : Word, a ≠ 0x3368#64 → st2.getMem a = s.getMem a := fun a hne =>
    (hm2.2 a hne).trans (h1_mem a)
  -- Execute steps1 + blkSignHtPreGrind
  let fuel_post_grind := fuel + (5 - steps1) + 1 + blkSignHtCallXmss.res.steps +
    S_XMSS_S_MAX hp + S_HT_LAYER_POST hp
  have hfuel_split : fuel + S_HT_LAYER_MAX hp =
      (fuel_post_grind + S_WOTS_GRIND_MAX) + (steps1 + blkSignHtPreGrind.res.steps) := by
    dsimp only [fuel_post_grind]; unfold S_HT_LAYER_MAX; omega
  rw [hfuel_split, SignHt.map_execute_steps (Steps.trans hsteps1 hblkP)]
  -- Step 3: exec_wotsGrind
  conv_rhs => simp only [htLayerSign, bind_assoc]
  exact exec_wotsGrind l treeIdx leafIdx msgRoot (by omega) st2 fuel_post_grind
    (fun r => k (r.charge (steps1 + blkSignHtPreGrind.res.cycles) 0))
    (fun gres => (match gres.1 with
      | none => pure (none, gres.2)
      | some (wotsCtr, dig) => do
          let (root, auth, sigOpt) ← xmssTree l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0
          let wotsSig := sigOpt.getD (fun _ => 0#128)
          pure (some (root, ⟨wotsCtr, wotsSig, auth⟩), gres.2 + xmssTreeCompressions hp)) >>= cont)
    h2_pc h2_gp h2_s11 h2_s10 h2_a0 (by rw [h2_ra]; decide)
    ((h2_mem_ne 0x3340#64 (by decide)).trans hmr0)
    ((h2_mem_ne 0x3348#64 (by decide)).trans hmr1)
    (fun gres st3 fuel3 cycG hfuel3 hcycG h3_pc h3_cs h3_mem h3_res => by
      have h3_pc' : st3.pc = pcAt 167 := h3_pc.trans h2_ra
      have hf167 : fetch signImage st3 = some (.base (.BEQ a0 zero 0x6C#13)) :=
        fetch_sign (i := 167) h3_pc' rfl
      cases hgr : gres.1 with
      | none =>
        rw [hgr] at h3_res
        simp only [pure_bind]
        have h167 : Steps signImage st3 1 1 (st3.setPC (pcAt IDX_haltFail)) :=
          (step_beq_taken hf167 (by rw [h3_res, getReg_zero])).of_state_eq
            (by rw [h3_pc']; congr 1)
        have hfuel_f : fuel3 = (fuel3 - 1) + 1 := by
          dsimp only [fuel_post_grind] at hfuel3; omega
        rw [hfuel_f, SignHt.map_execute_steps h167]
        have hch : (fun r : Execution => k (((r.charge 1 0).charge cycG gres.2).charge
            (steps1 + blkSignHtPreGrind.res.cycles) 0)) =
            (fun r : Execution => k (r.charge (steps1 + blkSignHtPreGrind.res.cycles + cycG + 1) gres.2)) := by
          funext r; congr 1
          simp only [Execution.charge, Nat.zero_add]; congr 1; omega
        rw [hch]
        exact hcont (none, gres.2) (st3.setPC (pcAt IDX_haltFail)) (fuel3 - 1)
          (steps1 + blkSignHtPreGrind.res.cycles + cycG + 1)
          (by dsimp only [fuel_post_grind] at hfuel3; omega)
          (by unfold C_HT_LAYER_MAX; omega) rfl
      | some wd =>
        rcases wd with ⟨wotsCtr, dig⟩
        rw [hgr] at h3_res
        rcases h3_res with ⟨h3_a0, h3_ctr, h3_digs⟩
        -- Step 167: beq a0 zero NOT taken (a0 = 1)
        have h167 : Steps signImage st3 1 1 (st3.setPC (pcAt 168)) :=
          (step_beq_not_taken hf167 (by rw [h3_a0, getReg_zero]; decide)).of_state_eq
            (by rw [h3_pc']; congr 1)
        set st3b := st3.setPC (pcAt 168)
        have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h3_cs.2.1.trans h2_gp
        have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
          h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2_s11
        -- blkSignHtCallXmss (idx 168..170)
        have hblkX := (pathRun_sound cfgNA signImage (pcAt IDX_procXmssTreeSign) st3b 10 (pcAt 168)
          stGpS11 blkSignHtCallXmss.res blkSignHtCallXmss (by intro _ h; cases h)).1
        rw [stGpS11_toState_eq st3b (pcAt 168) rfl h3_gp h3_s11] at hblkX
        set st4 := blkSignHtCallXmss.res.toState st3b
        rcases blkSignHtCallXmss_regs st3b with
          ⟨h4_pc, h4_ra, h4_sp', h4_gp, h4_s11, h4_s4', h4_s6', h4_s7', h4_s8', h4_s9', h4_s10', h4_a0', h4_a1⟩
        have h4_mem : ∀ a : Word, st4.getMem a = st3.getMem a := fun a =>
          blkSignHtCallXmss_mem st3b a
        have h4_sp : st4.getReg sp = s.getReg sp := h4_sp'.trans (h3_cs.1.trans h2_sp)
        have h4_s4 : st4.getReg s4 = 5#64 := h4_s4'.trans (h3_cs.2.2.2.2.2.2.1.trans h2_s4)
        have h4_s6 : st4.getReg s6 = BitVec.ofNat 64 hp :=
          h4_s6'.trans (h3_cs.2.2.2.2.2.2.2.2.1.trans h2_s6)
        have h4_s7 : st4.getReg s7 = BitVec.ofNat 64 treeIdx :=
          h4_s7'.trans (h3_cs.2.2.2.2.2.2.2.2.2.1.trans h2_s7)
        have h4_s8 : st4.getReg s8 = BitVec.ofNat 64 dst :=
          h4_s8'.trans (h3_cs.2.2.2.2.2.2.2.2.2.2.1.trans h2_s8)
        have h4_s9 : st4.getReg s9 = BitVec.ofNat 64 l.val :=
          h4_s9'.trans (h3_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s9)
        have h4_s10 : st4.getReg s10 = w0Base l treeIdx :=
          h4_s10'.trans (h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10)
        have h4_a0 : st4.getReg a0 = BitVec.ofNat 64 hp :=
          h4_a0'.trans (h3_cs.2.2.2.2.2.2.2.2.1.trans h2_s6)
        have h4_sk : SkLoaded sk st4 :=
          ⟨(h4_mem 0x20#64).trans ((h3_mem 0x20#64 (by unfold OutsideGrindMem; decide)).trans
             ((h2_mem_ne 0x20#64 (by decide)).trans hsk.1)),
           (h4_mem 0x28#64).trans ((h3_mem 0x28#64 (by unfold OutsideGrindMem; decide)).trans
             ((h2_mem_ne 0x28#64 (by decide)).trans hsk.2.1)),
           (h4_mem 0x30#64).trans ((h3_mem 0x30#64 (by unfold OutsideGrindMem; decide)).trans
             ((h2_mem_ne 0x30#64 (by decide)).trans hsk.2.2.1)),
           (h4_mem 0x38#64).trans ((h3_mem 0x38#64 (by unfold OutsideGrindMem; decide)).trans
             ((h2_mem_ne 0x38#64 (by decide)).trans hsk.2.2.2))⟩
        have h4_tgt : st4.getMem 0x3368#64 = BitVec.ofNat 64 leafIdx :=
          (h4_mem 0x3368#64).trans ((h3_mem 0x3368#64 (by unfold OutsideGrindMem; decide)).trans h2_tgt)
        have h4_digs : WotsDigitsMem (wotsDigit dig) st4 :=
          WotsDigitsMem_of_mem_eq (WotsDigitsLoaded_to_Mem h3_digs) (fun a _ _ => h4_mem a)
        have h4_ctr : st4.getMem 0x3358#64 = wotsCtr.zeroExtend 64 := (h4_mem 0x3358#64).trans h3_ctr
        have h4_bytes_lo : ∀ a : Word, a.toNat < dst → st4.getByte a = s.getByte a := fun a ha => by
          have hal_lt : (alignToDword a).toNat < 0x2000 := by
            rw [alignToDword_toNat]; omega
          have hne_tgt : alignToDword a ≠ 0x3368#64 := by
            intro he; rw [he] at hal_lt; simp at hal_lt
          have hout_g : OutsideGrindMem (alignToDword a) := by
            unfold OutsideGrindMem
            exact ⟨Or.inl hal_lt, Or.inl (by omega), Or.inl (by omega), by omega⟩
          exact getByte_eq_of_getMem_eq
            ((h4_mem _).trans ((h3_mem _ hout_g).trans (h2_mem_ne _ hne_tgt)))
        -- Execute 167 + blkSignHtCallXmss
        have hfuel4 : fuel3 = (fuel3 - (1 + blkSignHtCallXmss.res.steps)) +
            (1 + blkSignHtCallXmss.res.steps) := by
          dsimp only [fuel_post_grind] at hfuel3; omega
        rw [hfuel4, SignHt.map_execute_steps (Steps.trans h167 hblkX)]
        simp only [bind_assoc, pure_bind]
        -- Step 4: exec_xmssTreeSign
        exact exec_xmssTreeSign l treeIdx leafIdx sk (wotsDigit dig) hleaf_lt9 hp 0 st4
          (fuel3 - (1 + blkSignHtCallXmss.res.steps))
          (fun r => k (((r.charge (1 + blkSignHtCallXmss.res.cycles) 0).charge cycG gres.2).charge
            (steps1 + blkSignHtPreGrind.res.cycles) 0))
          (fun xres => cont (some (xres.1, ⟨wotsCtr, xres.2.2.getD (fun _ => 0#128), xres.2.1⟩),
            gres.2 + xmssTreeCompressions hp))
          hhp_le (by rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by omega) hhp_le) (Nat.zero_mod _)
          (by dsimp only [fuel_post_grind] at hfuel3; omega)
          h4_pc (by rw [h4_sp]; omega) (by rw [h4_sp]; exact hsp_hi) (by rw [h4_sp]; exact hsp_al)
          h4_gp h4_s11 h4_s10 h4_a0 h4_a1
          (by rw [h4_ra]; decide) h4_sk h4_tgt h4_digs
          (fun root auth sigOpt st5 stepsX cycX hstX hcyX h5_pc h5_a0 h5_a1 h5_cs h5_in h5_fr _ => by
            obtain ⟨h5_auth, wsig, hsig_eq, h5_wsig⟩ := h5_in ⟨Nat.zero_le _, by omega⟩
            subst hsig_eq
            have h5_pc' : st5.pc = pcAt 171 := h5_pc.trans h4_ra
            have h5_sp : st5.getReg sp = s.getReg sp := h5_cs.1.trans h4_sp
            have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1.trans h4_gp
            have h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
              h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h4_s11
            have h5_s4 : st5.getReg s4 = 5#64 := h5_cs.2.2.2.2.2.2.1.trans h4_s4
            have h5_s6 : st5.getReg s6 = BitVec.ofNat 64 hp := h5_cs.2.2.2.2.2.2.2.2.1.trans h4_s6
            have h5_s7 : st5.getReg s7 = BitVec.ofNat 64 treeIdx := h5_cs.2.2.2.2.2.2.2.2.2.1.trans h4_s7
            have h5_s8 : st5.getReg s8 = BitVec.ofNat 64 dst := h5_cs.2.2.2.2.2.2.2.2.2.2.1.trans h4_s8
            have h5_s9 : st5.getReg s9 = BitVec.ofNat 64 l.val := h5_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans h4_s9
            have h5_out_lo : ∀ a : Word, a.toNat < 0x2000 → st5.getMem a = st4.getMem a := fun a ha =>
              h5_fr a ⟨Or.inl ha, Or.inl (by omega), by intro he; subst he; simp at ha, Or.inl (by omega)⟩
            have h5_sk : SkLoaded sk st5 :=
              ⟨(h5_out_lo 0x20#64 (by decide)).trans h4_sk.1,
               (h5_out_lo 0x28#64 (by decide)).trans h4_sk.2.1,
               (h5_out_lo 0x30#64 (by decide)).trans h4_sk.2.2.1,
               (h5_out_lo 0x38#64 (by decide)).trans h4_sk.2.2.2⟩
            have h5_ctr : st5.getMem 0x3358#64 = wotsCtr.zeroExtend 64 :=
              (h5_fr 0x3358#64 ⟨Or.inr (by decide), Or.inr (by decide), by decide, Or.inl (by decide)⟩).trans h4_ctr
            -- Step 5: steps_htLayerCopy (idx 171..190)
            obtain ⟨st6, hstepsC, h6_pc, h6_sp, h6_gp, h6_s11, h6_s4, h6_s7, h6_s8, h6_s9,
              h6_r0, h6_r1, h6_sk, h6_layer, h6_bytes⟩ :=
              steps_htLayerCopy l treeIdx dst sk root wotsCtr wsig auth hdst_lo hdst_hi st5
                h5_pc' h5_gp h5_s11 h5_s4 h5_s6 h5_s7 h5_s8 h5_s9 h5_a0 h5_a1 h5_sk h5_ctr h5_wsig h5_auth
            have hfuel5 : fuel3 - (1 + blkSignHtCallXmss.res.steps) - stepsX =
                (fuel3 - (1 + blkSignHtCallXmss.res.steps) - stepsX - S_HT_LAYER_POST hp) +
                S_HT_LAYER_POST hp := by
              dsimp only [fuel_post_grind] at hfuel3; omega
            rw [hfuel5, SignHt.map_execute_steps hstepsC]
            let cycTot := steps1 + blkSignHtPreGrind.res.cycles + cycG + 1 +
              blkSignHtCallXmss.res.cycles + cycX + S_HT_LAYER_POST hp
            have hch : (fun r : Execution => k (((((r.charge (S_HT_LAYER_POST hp) 0).charge cycX
                (xmssTreeCompressions hp)).charge (1 + blkSignHtCallXmss.res.cycles) 0).charge
                cycG gres.2).charge (steps1 + blkSignHtPreGrind.res.cycles) 0)) =
                (fun r : Execution => k (r.charge cycTot (gres.2 + xmssTreeCompressions hp))) := by
              funext r; congr 1
              simp only [Execution.charge, cycTot, Nat.zero_add]; congr 1 <;> omega
            rw [hch]
            exact hcont (some (root, ⟨wotsCtr, wsig, auth⟩), gres.2 + xmssTreeCompressions hp)
              st6 (fuel3 - (1 + blkSignHtCallXmss.res.steps) - stepsX - S_HT_LAYER_POST hp) cycTot
              (by dsimp only [fuel_post_grind] at hfuel3; omega)
              (by dsimp only [cycTot, hp] at *; unfold C_HT_LAYER_MAX; omega)
              ⟨h6_pc, h6_sp.trans h5_sp, h6_gp, h6_s11, h6_s4, h6_s7, h6_s8, h6_s9,
               h6_r0, h6_r1, h6_sk, h6_layer, fun a ha => by
                 rw [h6_bytes a ha]
                 have hal_lt : (alignToDword a).toNat < 0x2000 := by
                   rw [alignToDword_toNat]; omega
                 exact (getByte_eq_of_getMem_eq (h5_out_lo _ hal_lt)).trans (h4_bytes_lo a ha)⟩))

/-! ### 7. Full 5-layer hypertree + halt refinement (`exec_htSign_and_halt`, `idx 151..196`) -/

def S_HT_SIGN_MAX : Nat :=
  S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 9 +
  S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 8 + 4

def C_HT_SIGN_MAX : Nat :=
  C_HT_LAYER_MAX 9 + C_HT_LAYER_MAX 9 + C_HT_LAYER_MAX 9 +
  C_HT_LAYER_MAX 9 + C_HT_LAYER_MAX 8 + 4

private theorem layerPos_succ_eq (pos : BitVec 44) :
    layerPos pos (0 : Fin 5) = pos.toNat ∧
    layerPos pos (0 : Fin 5) / 2 ^ 9 = layerPos pos (1 : Fin 5) ∧
    layerPos pos (1 : Fin 5) / 2 ^ 9 = layerPos pos (2 : Fin 5) ∧
    layerPos pos (2 : Fin 5) / 2 ^ 9 = layerPos pos (3 : Fin 5) ∧
    layerPos pos (3 : Fin 5) / 2 ^ 9 = layerPos pos (4 : Fin 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [layerPos, layerPosShift, Nat.div_div_eq_div_mul]

private theorem exec_htSign_fail_helper {α : Type} (s : MachineState) (fuel cyc comp : Nat)
    (k : Execution → α) (f : Option HtSig × Nat → α)
    (hfuel : 3 ≤ fuel) (hcyc : cyc + 3 ≤ C_HT_SIGN_MAX)
    (hpc : s.pc = pcAt IDX_haltFail)
    (hfail : ∀ (comp : Nat) (exec : Execution),
      exec.exit = .failure → exec.cycles ≤ C_HT_SIGN_MAX → exec.compressions = comp →
      k exec = f (none, comp)) :
    (fun r => k (r.charge cyc comp)) <$> Riscv.execute signImage fuel s =
      pure (f (none, comp)) := by
  rw [show fuel = (fuel - 3) + 3 by omega, exec_haltFail_sign s (fuel - 3) hpc, map_pure]
  congr 1
  exact hfail comp _ rfl (by simp only [Execution.charge]; omega)
    (by simp only [Execution.charge, Nat.add_zero])

theorem exec_htSign_and_halt {α : Type} (sk : SecretKey) (pos : BitVec 44) (forsRoot : Bytes 16)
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
    (hmr0 : s.getMem 0x3340#64 = lo64 forsRoot)
    (hmr1 : s.getMem 0x3348#64 = hi64 forsRoot)
    (hfail : ∀ (comp : Nat) (exec : Execution),
      exec.exit = .failure →
      exec.cycles ≤ C_HT_SIGN_MAX →
      exec.compressions = comp →
      k exec = f (none, comp))
    (hok : ∀ (htSig : HtSig) (comp : Nat) (exec : Execution),
      exec.exit = .success →
      exec.cycles ≤ C_HT_SIGN_MAX →
      exec.compressions = comp →
      HtSigBytesLoaded htSig exec.state →
      (∀ a : Word, a.toNat < ADDR_SIGNATURE + OFF_HT_L0 → exec.state.getByte a = s.getByte a) →
      k exec = f (some htSig, comp)) :
    k <$> Riscv.execute signImage (fuel + S_HT_SIGN_MAX) s = f <$> htSign sk pos forsRoot := by
  have hpos_lt : pos.toNat < 2 ^ 44 := pos.isLt
  have hpos_eq := layerPos_succ_eq pos
  have hpos1_lt : layerPos pos (1 : Fin 5) < 2 ^ 44 := by
    rw [← hpos_eq.2.1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [hpos_eq.1]; exact hpos_lt)
  have hpos2_lt : layerPos pos (2 : Fin 5) < 2 ^ 44 := by
    rw [← hpos_eq.2.2.1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos1_lt
  have hpos3_lt : layerPos pos (3 : Fin 5) < 2 ^ 44 := by
    rw [← hpos_eq.2.2.2.1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos2_lt
  have hpos4_lt : layerPos pos (4 : Fin 5) < 2 ^ 44 := by
    rw [← hpos_eq.2.2.2.2]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos3_lt
  have hs7_0 : s.getReg s7 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5)) := by
    rw [hs7, hpos_eq.1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hoff1 : ADDR_SIGNATURE + OFF_HT_L0 + layerSigBytes 9 = ADDR_SIGNATURE + OFF_HT_L1 := by decide
  have hoff2 : ADDR_SIGNATURE + OFF_HT_L1 + layerSigBytes 9 = ADDR_SIGNATURE + OFF_HT_L2 := by decide
  have hoff3 : ADDR_SIGNATURE + OFF_HT_L2 + layerSigBytes 9 = ADDR_SIGNATURE + OFF_HT_L3 := by decide
  have hoff4 : ADDR_SIGNATURE + OFF_HT_L3 + layerSigBytes 9 = ADDR_SIGNATURE + OFF_HT_L4 := by decide
  have hdst_end : ADDR_SIGNATURE + OFF_HT_L4 + layerSigBytes 8 = 0x1104 := by decide
  have hmap_rhs : f <$> htSign sk pos forsRoot = htSign sk pos forsRoot >>= (fun x => pure (f x)) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmap_rhs]
  unfold htSign
  simp only [bind_assoc]
  -- Layer 0 (hp = 9)
  let fuel0 := fuel + S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 9 + S_HT_LAYER_MAX 8 + 4
  rw [show fuel + S_HT_SIGN_MAX = fuel0 + S_HT_LAYER_MAX 9 by dsimp only [fuel0]; unfold S_HT_SIGN_MAX; omega]
  exact exec_htLayerSign (0 : Fin 5) (layerPos pos (0 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L0) sk forsRoot
    (by rw [hpos_eq.1]; exact hpos_lt) (le_refl _) (by decide) s fuel0 k _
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
        rw [h0] at h1_post
        simp only [bind_assoc]
        rcases h1_post with ⟨h1_pc, h1_sp, h1_gp, h1_s11, h1_s4, h1_s7, h1_s8, h1_s9,
          h1_r0, h1_r1, h1_sk, h1_l0, h1_b0⟩
        change st1.getReg s7 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5) / 2 ^ 9) at h1_s7
        change st1.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0 + layerSigBytes 9) at h1_s8
        rw [hpos_eq.2.1] at h1_s7
        rw [hoff1] at h1_s8
        -- Layer 1 (hp = 9)
        let fuel1b := fuel1 - S_HT_LAYER_MAX 9
        rw [show fuel1 = fuel1b + S_HT_LAYER_MAX 9 by dsimp only [fuel1b, fuel0] at hfuel1 ⊢; omega]
        exact exec_htLayerSign (1 : Fin 5) (layerPos pos (1 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L1) sk root0
          hpos1_lt (by decide) (by decide) st1 fuel1b (fun r => k (r.charge cyc0 r0.2)) _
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
              rw [h1] at h2_post
              simp only [bind_assoc]
              rcases h2_post with ⟨h2_pc, h2_sp, h2_gp, h2_s11, h2_s4, h2_s7, h2_s8, h2_s9,
                h2_r0, h2_r1, h2_sk, h2_l1, h2_b1⟩
              change st2.getReg s7 = BitVec.ofNat 64 (layerPos pos (1 : Fin 5) / 2 ^ 9) at h2_s7
              change st2.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1 + layerSigBytes 9) at h2_s8
              rw [hpos_eq.2.2.1] at h2_s7
              rw [hoff2] at h2_s8
              -- Layer 2 (hp = 9)
              let fuel2b := fuel2 - S_HT_LAYER_MAX 9
              rw [show fuel2 = fuel2b + S_HT_LAYER_MAX 9 by
                dsimp only [fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 ⊢; omega]
              exact exec_htLayerSign (2 : Fin 5) (layerPos pos (2 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L2) sk root1
                hpos2_lt (by decide) (by decide) st2 fuel2b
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
                    rw [h2] at h3_post
                    simp only [bind_assoc]
                    rcases h3_post with ⟨h3_pc, h3_sp, h3_gp, h3_s11, h3_s4, h3_s7, h3_s8, h3_s9,
                      h3_r0, h3_r1, h3_sk, h3_l2, h3_b2⟩
                    change st3.getReg s7 = BitVec.ofNat 64 (layerPos pos (2 : Fin 5) / 2 ^ 9) at h3_s7
                    change st3.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2 + layerSigBytes 9) at h3_s8
                    rw [hpos_eq.2.2.2.1] at h3_s7
                    rw [hoff3] at h3_s8
                    -- Layer 3 (hp = 9)
                    let fuel3b := fuel3 - S_HT_LAYER_MAX 9
                    rw [show fuel3 = fuel3b + S_HT_LAYER_MAX 9 by
                      dsimp only [fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 ⊢; omega]
                    exact exec_htLayerSign (3 : Fin 5) (layerPos pos (3 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L3) sk root2
                      hpos3_lt (by decide) (by decide) st3 fuel3b
                      (fun r => k (r.charge (cyc0 + cyc1 + cyc2) (r0.2 + r1.2 + r2.2))) _
                      h3_pc (by rw [h3_sp, h2_sp, h1_sp]; exact hsp_lo)
                      (by rw [h3_sp, h2_sp, h1_sp]; exact hsp_hi)
                      (by rw [h3_sp, h2_sp, h1_sp]; exact hsp_al)
                      h3_gp h3_s11 h3_s4 h3_s7 h3_s8 h3_s9 h3_sk h3_r0 h3_r1
                      (fun r3 st4 fuel4 cyc3 hfuel4 hcyc3 h4_post => by
                        have hcyc3' : cyc3 ≤ C_HT_LAYER_MAX 9 := hcyc3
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
                          rw [h3] at h4_post
                          simp only [bind_assoc]
                          rcases h4_post with ⟨h4_pc, h4_sp, h4_gp, h4_s11, h4_s4, h4_s7, h4_s8, h4_s9,
                            h4_r0, h4_r1, h4_sk, h4_l3, h4_b3⟩
                          change st4.getReg s7 = BitVec.ofNat 64 (layerPos pos (3 : Fin 5) / 2 ^ 9) at h4_s7
                          change st4.getReg s8 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3 + layerSigBytes 9) at h4_s8
                          rw [hpos_eq.2.2.2.2] at h4_s7
                          rw [hoff4] at h4_s8
                          -- Layer 4 (hp = 8)
                          let fuel4b := fuel4 - S_HT_LAYER_MAX 8
                          rw [show fuel4 = fuel4b + S_HT_LAYER_MAX 8 by
                            dsimp only [fuel4b, fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 hfuel4 ⊢; omega]
                          exact exec_htLayerSign (4 : Fin 5) (layerPos pos (4 : Fin 5)) (ADDR_SIGNATURE + OFF_HT_L4) sk root3
                            hpos4_lt (by decide) (by decide) st4 fuel4b
                            (fun r => k (r.charge (cyc0 + cyc1 + cyc2 + cyc3) (r0.2 + r1.2 + r2.2 + r3.2))) _
                            h4_pc (by rw [h4_sp, h3_sp, h2_sp, h1_sp]; exact hsp_lo)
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
                                rcases h5_post with ⟨h5_pc, _, _, _, h5_s4, _, _, h5_s9,
                                  _, _, _, h5_l4, h5_b4⟩
                                -- Final loop check: idx 151 beq s9 s4 TAKEN (5 = 5) -> htDone (191)
                                have hf151 : fetch signImage st5 = some (.base (.BEQ s9 s4 0xA0#13)) :=
                                  fetch_sign (i := IDX_htLoop) h5_pc rfl
                                have h151 : Steps signImage st5 1 1 (st5.setPC (pcAt IDX_htDone)) :=
                                  (step_beq_taken hf151 (by rw [h5_s9, h5_s4]; rfl)).of_state_eq
                                    (by rw [h5_pc]; congr 1)
                                have hfuel_end : fuel5 = ((fuel5 - 4) + 3) + 1 := by
                                  dsimp only [fuel4b, fuel3b, fuel2b, fuel1b, fuel0] at hfuel1 hfuel2 hfuel3 hfuel4 hfuel5
                                  omega
                                rw [hfuel_end, SignHt.map_execute_steps h151,
                                  exec_haltOk_sign (st5.setPC (pcAt IDX_htDone)) (fuel5 - 4) rfl,
                                  map_pure]
                                congr 1
                                let stEnd := (((st5.setPC (pcAt IDX_htDone)).setReg t0 1#64).setReg a0 0#64).setPC (pcAt 193)
                                have hend_byte : ∀ a : Word, stEnd.getByte a = st5.getByte a := fun a => by
                                  simp only [stEnd, getByte_setPC, getByte_setReg]
                                have hht_loaded : HtSigBytesLoaded ⟨l0, l1, l2, l3, l4⟩ stEnd := by
                                  apply htSigBytesLoaded_of_layers ⟨l0, l1, l2, l3, l4⟩ stEnd
                                  · intro i hi
                                    have hlt : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0 + i)).toNat <
                                        ADDR_SIGNATURE + OFF_HT_L1 := by
                                      rw [BitVec.toNat_ofNat]
                                      unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L1 layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL at *
                                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                                    rw [hend_byte, h5_b4 _ (by unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L4 at *; omega),
                                      h4_b3 _ (by unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L3 at *; omega),
                                      h3_b2 _ (by unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L2 at *; omega),
                                      h2_b1 _ hlt]
                                    exact h1_l0 i hi
                                  · intro i hi
                                    have hlt : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1 + i)).toNat <
                                        ADDR_SIGNATURE + OFF_HT_L2 := by
                                      rw [BitVec.toNat_ofNat]
                                      unfold ADDR_SIGNATURE OFF_HT_L1 OFF_HT_L2 layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL at *
                                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                                    rw [hend_byte, h5_b4 _ (by unfold ADDR_SIGNATURE OFF_HT_L2 OFF_HT_L4 at *; omega),
                                      h4_b3 _ (by unfold ADDR_SIGNATURE OFF_HT_L2 OFF_HT_L3 at *; omega),
                                      h3_b2 _ hlt]
                                    exact h2_l1 i hi
                                  · intro i hi
                                    have hlt : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2 + i)).toNat <
                                        ADDR_SIGNATURE + OFF_HT_L3 := by
                                      rw [BitVec.toNat_ofNat]
                                      unfold ADDR_SIGNATURE OFF_HT_L2 OFF_HT_L3 layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL at *
                                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                                    rw [hend_byte, h5_b4 _ (by unfold ADDR_SIGNATURE OFF_HT_L3 OFF_HT_L4 at *; omega),
                                      h4_b3 _ hlt]
                                    exact h3_l2 i hi
                                  · intro i hi
                                    have hlt : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3 + i)).toNat <
                                        ADDR_SIGNATURE + OFF_HT_L4 := by
                                      rw [BitVec.toNat_ofNat]
                                      unfold ADDR_SIGNATURE OFF_HT_L3 OFF_HT_L4 layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL at *
                                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                                    rw [hend_byte, h5_b4 _ hlt]
                                    exact h4_l3 i hi
                                  · intro i hi
                                    rw [hend_byte]; exact h5_l4 i hi
                                exact hok ⟨l0, l1, l2, l3, l4⟩ (r0.2 + r1.2 + r2.2 + r3.2 + r4.2) _
                                  rfl
                                  (by simp only [Execution.charge]; unfold C_HT_SIGN_MAX; omega)
                                  (by simp only [Execution.charge, Nat.add_zero])
                                  hht_loaded
                                  (fun a ha => by
                                    change stEnd.getByte a = s.getByte a
                                    rw [hend_byte,
                                      h5_b4 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L4 at *; omega),
                                      h4_b3 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L3 at *; omega),
                                      h3_b2 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L2 at *; omega),
                                      h2_b1 a (by unfold ADDR_SIGNATURE OFF_HT_L0 OFF_HT_L1 at *; omega),
                                      h1_b0 a ha]))))))

end ShrincsGolfCandidate.W2.Ref.SignHtDriver

#print axioms ShrincsGolfCandidate.W2.Ref.SignHtDriver.exec_htSign_and_halt
#print axioms ShrincsGolfCandidate.W2.Ref.SignHtDriver.readBuffer_encodeSig
