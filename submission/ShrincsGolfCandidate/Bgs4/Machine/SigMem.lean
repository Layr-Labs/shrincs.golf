import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Signature Memory ↔ `ParsedSig` / `encodeSig` / `decodeSig` Bridges (`Bgs4-S1`, `S = 2,998 B`)

Zero-`sorry` bridges between RV64IM signature memory at `LAYOUT_SIG = 80` (`S_BYTES = 2982`) and
`Scheme.{ParsedSig, encodeSig, decodeSig}`:
1. `sigNodeAt_of_sigBytes`: `decodeSig sig = some p` ⇒ `SigNodeAt s k.val (p.nodes k)` for all `184` nodes.
2. `sigR_of_sigBytes`: `decodeSig sig = some p` ⇒ words `LAYOUT_SIG` and `LAYOUT_SIG + 8` hold `p.r`.
3. `sigCtrBytes_of_sigBytes` & `sigCtrFields_of_decodeSig`: connects the 15 packed counter bytes at
   `LAYOUT_SIG + OFF_CTR` (`2967..2997`) to `unpackCtrs_spec`'s `v120 : BitVec 120` and `ParsedSig`.
4. `readBuffer_eq_encodeSig` & `readBuffer_eq_encodeSig_packed`: reconstructs `encodeSig p` from
   `R` words, `SigNodeAt` for all `184` nodes, and the 15 packed counter bytes (`packCtrs_spec`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-- From signature bytes in memory and `decodeSig sig = some p`, every node `k : Fin 184` satisfies
    `SigNodeAt s k.val (p.nodes k)`. -/
theorem pad_false_of_decode {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.getLsbD 23735 = false := by
  cases hs : sig.getLsbD 23735 with
  | false => rfl
  | true => simp [decodeSig,hs] at h

theorem sigNodeAt_of_sigBytes (s : MachineState) (sig : Bytes S_BYTES) (p : ParsedSig)
    (hbytes : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hdec : decodeSig sig = some p) (k : Fin TOTAL_NODES) :
    SigNodeAt s k.val (p.nodes k) := by
  have hbase_al : (BitVec.ofNat 64 LAYOUT_SIG).toNat % 8 = 0 := by decide
  have hbytes' : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) =
      sig.extractLsb' (8 * i) 8 := by
    intro i hi
    have hadd : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i = BitVec.ofNat 64 (LAYOUT_SIG + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hadd]; exact hbytes i hi
  have clearInput := pad_false_of_decode hdec
  unfold decodeSig at hdec
  simp only [clearInput, Bool.false_eq_true, ↓reduceIte] at hdec
  injection hdec with hp
  subst hp
  have hk := k.isLt
  have hlo0 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val)) =
      sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 64 := by
    have hm := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
      (by simp [LAYOUT_SIG, S_BYTES]) hbytes' (2 + 2 * k.val)
      (by simp [TOTAL_NODES, S_BYTES] at *; omega)
    have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * (2 + 2 * k.val)) =
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG, OFF_NODES]; omega
    rw [ha] at hm
    simpa [OFF_NODES, show 64 * (2 + 2 * k.val) = 8 * (16 + 16 * k.val) by omega] using hm
  have hlo1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (OFF_NODES + 16 * k.val) + 64) 64 := by
    have hm := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
      (by simp [LAYOUT_SIG, S_BYTES]) hbytes' (2 + 2 * k.val + 1)
      (by simp [TOTAL_NODES, S_BYTES] at *; omega)
    have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * (2 + 2 * k.val + 1)) =
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG, OFF_NODES]; omega
    rw [ha] at hm
    simpa [OFF_NODES, show 64 * (2 + 2 * k.val + 1) = 8 * (16 + 16 * k.val) + 64 by omega] using hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold nodeLo0; dsimp only; unfold mkNode
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
      decide_true, Bool.true_and, show i < 128 by omega, ↓reduceIte]
    exact congrArg sig.getLsbD (by unfold OFF_NODES; omega)
  · rw [hlo1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold nodeLo1; dsimp only; unfold mkNode
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
      decide_true, Bool.true_and, show 64 + i < 128 by omega, ↓reduceIte]
    exact congrArg sig.getLsbD (by unfold OFF_NODES; omega)
  · rw [nodeHi_mkNode]
    have hb := hbytes (OFF_HI + k.val / 8) (by simp [OFF_HI, TOTAL_NODES, S_BYTES] at *; omega)
    rw [show LAYOUT_SIG + (OFF_HI + k.val / 8) = LAYOUT_SIG + OFF_HI + k.val / 8 by omega] at hb
    rw [hb, BitVec.getLsbD_extractLsb']
    have hlt8 : k.val % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [hlt8, decide_true, Bool.true_and]
    exact congrArg sig.getLsbD (by unfold OFF_HI; omega)

/-- From signature bytes in memory and `decodeSig sig = some p`, the first two 64-bit words at
    `LAYOUT_SIG` equal `p.r.extractLsb' 0 64` and `p.r.extractLsb' 64 64`. -/
theorem sigR_of_sigBytes (s : MachineState) (sig : Bytes S_BYTES) (p : ParsedSig)
    (hbytes : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hdec : decodeSig sig = some p) :
    s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
    s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64 := by
  have hbase_al : (BitVec.ofNat 64 LAYOUT_SIG).toNat % 8 = 0 := by decide
  have hbytes' : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) =
      sig.extractLsb' (8 * i) 8 := by
    intro i hi
    have hadd : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i = BitVec.ofNat 64 (LAYOUT_SIG + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hadd]; exact hbytes i hi
  have clearInput := pad_false_of_decode hdec
  unfold decodeSig at hdec
  simp only [clearInput, Bool.false_eq_true, ↓reduceIte] at hdec
  injection hdec with hp
  subst hp
  have hm0 := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
    (by simp [LAYOUT_SIG, S_BYTES]) hbytes' 0 (by decide)
  have hm1 := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
    (by simp [LAYOUT_SIG, S_BYTES]) hbytes' 1 (by decide)
  refine ⟨?_, ?_⟩
  · simp only [Nat.mul_zero, BitVec.add_zero] at hm0
    rw [hm0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  · have ha1 : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 8 = BitVec.ofNat 64 (LAYOUT_SIG + 8) := by decide
    rw [show 8 * 1 = 8 by rfl, ha1] at hm1
    rw [hm1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]

/-- The 15 packed counter bytes at `LAYOUT_SIG + OFF_CTR` equal the bytes of
    `v120 := sig.extractLsb' (8 * OFF_CTR) 120` (direct precondition for `unpackCtrs_spec`). -/
theorem sigCtrBytes_of_sigBytes (s : MachineState) (sig : Bytes S_BYTES)
    (hbytes : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8) :
    ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
      (sig.extractLsb' (8 * OFF_CTR) 120).extractLsb' (8 * j) 8 := by
  intro j hj
  have hb := hbytes (OFF_CTR + j) (by unfold OFF_CTR S_BYTES; omega)
  rw [show LAYOUT_SIG + (OFF_CTR + j) = LAYOUT_SIG + OFF_CTR + j by omega] at hb
  rw [hb]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show 8 * j + i < 120 by omega]
  congr 1; omega

/-- The 5 zero-extended counter words produced by `unpackCtrs_spec` on
    `v120 := sig.extractLsb' (8 * OFF_CTR) 120` equal `BitVec.ofNat 64` of `ParsedSig`'s counters. -/
theorem sigCtrFields_of_decodeSig (sig : Bytes S_BYTES) (p : ParsedSig)
    (hdec : decodeSig sig = some p) :
    let v120 := sig.extractLsb' (8 * OFF_CTR) 120
    (v120.extractLsb' 0 26).zeroExtend 64 = BitVec.ofNat 64 p.ctrFts.toNat ∧
    (v120.extractLsb' 26 23).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨0, by decide⟩).toNat ∧
    (v120.extractLsb' 49 23).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨1, by decide⟩).toNat ∧
    (v120.extractLsb' 72 24).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨2, by decide⟩).toNat ∧
    (v120.extractLsb' 96 24).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨3, by decide⟩).toNat := by
  have clearInput := pad_false_of_decode hdec
  unfold decodeSig at hdec
  simp only [clearInput, Bool.false_eq_true, ↓reduceIte] at hdec
  injection hdec with hp
  subst hp
  dsimp only
  have hzero : ∀ {w : Nat} (_hw : w ≤ 64) (x : BitVec w), x.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
    intro w _ x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hzero23 : ∀ (x : BitVec 23), x.zeroExtend 64 = BitVec.ofNat 64 (x.setWidth 24).toNat := by
    intro x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    have hlt24 : x.toNat < 2 ^ 24 := lt_trans x.isLt (by decide)
    have hlt64 : x.toNat < 2 ^ 64 := lt_trans x.isLt (by decide)
    rw [Nat.mod_eq_of_lt hlt24, Nat.mod_eq_of_lt hlt64]
  have heq0 : (sig.extractLsb' (8 * OFF_CTR) 120).extractLsb' 0 26 = sig.extractLsb' 23736 26 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 0 + i < 120 by omega]; congr 1; unfold OFF_CTR; omega
  have heq1 : (sig.extractLsb' (8 * OFF_CTR) 120).extractLsb' 26 23 = sig.extractLsb' 23762 23 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 26 + i < 120 by omega]; congr 1; unfold OFF_CTR; omega
  have heq2 : (sig.extractLsb' (8 * OFF_CTR) 120).extractLsb' 49 23 = sig.extractLsb' 23785 23 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 49 + i < 120 by omega]; congr 1; unfold OFF_CTR; omega
  have heq3 : (sig.extractLsb' (8 * OFF_CTR) 120).extractLsb' 72 24 = sig.extractLsb' 23808 24 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 72 + i < 120 by omega]; congr 1; unfold OFF_CTR; omega
  have heq4 : (sig.extractLsb' (8 * OFF_CTR) 120).extractLsb' 96 24 = sig.extractLsb' 23832 24 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 96 + i < 120 by omega]; congr 1; unfold OFF_CTR; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq0]; exact hzero (by decide) _
  · rw [heq1]; exact hzero23 _
  · rw [heq2]; exact hzero23 _
  · rw [heq3]; exact hzero (by decide) _
  · rw [heq4]; exact hzero (by decide) _

/-- Reconstruct `encodeSig p` from signature memory holding `p.r`, all `184` nodes (`SigNodeAt`),
    and any `v120 : BitVec 120` whose 5 bitfields match `p`'s counters. -/
theorem readBuffer_eq_encodeSig (s : MachineState) (p : ParsedSig) (v120 : BitVec 120)
    (hpad : (s.getByte 3046#64).getLsbD 7 = false)
    (hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64)
    (hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (p.nodes k))
    (hctrs : ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) = v120.extractLsb' (8 * j) 8)
    (hf : ∀ i < 26, v120.getLsbD i = p.ctrFts.getLsbD i)
    (h0 : ∀ i < 23, v120.getLsbD (26 + i) = (p.ctrsHt ⟨0, by decide⟩).getLsbD i)
    (h1 : ∀ i < 23, v120.getLsbD (49 + i) = (p.ctrsHt ⟨1, by decide⟩).getLsbD i)
    (h2 : ∀ i < 24, v120.getLsbD (72 + i) = (p.ctrsHt ⟨2, by decide⟩).getLsbD i)
    (h3 : ∀ i < 24, v120.getLsbD (96 + i) = (p.ctrsHt ⟨3, by decide⟩).getLsbD i) :
    readBuffer s LAYOUT_SIG S_BYTES = encodeSig p := by
  have hsig_al : (BitVec.ofNat 64 LAYOUT_SIG).toNat % 8 = 0 := by decide
  have hgetByte_word : ∀ (wIdx b r : Nat), b < 8 → r < 8 → 8 * wIdx + b < S_BYTES →
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + (8 * wIdx + b)))).getLsbD r =
        (s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8 * wIdx))).getLsbD (b * 8 + r) := by
    intro wIdx b r hb hr hlt
    have h1' := getByte_aligned_eq s (BitVec.ofNat 64 LAYOUT_SIG) hsig_al wIdx b hb
      (by simp [LAYOUT_SIG, S_BYTES] at *; omega)
    have ha1 : (BitVec.ofNat 64 LAYOUT_SIG).toNat + (8 * wIdx + b) = LAYOUT_SIG + (8 * wIdx + b) := rfl
    have ha2 : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * wIdx) =
        BitVec.ofNat 64 (LAYOUT_SIG + 8 * wIdx) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG]
    rw [ha1, ha2] at h1'
    rw [h1', extractByte_getLsbD]; simp [hr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s LAYOUT_SIG S_BYTES i hi, getLsbD_encodeSig p i hi]
  unfold sigBit
  by_cases hc1 : i < 128
  · simp only [hc1, ↓reduceIte]
    by_cases h64 : i < 64
    · have hgw := hgetByte_word 0 (i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by decide)) (by simp [S_BYTES]; omega)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hgw
      rw [hgw, hr0, BitVec.getLsbD_extractLsb']
      simp [show i / 8 * 8 + i % 8 = i by omega, h64]
    · have hgw := hgetByte_word 1 (i / 8 - 8) (i % 8) (by omega) (Nat.mod_lt _ (by decide)) (by simp [S_BYTES]; omega)
      rw [show 8 * 1 + (i / 8 - 8) = i / 8 by omega, show 8 * 1 = 8 by rfl] at hgw
      rw [hgw, hr1, BitVec.getLsbD_extractLsb']
      simp [show (i / 8 - 8) * 8 + i % 8 < 64 by omega, show 64 + ((i / 8 - 8) * 8 + i % 8) = i by omega]
  · rw [if_neg hc1]
    by_cases hc2 : i < 23552
    · rw [if_pos hc2]; dsimp only
      set k := (i - 128) / 128
      set b := (i - 128) % 128
      have hk : k < TOTAL_NODES := by unfold TOTAL_NODES; omega
      rw [dif_pos hk]
      obtain ⟨hlo0, hlo1, _⟩ := hnodes ⟨k, hk⟩
      by_cases hb64 : b < 64
      · have hgw := hgetByte_word (2 + 2 * k) (b / 8) (i % 8) (by omega) (Nat.mod_lt _ (by decide))
          (by unfold S_BYTES; omega)
        rw [show 8 * (2 + 2 * k) + b / 8 = i / 8 by omega,
          show LAYOUT_SIG + 8 * (2 + 2 * k) = LAYOUT_SIG + OFF_NODES + 16 * k by unfold OFF_NODES; omega] at hgw
        rw [hgw, hlo0]
        simp [nodeLo0, nodeLo, show b / 8 * 8 + i % 8 = b by omega, hb64, show b < 128 by omega]
      · have hgw := hgetByte_word (2 + 2 * k + 1) ((b - 64) / 8) (i % 8) (by omega) (Nat.mod_lt _ (by decide))
          (by unfold S_BYTES; omega)
        rw [show 8 * (2 + 2 * k + 1) + (b - 64) / 8 = i / 8 by omega,
          show LAYOUT_SIG + 8 * (2 + 2 * k + 1) = LAYOUT_SIG + OFF_NODES + 16 * k + 8 by unfold OFF_NODES; omega] at hgw
        rw [hgw, hlo1]
        simp [nodeLo1, nodeLo, show (b - 64) / 8 * 8 + i % 8 < 64 by omega,
          show 64 + ((b - 64) / 8 * 8 + i % 8) = b by omega, show b < 128 by omega]
    · rw [if_neg hc2]
      by_cases hc3 : i < 23736
      · rw [if_pos hc3]; dsimp only
        by_cases last : i = 23735
        · subst i; exact hpad
        · set k := i - 23552
          have hk : k < TOTAL_NODES := by unfold TOTAL_NODES; omega
          rw [dif_pos hk]
          obtain ⟨_, _, hhi⟩ := hnodes ⟨k, hk⟩
          have ha : LAYOUT_SIG + i / 8 = LAYOUT_SIG + OFF_HI + k / 8 := by unfold OFF_HI; omega
          have hm : i % 8 = k % 8 := by omega
          rw [ha, hm]; exact hhi
      · rw [if_neg hc3]
        have hi_hi : i < 23856 := by unfold S_BYTES at hi; omega
        have hj : i / 8 - OFF_CTR < 15 := by unfold OFF_CTR; omega
        have ha : LAYOUT_SIG + i / 8 = LAYOUT_SIG + OFF_CTR + (i / 8 - OFF_CTR) := by unfold OFF_CTR; omega
        have hbit : (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i / 8))).getLsbD (i % 8) =
            v120.getLsbD (i - 23736) := by
          rw [ha, hctrs (i / 8 - OFF_CTR) hj, BitVec.getLsbD_extractLsb']
          have hm8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
          simp only [hm8, decide_true, Bool.true_and]
          exact congrArg v120.getLsbD (by unfold OFF_CTR; omega)
        rw [hbit]
        by_cases hc4 : i < 23762
        · rw [if_pos hc4]; exact hf (i - 23736) (by omega)
        · rw [if_neg hc4]
          by_cases hc5 : i < 23785
          · rw [if_pos hc5]
            rw [show i - 23736 = 26 + (i - 23762) by omega]
            exact h0 (i - 23762) (by omega)
          · rw [if_neg hc5]
            by_cases hc6 : i < 23808
            · rw [if_pos hc6]
              rw [show i - 23736 = 49 + (i - 23785) by omega]
              exact h1 (i - 23785) (by omega)
            · rw [if_neg hc6]
              by_cases hc7 : i < 23832
              · rw [if_pos hc7]
                rw [show i - 23736 = 72 + (i - 23808) by omega]
                exact h2 (i - 23808) (by omega)
              · rw [if_neg hc7, if_pos hi_hi]
                rw [show i - 23736 = 96 + (i - 23832) by omega]
                exact h3 (i - 23832) (by omega)

private theorem testBit_add_mul_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hik : i < k
  · rw [if_pos hik]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hik)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [show a + b * 2 ^ k = a + (b * 2 ^ (k - i)) * 2 ^ i by rw [hpow]; ring,
        Nat.add_mul_div_right _ _ (by positivity)]
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← pow_succ', show k - i - 1 + 1 = k - i by omega]
    rw [hdiv, h2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    simp
  · rw [if_neg hik]
    have hki : k ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_cancel' hki]
    have hdiv1 : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

/-- Direct sign-side bridge matching `TablesAndCtrs.packCtrs_spec`'s exact `BitVec.ofNat 120` layout
    (definitionally equal to `packCtrs120`). -/
theorem readBuffer_eq_encodeSig_packed (s : MachineState) (p : ParsedSig)
    (hp : Scheme.Encodable p)
    (hpad : (s.getByte 3046#64).getLsbD 7 = false)
    (hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64)
    (hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (p.nodes k))
    (hctrs : ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
      (BitVec.ofNat 120 (
        (p.ctrFts.toNat % 2 ^ 26) +
        ((p.ctrsHt ⟨0, by decide⟩).toNat % 2 ^ 23) * 2 ^ 26 +
        ((p.ctrsHt ⟨1, by decide⟩).toNat % 2 ^ 23) * 2 ^ 49 +
        ((p.ctrsHt ⟨2, by decide⟩).toNat % 2 ^ 24) * 2 ^ 72 +
        ((p.ctrsHt ⟨3, by decide⟩).toNat % 2 ^ 24) * 2 ^ 96)).extractLsb' (8 * j) 8) :
    readBuffer s LAYOUT_SIG S_BYTES = encodeSig p := by
  set cF := p.ctrFts.toNat
  set c0 := (p.ctrsHt ⟨0, by decide⟩).toNat
  set c1 := (p.ctrsHt ⟨1, by decide⟩).toNat
  set c2 := (p.ctrsHt ⟨2, by decide⟩).toNat
  set c3 := (p.ctrsHt ⟨3, by decide⟩).toNat
  have hcF : cF < 2 ^ 26 := p.ctrFts.isLt
  have hc0 : c0 < 2 ^ 23 := by simpa [Scheme.Encodable, htMaxCtr, htCtrBits] using hp ⟨0, by decide⟩
  have hc1 : c1 < 2 ^ 23 := by simpa [Scheme.Encodable, htMaxCtr, htCtrBits] using hp ⟨1, by decide⟩
  have hc2 : c2 < 2 ^ 24 := (p.ctrsHt ⟨2, by decide⟩).isLt
  have hc3 : c3 < 2 ^ 24 := (p.ctrsHt ⟨3, by decide⟩).isLt
  set n120 : Nat := (cF % 2 ^ 26) + (c0 % 2 ^ 23) * 2 ^ 26 + (c1 % 2 ^ 23) * 2 ^ 49 +
    (c2 % 2 ^ 24) * 2 ^ 72 + (c3 % 2 ^ 24) * 2 ^ 96
  have hnEq : n120 = cF + (c0 + (c1 + (c2 + c3 * 2 ^ 24) * 2 ^ 23) * 2 ^ 23) * 2 ^ 26 := by
    dsimp only [n120]
    rw [Nat.mod_eq_of_lt hcF, Nat.mod_eq_of_lt hc0, Nat.mod_eq_of_lt hc1,
      Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hc3]
    ring
  have hbitN : ∀ i < 120, (BitVec.ofNat 120 n120).getLsbD i = n120.testBit i := by
    intro i hi
    rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
    simp [hi]
  apply readBuffer_eq_encodeSig s p (BitVec.ofNat 120 n120) hpad hr0 hr1 hnodes hctrs
  · intro i hi
    rw [hbitN i (by omega), hnEq, testBit_add_mul_pow hcF, if_pos hi]; rfl
  · intro i hi
    rw [hbitN (26 + i) (by omega), hnEq, testBit_add_mul_pow hcF, if_neg (by omega),
      show 26 + i - 26 = i by omega, testBit_add_mul_pow hc0, if_pos hi]; rfl
  · intro i hi
    rw [hbitN (49 + i) (by omega), hnEq, testBit_add_mul_pow hcF, if_neg (by omega),
      show 49 + i - 26 = 23 + i by omega, testBit_add_mul_pow hc0, if_neg (by omega),
      show 23 + i - 23 = i by omega, testBit_add_mul_pow hc1, if_pos hi]; rfl
  · intro i hi
    rw [hbitN (72 + i) (by omega), hnEq, testBit_add_mul_pow hcF, if_neg (by omega),
      show 72 + i - 26 = 46 + i by omega, testBit_add_mul_pow hc0, if_neg (by omega),
      show 46 + i - 23 = 23 + i by omega, testBit_add_mul_pow hc1, if_neg (by omega),
      show 23 + i - 23 = i by omega, testBit_add_mul_pow hc2, if_pos hi]; rfl
  · intro i hi
    rw [hbitN (96 + i) (by omega), hnEq, testBit_add_mul_pow hcF, if_neg (by omega),
      show 96 + i - 26 = 70 + i by omega, testBit_add_mul_pow hc0, if_neg (by omega),
      show 70 + i - 23 = 47 + i by omega, testBit_add_mul_pow hc1, if_neg (by omega),
      show 47 + i - 23 = 24 + i by omega, testBit_add_mul_pow hc2, if_neg (by omega),
      show 24 + i - 24 = i by omega]; rfl

end ShrincsGolfCandidate.Bgs4.Machine.SigMem
