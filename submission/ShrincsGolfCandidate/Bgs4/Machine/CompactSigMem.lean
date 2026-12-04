import ShrincsGolfCandidate.Bgs4.Machine.SigMem

namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSigMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 Wire Codebook Scheme Machine.Rv Machine.Images Machine.Base Machine.SigMem

private theorem getMem_eq_of_getByte_eq {s t : MachineState} {a : Word}
    (hal : a.toNat % 8 = 0) (ha : a.toNat + 8 < 2 ^ 64)
    (hb : ∀ j < 8, t.getByte (a + BitVec.ofNat 64 j) = s.getByte (a + BitVec.ofNat 64 j)) :
    t.getMem a = s.getMem a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t a hal 0 (i / 8) hj (by omega)
  have h2 := getByte_aligned_eq s a hal 0 (i / 8) hj (by omega)
  have haddr : BitVec.ofNat 64 (a.toNat + (8 * 0 + i / 8)) = a + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have ha0 : a + BitVec.ofNat 64 (8 * 0) = a := by simp
  rw [haddr, ha0] at h1 h2
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h1.symm.trans ((hb (i / 8) hj).trans h2))
  rw [extractByte_getLsbD, extractByte_getLsbD] at hbit
  simpa [hr, show i / 8 * 8 + i % 8 = i by omega] using hbit

theorem encodedBit (s : MachineState) (p : ParsedSig)
    (hpad : (s.getByte 3046#64).getLsbD 7 = false)
    (hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64)
    (hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (p.nodes k)) (i : Nat) (hi : i<23736) :
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i/8))).getLsbD (i%8) = (encodeSig p).getLsbD i := by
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
  rw [getLsbD_encodeSig p i (by unfold S_BYTES;omega)]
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
      rw [if_pos hi]; dsimp only
      by_cases last : i = 23735
      · subst i; exact hpad
      · set k := i - 23552
        have hk : k < TOTAL_NODES := by unfold TOTAL_NODES; omega
        rw [dif_pos hk]
        obtain ⟨_, _, hhi⟩ := hnodes ⟨k, hk⟩
        have ha : LAYOUT_SIG + i / 8 = LAYOUT_SIG + OFF_HI + k / 8 := by unfold OFF_HI; omega
        have hm : i % 8 = k % 8 := by omega
        rw [ha, hm]; exact hhi

theorem readShort (s : MachineState) (p : ParsedSig) (short : Bytes 2981) (tail : BitVec 112)
    (pref : ∀ i, i<23736 → short.getLsbD i = (encodeSig p).getLsbD i)
    (suf : short.extractLsb' 23736 112 = tail)
    (hpad : (s.getByte 3046#64).getLsbD 7 = false)
    (hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64)
    (hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (p.nodes k))
    (htail : ∀ j<14, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+OFF_CTR+j)) = tail.extractLsb' (8*j) 8) :
    readBuffer s LAYOUT_SIG 2981 = short := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD _ _ _ _ hi]
  by_cases early : i<23736
  · rw [pref i early]; exact encodedBit _ _ hpad hr0 hr1 hnodes _ early
  · have j : i/8-OFF_CTR<14 := by unfold OFF_CTR;omega
    rw [show LAYOUT_SIG+i/8=LAYOUT_SIG+OFF_CTR+(i/8-OFF_CTR) by unfold OFF_CTR;omega,
      htail _ j,←suf,BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb']
    have a : i%8<8 := Nat.mod_lt _ (by decide)
    have b : 8*(i/8-OFF_CTR)+i%8<112 := by unfold OFF_CTR;omega
    simp only [a,b,decide_true,Bool.true_and]
    exact congrArg short.getLsbD (by unfold OFF_CTR;omega)

theorem prefixOfBytes (s : MachineState) (raw : Bytes S_BYTES) (p : ParsedSig)
    (hb : ∀ i<OFF_CTR, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=raw.extractLsb' (8*i) 8)
    (decode : decodeSig raw=some p) :
    (∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (p.nodes k)) ∧
    s.getMem (BitVec.ofNat 64 LAYOUT_SIG)=p.r.extractLsb' 0 64 ∧
    s.getMem (BitVec.ofNat 64 (LAYOUT_SIG+8))=p.r.extractLsb' 64 64 := by
  let v := s.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_SIG) (bytes raw)
  have vb (i : Nat) (hi : i<S_BYTES) : v.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=raw.extractLsb' (8*i) 8 := by
    rw [←bv_ofNat_add]; exact getByte_writeBytesAsWords_bytes _ _ _ (by decide) (by decide) _ hi
  have same (i : Nat) (hi : i<OFF_CTR) : s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=v.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i)) :=
    (hb i hi).trans (vb i (by unfold OFF_CTR at hi; unfold S_BYTES;omega)).symm
  have word (i : Nat) (hal : i%8=0) (h : i+8≤OFF_CTR) :
      s.getMem (BitVec.ofNat 64 (LAYOUT_SIG+i))=v.getMem (BitVec.ofNat 64 (LAYOUT_SIG+i)) := by
    have small : LAYOUT_SIG+i+8<2^64 := by unfold LAYOUT_SIG;unfold OFF_CTR at h;omega
    have lt : LAYOUT_SIG+i<2^64 := by omega
    apply getMem_eq_of_getByte_eq
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]; unfold LAYOUT_SIG;omega
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];omega
    · intro j hj; rw [bv_ofNat_add,Nat.add_assoc]; exact same _ (by omega)
  obtain ⟨r0,r1⟩ := sigR_of_sigBytes v raw p vb decode
  refine ⟨?_, (word 0 (by decide) (by decide)).trans r0, (word 8 (by decide) (by decide)).trans r1⟩
  intro k
  have bound := k.isLt
  unfold TOTAL_NODES at bound
  rcases sigNodeAt_of_sigBytes v raw p vb decode k with ⟨l,h,b⟩
  have w₁ := word (OFF_NODES+16*k.val) (by unfold OFF_NODES;omega) (by unfold OFF_CTR OFF_NODES;omega)
  have w₂ := word (OFF_NODES+16*k.val+8) (by unfold OFF_NODES;omega) (by unfold OFF_CTR OFF_NODES;omega)
  have b₁ := same (OFF_HI+k.val/8) (by unfold OFF_HI OFF_CTR;omega)
  unfold SigNodeAt
  simpa only [←Nat.add_assoc] using And.intro (w₁.trans (by simpa only [←Nat.add_assoc] using l))
    (And.intro (w₂.trans (by simpa only [←Nat.add_assoc] using h)) ((congrArg (fun x : BitVec 8=>x.getLsbD (k.val%8)) b₁).trans (by simpa only [←Nat.add_assoc] using b)))

end ShrincsGolfCandidate.Bgs4.Machine.CompactSigMem
