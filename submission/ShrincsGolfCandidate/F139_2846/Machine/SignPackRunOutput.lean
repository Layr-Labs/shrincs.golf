import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodeLoops
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunQuotients
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunSalt
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailCodec

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunOutput

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodeLoops

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 30000

private abbrev word := BitVec.ofNat 64

private theorem read_slice (s : MachineState) (p n first size : Nat) (h : first + size ≤ n) :
    (readBuffer s p n).extractLsb' (8 * first) (8 * size) = readBuffer s (p + first) size := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', readBuffer_getLsbD _ _ _ _ hi,
    readBuffer_getLsbD _ _ _ _ (by omega)]
  simp only [hi, decide_true, Bool.true_and,
    show p + (8 * first + i) / 8 = p + first + i / 8 by omega,
    show (8 * first + i) % 8 = i % 8 by omega]

private theorem chunk_bits (s : MachineState) (start w k : Nat) (hw : 0 < w)
    (f : Fin k → Bytes w)
    (h : ∀ i j, j < w → s.getByte (word (start + w * i.val + j)) = (f i).extractLsb' (8 * j) 8)
    (i : Nat) (hi : i < 8 * (w * k)) :
    (readBuffer s start (w * k)).getLsbD i = (packChunks (8 * w) k f).getLsbD i := by
  have hb : i / 8 < w * k := by omega
  let c : Fin k := ⟨i / 8 / w, Nat.div_lt_of_lt_mul hb⟩
  let b := i / 8 % w
  have hb' : b < w := Nat.mod_lt _ hw
  have hc : w * c.val + b = i / 8 := Nat.div_add_mod _ _
  have he : 8 * w * c.val + (8 * b + i % 8) = i := by
    rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, hc]
    omega
  have haddr : start + w * c.val + b = start + i / 8 := by omega
  have ht := extractChunk_packChunks f c
  have hbit := congrArg (fun x : Bytes w => x.getLsbD (8 * b + i % 8)) ht
  rw [BitVec.getLsbD_extractLsb', he] at hbit
  rw [readBuffer_getLsbD _ _ _ _ hi, ← haddr, h c b hb', BitVec.getLsbD_extractLsb']
  simpa only [show 8 * b + i % 8 < 8 * w by omega, show i % 8 < 8 by omega,
    decide_true, Bool.true_and] using hbit.symm

private theorem extract_byte (lo hi : Word) (j : Nat) (hj : j < 15) :
    ((hi.extractLsb' 0 56) ++ lo).extractLsb' (8 * j) 8 =
      if j < 8 then extractByte lo j else extractByte hi (j - 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases h : j < 8
  · rw [if_pos h, extractByte_getLsbD]
    simp only [hb, decide_true, Bool.true_and, show 8 * j + b < 64 by omega, if_true,
      Nat.mul_comm j 8]
  · rw [if_neg h, extractByte_getLsbD]
    simp only [hb, decide_true, Bool.true_and, show ¬ (8 * j + b < 64) by omega, if_false,
      BitVec.getLsbD_extractLsb', show 8 * j + b - 64 < 56 by omega, Nat.zero_add,
      show 8 * j + b - 64 = (j - 8) * 8 + b by omega,
      show (j - 8) * 8 + b < 56 by omega]

private theorem node_hi (n : NodeM) : (packNodeM n).2.extractLsb' 0 56 = n.2.1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, packNodeM_snd_toNat, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt n.2.1.isLt

private theorem append120 (lo : Word) (hi : BitVec 56) :
    hi ++ lo = BitVec.ofNat 120 (lo.toNat + 2 ^ 64 * hi.toNat) := by
  have he : (hi ++ lo).toNat = lo.toNat + 2 ^ 64 * hi.toNat := by
    rw [BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift lo.isLt, Nat.mul_comm hi.toNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← he]
  exact (Nat.mod_eq_of_lt (hi ++ lo).isLt).symm

open private nodeLoM from ShrincsGolfCandidate.F139_2846.Wire in
private theorem node_append (n : NodeM) :
    ((packNodeM n).2.extractLsb' 0 56) ++ (packNodeM n).1 = nodeLoM n := by
  rw [node_hi]
  exact append120 n.1 n.2.1

open private nodeLoC nodeLoM from ShrincsGolfCandidate.F139_2846.Wire in
private theorem nodeC_append (n : NodeC) :
    ((nodeCWords n).2.extractLsb' 0 56) ++ (nodeCWords n).1 = nodeLoC n := by
  rw [nodeCWords, node_append]
  simp only [nodeLoM, nodeLoC, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

open private nodeLoC nodeLoM from ShrincsGolfCandidate.F139_2846.Wire in
private theorem chain_region (s : MachineState) (p : Parts)
    (h : ∀ i : Fin 136, ∀ j < 15, s.getByte (word (80 + 15 * i.val + j)) = payloadByte p .chain i j) :
    readBuffer s 80 2040 = packChunks 120 136 (fun i => nodeLoC (p.chains i)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  apply chunk_bits s 80 15 136 (by decide) (fun i => nodeLoC (p.chains i)) ?_ j hj
  intro i b hb
  rw [h i b hb, ← nodeC_append, extract_byte _ _ _ hb]
  rfl

open private nodeLoM from ShrincsGolfCandidate.F139_2846.Wire in
private theorem merkle_region (s : MachineState) (p : Parts)
    (h : ∀ i : Fin 36, ∀ j < 15, s.getByte (word (2120 + 15 * i.val + j)) = payloadByte p .merkle i j) :
    readBuffer s 2120 540 = packChunks 120 36 (fun i => nodeLoM (p.merkles i)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  apply chunk_bits s 2120 15 36 (by decide) (fun i => nodeLoM (p.merkles i)) ?_ j hj
  intro i b hb
  rw [h i b hb, ← node_append, extract_byte _ _ _ hb]
  rfl

open private nodeLoC from ShrincsGolfCandidate.F139_2846.Wire in
private theorem salt_region (s : MachineState) (p : Parts)
    (h : ∀ j : Fin 15, s.getByte (word (2660 + j.val)) =
       if j.val < 8 then extractByte (saltLo p.salt) j.val else extractByte (saltHi p.salt) (j.val - 8)) :
    readBuffer s 2660 15 = nodeLoC p.salt := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 15 := ⟨j / 8, by omega⟩
  rw [readBuffer_getLsbD _ _ _ _ hj, h i]
  have he := (extract_byte (saltLo p.salt) (saltHi p.salt) i.val i.isLt).symm
  have hc : (saltHi p.salt).extractLsb' 0 56 ++ saltLo p.salt = nodeLoC p.salt := nodeC_append p.salt
  rw [he, hc, BitVec.getLsbD_extractLsb']
  simp only [i, show j % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (j / 8) + j % 8 = j by omega]

open private nodeBit from ShrincsGolfCandidate.F139_2846.Wire in
private theorem bit_region (s : MachineState) (p : Parts) (h : BitsAt s p 136) :
    readBuffer s 2675 17 = packChunks 1 136 (fun i => nodeBit (p.chains i)) := by
  let f : Fin 136 → BitVec 1 := fun i => nodeBit (p.chains i)
  change readBuffer s 2675 17 = packChunks 1 136 f
  generalize he : packChunks 1 136 f = bits
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 136 := ⟨j, hj⟩
  rw [readBuffer_getLsbD _ _ _ _ hj]
  have hh : (s.getByte (word (2675 + j / 8))).getLsbD (j % 8) = (f i).getLsbD 0 := by
    have hb := h i
    simpa only [hj, decide_true, Bool.true_and, i, f, flag, nodeBit, SignPackRunFlags.flagByte,
      SignPackRunBitField.bitAddress] using hb
  have hc : bits.extractLsb' j 1 = f i := by
    rw [← he]
    exact (by simpa only [one_mul] using extractChunk_packChunks f i)
  have heq := congrArg (fun x : BitVec 1 => x.getLsbD 0) hc
  rw [BitVec.getLsbD_extractLsb'] at heq
  exact hh.trans (by simpa only [Nat.add_zero, show 0 < 1 by decide, decide_true, Bool.true_and] using heq.symm)

open private lowAuth qLow from ShrincsGolfCandidate.F139_2846.Wire in
private theorem quotient_region (s : MachineState) (p : Parts)
    (h : ∀ i : Fin 5, ∀ j < 12,
      s.getByte (word (2692 + 12 * i.val + j)) = SignPackRunQuotients.lowByte p i j) :
    readBuffer s 2692 60 = packChunks 96 5 (lowAuth p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  apply chunk_bits s 2692 12 5 (by decide) (lowAuth p) ?_ j hj
  intro i b hb
  rw [h i b hb]
  have he : lowAuth p i = (WireSlots.quotient p i).extractLsb' 0 96 := by
    apply BitVec.eq_of_toNat_eq
    by_cases h' : i.val < 4 <;>
      simp only [lowAuth, qLow, WireSlots.quotient, h', ↓reduceDIte, BitVec.toNat_ofNat,
        BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_mod_of_dvd _ (by decide : 2^96 ∣ 2^128)]
  rw [he]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold SignPackRunQuotients.lowByte
  simp only [BitVec.getLsbD_extractLsb', hk, show 8 * b + k < 96 by omega,
    decide_true, Bool.true_and, Nat.zero_add]

open private encodeParts encodeSig_of_bounded regions_ext from ShrincsGolfCandidate.F139_2846.Wire in
/-- The six regions written by the packer form the canonical wire encoding. -/
theorem encode (s : MachineState) (sig : Sig) (h : CtrInBounds sig)
    (hc : ∀ i : Fin 136, ∀ j < 15,
      s.getByte (word (80 + 15 * i.val + j)) = payloadByte (sigParts sig) .chain i j)
    (hm : ∀ i : Fin 36, ∀ j < 15,
      s.getByte (word (2120 + 15 * i.val + j)) = payloadByte (sigParts sig) .merkle i j)
    (hs : ∀ j : Fin 15, s.getByte (word (2660 + j.val)) =
       if j.val < 8 then extractByte (saltLo sig.salt) j.val else extractByte (saltHi sig.salt) (j.val - 8))
    (hb : BitsAt s (sigParts sig) 136)
    (hq : ∀ i : Fin 5, ∀ j < 12,
      s.getByte (word (2692 + 12 * i.val + j)) = SignPackRunQuotients.lowByte (sigParts sig) i j)
    (ht : readBuffer s 2752 WireLayout.TAIL_BYTES = (unpackRegions (WireCodec.encodeSig sig)).tail) :
    readBuffer s 80 WireLayout.SIG_BYTES = WireCodec.encodeSig sig := by
  change readBuffer s 80 WireLayout.SIG_BYTES = encodeSig sig
  have he : unpackRegions (readBuffer s 80 WireLayout.SIG_BYTES) = encodeParts (sigParts sig) h := by
    apply regions_ext
    · exact (read_slice s 80 2846 0 2040 (by decide)).trans (chain_region s _ hc)
    · exact (read_slice s 80 2846 2040 540 (by decide)).trans (merkle_region s _ hm)
    · exact (read_slice s 80 2846 2580 15 (by decide)).trans (salt_region s _ hs)
    · exact (read_slice s 80 2846 2595 17 (by decide)).trans (bit_region s _ hb)
    · exact (read_slice s 80 2846 2612 60 (by decide)).trans (quotient_region s _ hq)
    · exact (read_slice s 80 2846 2672 174 (by decide)).trans
        (ht.trans (SignPackRunTailCodec.encode_tail sig h))
  rw [encodeSig_of_bounded sig h, ← he, pack_unpackRegions]

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunOutput
