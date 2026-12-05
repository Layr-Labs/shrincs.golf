import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.SigCodec
import ShrincsGolfCandidate.Bgs4.CarryPublicScheme

/-!
# Byte-147 `PublicWire` compaction (signer) and widening (verifier) (`SignCompact.lean`)

`pack_sig` leaves the internal `2,892`-byte wire at `SIG = 80`, where byte `147` (`227`) is
identically `0` (`HOLE = 1176 = 147 * 8`).
- Signer stub `SG_PC_compact` copies byte `2889` (`2969`) into byte `147` (`227`): the first
  `2,889` bytes equal `CarryPublicWire.compact sig`.
- Verifier stub `VR_PC_widen` copies byte `147` (`227`) to byte `2889` (`2969`) and zeroes byte
  `147` (`227`): the `2,892` bytes at `SIG = 80` equal `CarryPublicWire.widen w`.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.SignCompact

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

/-- Byte `k` of a buffer read at `80` equals `s.getByte (80 + k)`. -/
theorem readBuffer_extractByte (s : MachineState) (n k : Nat) (hk : k < n) :
    (readBuffer s 80 n).extractLsb' (8 * k) 8 = s.getByte (BitVec.ofNat 64 (80 + k)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD s 80 n (8 * k + j) (by omega)]
  have hdiv : (8 * k + j) / 8 = k := by omega
  have hmod : (8 * k + j) % 8 = j := by omega
  rw [hdiv, hmod]

/-- The transmitted `2,889`-byte buffer after `SG_PC_compact` (`byte[227] ← byte[2969]`). -/
theorem readBuffer_compact (t1 t : MachineState) (sig : Bytes S_BYTES)
    (hbuf : readBuffer t1 80 S_BYTES = sig)
    (h227 : t.getByte 227#64 = t1.getByte 2969#64)
    (hoth : ∀ j < CarryResidueWire.COMPACT_BYTES, j ≠ 147 →
      t.getByte (BitVec.ofNat 64 (80 + j)) = t1.getByte (BitVec.ofNat 64 (80 + j))) :
    readBuffer t 80 CarryResidueWire.COMPACT_BYTES = CarryPublicWire.compact sig := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23112 := by unfold CarryResidueWire.COMPACT_BYTES at hi; omega
  rw [readBuffer_getLsbD t 80 CarryResidueWire.COMPACT_BYTES i (by unfold CarryResidueWire.COMPACT_BYTES; omega), CarryPublicWire.compact_getLsbD]
  have hbit : ∀ k < 8 * S_BYTES,
      (t1.getByte (BitVec.ofNat 64 (80 + k / 8))).getLsbD (k % 8) = sig.getLsbD k := by
    intro k hk
    rw [← readBuffer_getLsbD t1 80 S_BYTES k hk, hbuf]
  by_cases h147 : i / 8 = 147
  · have hge : ¬ (i < 1176) := by omega
    have hlt : i < 1184 := by omega
    rw [if_neg hge, if_pos hlt]
    have ha : (BitVec.ofNat 64 (80 + i / 8) : Word) = 227#64 := by rw [h147]
    rw [ha, h227]
    have hb := hbit (i - 1176 + 23112) (by unfold S_BYTES; omega)
    rw [show (i - 1176 + 23112) / 8 = 2889 by omega, show (i - 1176 + 23112) % 8 = i % 8 by omega] at hb
    simpa [show (BitVec.ofNat 64 (80 + 2889) : Word) = 2969#64 from rfl] using hb
  · rw [hoth (i / 8) (by unfold CarryResidueWire.COMPACT_BYTES; omega) h147, hbit i (by unfold S_BYTES; omega)]
    by_cases ha : i < 1176
    · rw [if_pos ha]
    · rw [if_neg ha, if_neg (by omega), if_pos hi']

theorem sigBytesAt_widen (s0 s1 : MachineState) (w : Bytes 2889)
    (hw : ∀ j < 2889, s0.getByte (BitVec.ofNat 64 (80 + j)) = w.extractLsb' (8 * j) 8)
    (hpad : ∀ j, 2889 ≤ j → j < 2892 → s0.getByte (BitVec.ofNat 64 (80+j)) = 0)
    (htail : s1.getByte 2969#64 = s0.getByte 227#64)
    (hhole : s1.getByte 227#64 = 0#8)
    (hoth : ∀ j < 2892, j ≠ 147 → j ≠ 2889 →
      s1.getByte (BitVec.ofNat 64 (80 + j)) = s0.getByte (BitVec.ofNat 64 (80 + j))) :
    SigBytesAt s1 (CarryPublicWire.widen w) := by
  intro j hj
  change j < 2892 at hj
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [CarryPublicWire.widen_getLsbD]
  by_cases h147 : j = 147
  · subst j
    rw [if_neg (by omega), if_pos (by omega)]
    change (s1.getByte 227#64).getLsbD b = false
    rw [hhole]; simp
  · by_cases hlast : j = 2889
    · subst j
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      change (s1.getByte 2969#64).getLsbD b = _
      rw [htail]
      have h := congrArg (fun x : BitVec 8 => x.getLsbD b) (hw 147 (by omega))
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and] at h
      change (s0.getByte 227#64).getLsbD b = _ at h
      rw [h]
      exact congrArg w.getLsbD (by omega)
    · rw [hoth j hj h147 hlast]
      by_cases hpub : j < 2889
      · rw [hw j hpub]
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
        by_cases hlow : 8*j+b < 1176
        · rw [if_pos hlow]
        · rw [if_neg hlow, if_neg (by omega), if_pos (by omega)]
      · rw [hpad j (by omega) hj]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

/-- Reading a byte after a single aligned dword `replaceByte` update at `(base, off)`. -/
theorem getByte_replaceByte_single (s t : MachineState) (base : Word) (off : Nat) (hoff : off < 8)
    (b : BitVec 8) (hbase : base.toNat % 8 = 0) (hbnd : base.toNat + 8 < 2 ^ 64)
    (hm : ∀ a : Word, t.getMem a = if a = base then replaceByte (s.getMem base) off b else s.getMem a)
    (a : Word) :
    t.getByte a = if a = base + BitVec.ofNat 64 off then b else s.getByte a := by
  have hadd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hboTarget : byteOffset (base + BitVec.ofNat 64 off) = off := by
    rw [byteOffset_eq, hadd]; omega
  have halTarget : alignToDword (base + BitVec.ofNat 64 off) = base := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hadd]; omega
  unfold MachineState.getByte
  by_cases ha : a = base + BitVec.ofNat 64 off
  · subst ha; rw [if_pos rfl, halTarget, hboTarget, hm, if_pos rfl]
    exact extractByte_replaceByte_eq _ _ _ hoff
  · rw [if_neg ha]
    by_cases hal : alignToDword a = base
    · rw [hal, hm, if_pos rfl]
      have hneOff : byteOffset a ≠ off := by
        intro heq; apply ha
        apply BitVec.eq_of_toNat_eq
        have h1 := alignToDword_add_byteOffset a
        rw [hal, heq] at h1
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact extractByte_replaceByte_ne _ _ _ _ hoff (byteOffset_lt_8 a) (Ne.symm hneOff)
    · rw [hm, if_neg hal]


end ShrincsGolfCandidate.Bgs4.CarryMachine.SignCompact
