import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Signer: the transmitted signature buffer after the compaction stub (`SignCompact.lean`)

`pack_sig` leaves the internal `2,899`-byte wire at `SIG = 80`. The stub at `0x2814` then ors wire byte `2898`
(address `2978`, bits `16..23` of the dword at `2976`) into bits `26..33` of the dword at `224` (signature bits
`1178..1185`, the zero hole of every encoded signature). `readBuffer_compact`: the first `2,898` bytes of the
buffer are then `PublicWire.compact` of the internal wire.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignCompact

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-- Bit `i` of a buffer read at `80`, in the dword view of memory. -/
theorem readBuffer_dword (s : MachineState) (n i : Nat) (hi : i < 8 * n) (hn : n ≤ 65536) :
    (readBuffer s 80 n).getLsbD i = (s.getMem (BitVec.ofNat 64 (80 + 8 * (i / 64)))).getLsbD (i % 64) := by
  rw [readBuffer_getLsbD s 80 n i hi]
  have h80 : (80#64 : Word).toNat = 80 := rfl
  have hsplit : 80 + i / 8 = (80#64 : Word).toNat + (8 * (i / 64) + (i / 8) % 8) := by rw [h80]; omega
  rw [hsplit, getByte_aligned_eq s 80#64 (by decide) (i / 64) ((i / 8) % 8) (Nat.mod_lt _ (by decide))
    (by rw [h80]; omega), extractByte_getLsbD]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [show (i / 8) % 8 * 8 + i % 8 = i % 64 by omega]
  simp only [h8, decide_true, Bool.true_and]
  rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_add]

theorem getLsbD_255 (k : Nat) : (255#64 : Word).getLsbD k = decide (k < 8) := by
  rw [BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : k < 8
  · simp [h]; omega
  · simp [h]

/-- The transmitted buffer after the compaction stub. -/
theorem readBuffer_compact (t1 t : MachineState) (sig : Bytes S_BYTES) (hn : PublicWire.Normalized sig)
    (hbuf : readBuffer t1 80 S_BYTES = sig)
    (h224 : t.getMem 224#64 = t1.getMem 224#64 ||| (((t1.getMem 2976#64 >>> 16) &&& 255#64) <<< 26))
    (hoth : ∀ a : Word, a ≠ 224#64 → t.getMem a = t1.getMem a) :
    readBuffer t 80 PUB_BYTES = PublicWire.compact sig := by
  have hbit : ∀ k, k < 8 * S_BYTES →
      (t1.getMem (BitVec.ofNat 64 (80 + 8 * (k / 64)))).getLsbD (k % 64) = sig.getLsbD k := by
    intro k hk
    rw [← readBuffer_dword t1 S_BYTES k hk (by decide), hbuf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23184 := by unfold PUB_BYTES at hi; omega
  rw [readBuffer_dword t PUB_BYTES i (by unfold PUB_BYTES; omega) (by decide), PublicWire.compact_getLsbD]
  by_cases hw : i / 64 = 18
  · have hj : i % 64 = i - 1152 := by omega
    have hlo : 1152 ≤ i := by omega
    have hhi : i < 1216 := by omega
    have haddr : (BitVec.ofNat 64 (80 + 8 * (i / 64)) : Word) = 224#64 := by rw [hw]
    have h1 : (t1.getMem 224#64).getLsbD (i % 64) = sig.getLsbD i := by
      have h := hbit i (by unfold S_BYTES; omega)
      rwa [haddr] at h
    rw [haddr, h224, BitVec.getLsbD_or, h1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, getLsbD_255, hj]
    by_cases ha : i < 1178
    · rw [if_pos ha]
      simp only [show i - 1152 < 26 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.or_false]
    · rw [if_neg ha]
      by_cases hb : i < 1186
      · rw [if_pos hb]
        have hz : sig.getLsbD i = false := by
          have bit := congrArg (fun v : BitVec 8 => v.getLsbD (i - 1178)) hn
          simp only [BitVec.getLsbD_extractLsb', show i - 1178 < 8 by omega, decide_true, Bool.true_and,
            show 1178 + (i - 1178) = i by omega] at bit
          rw [bit]; simp
        have hb2 := hbit (i - 1178 + 23184) (by unfold S_BYTES; omega)
        rw [show (i - 1178 + 23184) / 64 = 362 by omega, show (i - 1178 + 23184) % 64 = 16 + (i - 1152 - 26) by omega]
          at hb2
        rw [show (BitVec.ofNat 64 (80 + 8 * 362) : Word) = 2976#64 from rfl] at hb2
        rw [hz, hb2]
        simp only [show i - 1152 < 64 by omega, show ¬ (i - 1152 < 26) by omega, show i - 1152 - 26 < 8 by omega,
          decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_or]
      · rw [if_neg hb, if_pos hi']
        simp only [show ¬ (i - 1152 - 26 < 8) by omega, decide_false, Bool.and_false, Bool.or_false]
  · have hne : (BitVec.ofNat 64 (80 + 8 * (i / 64)) : Word) ≠ 224#64 := by
      intro h
      have h' := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'
      have : (224#64 : Word).toNat = 224 := rfl
      omega
    rw [hoth _ hne, hbit i (by unfold S_BYTES; omega)]
    by_cases ha : i < 1178
    · rw [if_pos ha]
    · rw [if_neg ha, if_neg (by omega), if_pos hi']

end ShrincsGolfCandidate.Bgs4.Machine.SignCompact
