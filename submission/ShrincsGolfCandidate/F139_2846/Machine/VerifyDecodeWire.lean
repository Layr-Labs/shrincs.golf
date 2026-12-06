import ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

abbrev wireBase : Word := 80#64

def unaligned (s : MachineState) (p : Word) : Word :=
  let a := alignToDword p
  let shift := 8 * byteOffset p
  if shift = 0 then s.getMem a
  else (s.getMem a >>> shift) ||| (s.getMem (a + 8#64) <<< (64 - shift))

theorem aligned (s : MachineState) (msg : Message) (pk : PublicKey)
    (raw : Bytes SIG_BYTES) (h : Loaded s msg pk raw) (k : Nat) (hk : 8 * k + 8 ≤ SIG_BYTES) :
    s.getMem (wireBase + BitVec.ofNat 64 (8 * k)) = raw.extractLsb' (64 * k) 64 :=
  getMem_of_getByte s wireBase raw (by decide) (by decide) h.signature k hk

private theorem alignedAddr (i : Nat) (hi : i < SIG_BYTES) :
    alignToDword (wireBase + BitVec.ofNat 64 i) = wireBase + BitVec.ofNat 64 (8 * (i / 8)) := by
  have h : i < 2846 := hi
  apply BitVec.eq_of_toNat_eq
  simp only [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem wireOffset (i : Nat) (hi : i < SIG_BYTES) :
    byteOffset (wireBase + BitVec.ofNat 64 i) = i % 8 := by
  have h : i < 2846 := hi
  simp only [byteOffset_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem extract_pair (raw : Bytes SIG_BYTES) (k j : Nat) (hj : j < 8) :
    (if 8 * j = 0 then raw.extractLsb' (64 * k) 64
      else (raw.extractLsb' (64 * k) 64 >>> (8 * j)) |||
        (raw.extractLsb' (64 * (k + 1)) 64 <<< (64 - 8 * j))) =
      raw.extractLsb' (64 * k + 8 * j) 64 := by
  by_cases hz : 8 * j = 0
  · simp [hz]
  · rw [if_neg hz]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    by_cases h : 8 * j + b < 64
    · have hs : b < 64 - 8 * j := by omega
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_extractLsb', h, hb, hs, decide_true, Bool.true_and,
        Bool.not_true, Bool.false_and, Bool.or_false]
      congr 1 <;> omega
    · have hs : ¬b < 64 - 8 * j := by omega
      have hhi : b - (64 - 8 * j) < 64 := by omega
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_extractLsb', h, hb, hs, hhi, decide_true, decide_false, Bool.true_and,
        Bool.not_false, Bool.false_and, Bool.false_or]
      congr 1 <;> omega

/-- The pair of aligned loads used by the decoder reads the expected
    eight bytes in little-endian order at every wire alignment. -/
theorem read (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (h : Loaded s msg pk raw) (i : Nat) (hi : 8 * (i / 8) + 16 ≤ SIG_BYTES) :
    unaligned s (wireBase + BitVec.ofNat 64 i) = raw.extractLsb' (8 * i) 64 := by
  have hbound : i < SIG_BYTES := by omega
  unfold unaligned
  rw [alignedAddr i hbound, wireOffset i hbound]
  dsimp only
  rw [aligned s msg pk raw h (i / 8) (by omega)]
  have he : wireBase + BitVec.ofNat 64 (8 * (i / 8)) + 8#64 =
      wireBase + BitVec.ofNat 64 (8 * (i / 8 + 1)) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, bv_ofNat_add]
    congr 1
  rw [he, aligned s msg pk raw h (i / 8 + 1) (by omega), extract_pair _ _ _ (by omega)]
  congr 1
  omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeWire
