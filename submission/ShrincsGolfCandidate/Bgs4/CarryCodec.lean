import ShrincsGolfCandidate.Bgs4.CarryWire
import ShrincsGolfCandidate.Bgs4.HMsgCarry
import ShrincsGolfCandidate.Bgs4.SchemeCodec

namespace ShrincsGolfCandidate.Bgs4.CarryCodec

open ShrincsGolf ShrincsGolfCandidate.Bgs4 Scheme

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- Changing the carried byte preserves every bit below its omitted slice. -/
theorem widen_low (c d : BitVec 16) (w : CarryWire.Compact) (i : Nat) (hi : i < 23120) :
    (CarryWire.widen c w).getLsbD i = (CarryWire.widen d w).getLsbD i := by
  rw [CarryWire.widen_bit, CarryWire.widen_bit]
  split_ifs <;> rfl

theorem restore_extract (c : BitVec 16) (s : CarryWire.Full) (hn : CarryWire.Normalized s)
    (start width : Nat) (hb : start + width ≤ 23120) :
    (CarryWire.restore c s).extractLsb' start width = s.extractLsb' start width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  unfold CarryWire.restore
  rw [widen_low c (CarryWire.carry s) _ _ (by omega), CarryWire.widen_compact s hn]

theorem normalized_of_decode {s : CarryWire.Full} {p : ParsedSig} (hd : decodeSig s = some p) :
    CarryWire.Normalized s := trivial

theorem carry_encodeSig (p : ParsedSig) :
    CarryWire.carry (encodeSig p) = HMsgCarry.nodeByte (p.merkle ⟨39, by decide⟩) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [CarryWire.carry, HMsgCarry.nodeByte, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
  have hq : merkleSlotOfBit (23120 + i) = 39 := by
    unfold merkleSlotOfBit
    split_ifs <;> omega
  have hoff : merkleBitOff 39 = 23015 := by decide +kernel
  simp only [sigBit, show ¬23120 + i < 1184 by omega, show ¬23120 + i < 2636 by omega,
    show ¬23120 + i < 2730 by omega, show ¬23120 + i < 18346 by omega,
    show 23120 + i < 23136 by omega, if_false, if_true, hq,
    show 39 < MERKLE_SLOTS by decide, ↓reduceDIte, hoff]
  rw [show 23120 + i - 23015 = 105 + i by omega]

theorem decode_restore_exists {s : CarryWire.Full} {p : ParsedSig}
    (hd : decodeSig s = some p) (c : BitVec 16) :
    ∃ p', decodeSig (CarryWire.restore c s) = some p' ∧ p'.r = p.r := by
  have hn := normalized_of_decode hd
  have hr := restore_extract c s hn 2636 94 (by decide)
  have hs := restore_extract c s hn 0 1184 (by decide)
  unfold decodeSig at hd ⊢
  rw [hs]
  cases hds : Security.WaveD.FracCodec.decodeChecked smallRadices (s.extractLsb' 0 1184).toNat with
  | none => simp only [hds] at hd; cases hd
  | some ds =>
    simp only [hds] at hd
    cases hd
    exact ⟨_, rfl, hr⟩

theorem canonical_restore (c : BitVec 16) (s : CarryWire.Full)
    (hn : CarryWire.Normalized s) (hc : CarryWire.carry s = c) :
    CarryWire.restore c (CarryWire.skeleton s) = s := by
  rw [← hc]
  exact CarryWire.restore_skeleton s hn

end ShrincsGolfCandidate.Bgs4.CarryCodec
