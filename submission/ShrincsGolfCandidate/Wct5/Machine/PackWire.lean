import ShrincsGolfCandidate.Wct5.GroupedWire
import ShrincsGolfCandidate.Wct5.Machine.PackBuffer
import ShrincsGolfCandidate.Wct5.Machine.PackFields

namespace ShrincsGolfCandidate.Wct5.Machine.PackWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.PackBuffer
open ShrincsGolfCandidate.Wct5.Machine.PackFields

theorem oldHtByte_mem (s : MachineState) (l : Fin 5) (j : Nat) (hj : j < 3) :
    oldHtByte (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64) l j =
      s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3*l.val+j)) := by
  fin_cases l <;> interval_cases j <;> rfl

/-- The three stores at the end of signing replace exactly the serialized counter suffix. -/
theorem packed_readBuffer_eq (p : ParsedSig) (s t : MachineState)
    (hold : readBuffer s LAYOUT_SIG 3453 = legacyEncodeSig p)
    (hfts : (s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 20 28 = p.ctrFts)
    (hht : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3*l.val+b)) =
        (p.ctrsHt l).extractLsb' (8*b) 8)
    (hm : PackedMemory s t) : readBuffer t LAYOUT_SIG 3449 = GroupedWire.pack (encodeSig p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 27592 at hi
  refine Eq.trans (b := (encodeSig p).getLsbD (GroupedWire.source i)) ?_ (GroupedWire.bit_pack (encodeSig p) i hi).symm
  by_cases hp : i < 27476
  · rw [GroupedWire.source, if_pos hp, encodeSig_prefix p i hp, ← hold]
    exact prefix_bit s t hm (word0_prefix _ _ _ _) i hp
  · have hlo : 27476 ≤ i := Nat.le_of_not_lt hp
    have hj : i - 27476 < 116 := by omega
    have hb := suffix_bit s t hm (i-27476) hj
    rw [show 27476+(i-27476)=i by omega] at hb
    have key : GroupedWire.source i = 27476+internalBit (i-27476) := by
      unfold GroupedWire.source internalBit
      split_ifs <;> omega
    have bound : internalBit (i-27476)<140 := by unfold internalBit; split_ifs <;> omega
    rw [key, encodeSig_counterBit p _ (by omega) (by omega), Nat.add_sub_cancel_left, hb]
    exact (counterBit_words _ _ _ p.ctrFts p.ctrsHt hfts
      (fun l b h => (oldHtByte_mem s l b h).trans (hht l b h)) (i-27476) hj).symm

end ShrincsGolfCandidate.Wct5.Machine.PackWire
