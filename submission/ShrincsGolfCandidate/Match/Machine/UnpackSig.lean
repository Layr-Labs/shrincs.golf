import ShrincsGolfCandidate.Match.Machine.UnpackTail

/-! # Lane U: the words in memory are the decoded signature -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2769.Bind2 (chainLike_succ)
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_CARRY)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Fields as runs of bytes -/

theorem ext_num (sig : Sig) (s w : Nat) : (sig.extractLsb' s w).toNat = sig.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem small_ext (sig : Sig) : (sig.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = smallN sig := ext_num _ _ _
theorem lo_ext (sig : Sig) (i : Nat) : (sig.extractLsb' (120 * i) 120).toNat = byt sig (15 * i) 15 := by
  rw [ext_num, byt, show 8 * (15 * i) = 120 * i by ring]
theorem carry_ext (sig : Sig) (c : Nat) : (sig.extractLsb' (OFF_CARRY + 104 * c) 104).toNat = byt sig (2513 + 13 * c) 13 := by
  rw [ext_num, byt, show OFF_CARRY + 104 * c = 8 * (2513 + 13 * c) by show 20104 + 104 * c = _; ring]
theorem top_ext (sig : Sig) : (sig.extractLsb' OFF_TOP 80).toNat = byt sig 2565 10 := ext_num _ _ _
theorem salt_ext (sig : Sig) : (sig.extractLsb' OFF_SALT 88).toNat = byt sig 2575 11 := ext_num _ _ _

/-- A signature bit in a run of bytes. -/
theorem byt_bit (sig : Sig) (j n i : Nat) (hi : i < 8 * n) : (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := by
  rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]

theorem salt88_ext (sig : Sig) : (if sig.getLsbD (OFF_STREAM + STREAM_BITS + 5) then 2 ^ 88 else 0) = (byt sig 2512 1 / 2 ^ 7) * 2 ^ 88 := by
  have hB := byt_lt sig 2512 1
  have hbit : sig.getLsbD (OFF_STREAM + STREAM_BITS + 5) = decide (byt sig 2512 1 / 2 ^ 7 % 2 = 1) := by
    rw [← Nat.testBit_eq_decide_div_mod_eq, byt_bit sig 2512 1 7 (by decide)]
    rfl
  rw [hbit]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem bit_ext (sig : Sig) (N i : Nat) (hi : i < 133) :
    (if i < 128 then sig.getLsbD (OFF_MID + i) else sig.getLsbD (OFF_STREAM + STREAM_BITS + (i - 128))) = decide (bitW sig N i % 2 = 1) := by
  have o_mid : OFF_MID = 20688 := rfl
  have o_st : OFF_STREAM + STREAM_BITS = 20098 := rfl
  unfold bitW
  by_cases h1 : i < 64
  · rw [if_pos (by omega), if_pos h1, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o_mid]
  by_cases h2 : i < 128
  · rw [if_pos h2, if_neg h1, if_pos h2, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o_mid]
    congr 1; omega
  · rw [if_neg h2, if_neg h1, if_neg h2, ← Nat.testBit_eq_decide_div_mod_eq, bitT, Nat.testBit_div_two_pow, byt_bit _ _ _ _ (by omega), o_st]
    congr 1; omega

/-! ### Nodes -/

theorem node_words {x : Nat} (hx : x < 2 ^ 129) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x % 2 ^ 64) ∧
    nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, ← BitVec.testBit_toNat, e, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem slot_addr (i : Nat) : BitVec.ofNat 64 (slotA i) = BitVec.ofNat 64 (0x2000 + 32 * i) := rfl

/-- Slot `i` holds the number `x`. -/
theorem node_of_slot {t : MachineState} {sig : Sig} {N i x : Nat} (h : Slots t sig N 133) (hi : i < 133) (hx : x < 2 ^ 129)
    (h0 : x % 2 ^ 64 = byt sig (15 * i) 15 % 2 ^ 64) (h1 : x / 2 ^ 64 % 2 ^ 64 = slot1 sig N i % 2 ^ 64) (h2 : x / 2 ^ 128 = slot2 N i) :
    NodeAt t (BitVec.ofNat 64 (0x2000 + 32 * i)) (BitVec.ofNat 129 x) := by
  obtain ⟨w0, w1, w2⟩ := h i hi
  obtain ⟨n0, n1, n2⟩ := node_words hx
  refine ⟨by rw [w0, n0, h0], ?_, ?_⟩
  · rw [bv_ofNat_add, w1, n1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  · rw [bv_ofNat_add, w2, n2, h2]

theorem chain_at {t : MachineState} {sig : Sig} {N i : Nat} (h : Slots t sig N 133) (hi : i < 133) :
    NodeAt t (BitVec.ofNat 64 (slotA i))
      (BitVec.ofNat 129 ((sig.extractLsb' (120 * i) 120).toNat +
        (if (if i < 128 then sig.getLsbD (OFF_MID + i) else sig.getLsbD (OFF_STREAM + STREAM_BITS + (i - 128))) then 2 ^ 120 else 0) +
        (FracCodec.decode smallRad N).getD (16 + i) 0 * 2 ^ 121)) := by
  have hD := dig_lt N (i := 16 + i) (by omega)
  have hD' := (smallRad_le (16 + i) (by omega)).2.2.1 (by omega)
  have hL := byt_lt sig (15 * i) 15
  have e : (if (if i < 128 then sig.getLsbD (OFF_MID + i) else sig.getLsbD (OFF_STREAM + STREAM_BITS + (i - 128))) then 2 ^ 120 else 0) = bitW sig N i % 2 * 2 ^ 120 := by
    rw [bit_ext sig N i hi]
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [e, lo_ext, dig_eq N (by omega)]
  have hB : bitW sig N i % 2 < 2 := Nat.mod_lt _ (by decide)
  refine node_of_slot h (by omega) ?_ ?_ ?_ ?_
  all_goals try simp only [slot1, slot2]
  all_goals generalize bitW sig N i % 2 = B at *
  all_goals omega

/-! ### The parsed signature -/

theorem sig_in_mem {t : MachineState} {sig : Sig} {p : ParsedSig} (hN : smallN sig < smallRad.prod) (hdec : decodeSig sig = some p)
    (hd : Digs t (smallN sig) 185) (hs : Slots t sig (smallN sig) 133) (hh : Hd t sig (smallN sig)) (hc : Cars t sig (smallN sig) 4)
    (u0 : t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2565 8))
    (u1 : t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2573 2 + dig (smallN sig) 9 * 2 ^ 16)) : SigInMem t p := by
  unfold decodeSig at hdec
  rw [small_ext, FracCodec.decodeChecked, if_pos hN] at hdec
  cases hdec
  set N := smallN sig
  have b88 := byt_lt sig 2575 11
  have bTail := byt_lt sig 2512 1
  have d15 := dig_lt N (i := 15) (by decide)
  have d15' := (smallRad_le 15 (by decide)).2.1 (by decide)
  have er : (BitVec.ofNat R_BITS ((sig.extractLsb' OFF_SALT 88).toNat + (if sig.getLsbD (OFF_STREAM + STREAM_BITS + 5) then 2 ^ 88 else 0) +
      (FracCodec.decode smallRad N).getD 15 0 * 2 ^ 89)).toNat =
      byt sig 2575 11 + (byt sig 2512 1 / 2 ^ 7) * 2 ^ 88 + dig N 15 * 2 ^ 89 := by
    rw [salt_ext, salt88_ext, dig_eq N (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show _ < 2 ^ 97; omega
  have s0 := byt_sub sig 2575 11 0 8 (by decide)
  have s1 := byt_sub sig 2575 11 8 3 (by decide)
  refine ⟨?_, ?_, fun l => ?_, ?_, fun c hc4 => ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · refine hh.r0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s0]; omega
  · refine hh.r1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s1]; omega
  · have e : (FracCodec.decode smallRad N).getD l.val 0 = dig N l.val := dig_eq N (by omega)
    rw [show (ParsedSig.ctr _ l) = (FracCodec.decode smallRad N).getD l.val 0 from rfl, e, ← hh.ctr l.val l.isLt]; congr 1; exact bv_ofNat_add _ _
  · have b := byt_lt sig 2565 10
    have t0 := byt_sub sig 2565 10 0 8 (by decide)
    have t1 := byt_sub sig 2565 10 8 2 (by decide)
    have e : (sig.extractLsb' OFF_TOP 80).toNat + (FracCodec.decode smallRad N).getD 9 0 * 2 ^ 80 = byt sig 2565 10 + dig N 9 * 2 ^ 80 := by
      rw [top_ext, dig_eq N (by decide)]
    show W2At t ADDR_CARRY ((sig.extractLsb' OFF_TOP 80).toNat + (FracCodec.decode smallRad N).getD 9 0 * 2 ^ 80)
    rw [e]
    refine ⟨u0.trans (BitVec.eq_of_toNat_eq ?_), u1.trans ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [t1]; congr 1; omega
  · have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * c) := by
      rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
    obtain ⟨h0, h1⟩ := hc c hc4
    have b := byt_lt sig (2513 + 13 * c) 13
    have t0 := byt_sub sig (2513 + 13 * c) 13 0 8 (by decide)
    have t1 := byt_sub sig (2513 + 13 * c) 13 8 5 (by decide)
    rw [Nat.add_zero] at t0
    rw [ParsedSig.carried, dif_pos hc4]
    show W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1))) ((sig.extractLsb' (OFF_CARRY + 104 * c) 104).toNat + (FracCodec.decode smallRad N).getD (10 + c) 0 * 2 ^ 104)
    rw [carry_ext, dig_eq N (by omega), e]
    refine ⟨h0.trans (BitVec.eq_of_toNat_eq ?_), ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [bv_ofNat_add, h1, t1]; congr 1; omega
  · rcases i with _ | i
    · exact chain_at hs (by decide)
    · have hc' : 1 + i = i + 1 := Nat.add_comm 1 i
      have hlt : i < N_CHAINS := by show i < 132; omega
      rw [← hc', chainLike_succ _ ⟨i, hlt⟩]
      exact chain_at hs (by omega)
  · rw [ParsedSig.non, dif_pos hi]
    show t.getMem (S2795.Machine.Img.ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + i))) = BitVec.ofNat 64 ((FracCodec.decode smallRad N).getD (4 + i) 0)
    rw [dig_eq N (by omega), ← hd _ (by omega)]; congr 1; exact bv_ofNat_add _ _
  · have hj : j.val < 36 := j.isLt
    have e : (FracCodec.decode smallRad N).getD (17 + N_CHAINS + j.val) 0 = dig N (149 + j.val) := dig_eq N (i := 149 + j.val) (by omega)
    rw [show (ParsedSig.hi _ j) = (FracCodec.decode smallRad N).getD (17 + N_CHAINS + j.val) 0 from rfl, e, ← hd _ (by omega)]; congr 1; exact bv_ofNat_add _ _

end ShrincsGolfCandidate.S2769.Machine.UnpackU
