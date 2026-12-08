import ShrincsGolfCandidate.S2795.Machine.UnpackTail

/-! # Lane U: the words in memory are the decoded signature -/

namespace ShrincsGolfCandidate.S2795.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds CodecBits

set_option maxRecDepth 8000

/-! ### Fields as runs of bytes -/

theorem ext_num (sig : Sig) (s w : Nat) : (sig.extractLsb' s w).toNat = sig.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem small_ext (sig : Sig) : (sig.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = smallN sig := ext_num _ _ _
theorem lo_ext (sig : Sig) (i : Nat) : loN sig i = byt sig (15 * i) 15 := by
  rw [loN, ext_num, byt, show 8 * (15 * i) = 120 * i by ring]
theorem carry_ext (sig : Sig) (c : Nat) : (sig.extractLsb' (OFF_CARRY + 104 * c) 104).toNat = byt sig (2535 + 13 * c) 13 := by
  rw [ext_num, byt, show OFF_CARRY + 104 * c = 8 * (2535 + 13 * c) by rw [offs.1]; ring]
theorem salt_ext (sig : Sig) : (sig.extractLsb' OFF_SALT 88).toNat = byt sig 2600 11 := ext_num _ _ _

theorem bit_ext (sig : Sig) (N i : Nat) (hi : i < 133) : bitN sig (FracCodec.decode smallRad N) i = decide (bitW sig N i % 2 = 1) := by
  unfold bitN bitW
  by_cases h1 : i < 64
  · rw [if_pos (by omega), if_pos h1, ← Nat.testBit_eq_decide_div_mod_eq, byt, Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, offs.2.2.1, Nat.add_comm]
  by_cases h2 : i < 128
  · rw [if_pos h2, if_neg h1, if_pos h2, ← Nat.testBit_eq_decide_div_mod_eq, byt, Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, offs.2.2.1]
    congr 1; omega
  · rw [if_neg h2, if_neg h1, if_neg h2, dig_eq N (by decide), Nat.testBit_eq_decide_div_mod_eq]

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
theorem node_of_slot {t : MachineState} {sig : Sig} {N i x : Nat} (h : Slots t sig N 169) (hi : i < 169) (hx : x < 2 ^ 129)
    (h0 : x % 2 ^ 64 = byt sig (15 * i) 15 % 2 ^ 64) (h1 : x / 2 ^ 64 % 2 ^ 64 = slot1 sig N i % 2 ^ 64) (h2 : x / 2 ^ 128 = slot2 N i) :
    NodeAt t (BitVec.ofNat 64 (0x2000 + 32 * i)) (BitVec.ofNat 129 x) := by
  obtain ⟨w0, w1, w2⟩ := h i hi
  obtain ⟨n0, n1, n2⟩ := node_words hx
  refine ⟨by rw [w0, n0, h0], ?_, ?_⟩
  · rw [bv_ofNat_add, w1, n1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  · rw [bv_ofNat_add, w2, n2, h2]

theorem chain_at {t : MachineState} {sig : Sig} {N i : Nat} (h : Slots t sig N 169) (hi : i < 133) :
    NodeAt t (BitVec.ofNat 64 (slotA i)) (chainN sig (FracCodec.decode smallRad N) i) := by
  have hD := dig_lt N (i := 11 + i) (by omega)
  have hD' := (smallRad_le (11 + i) (by omega)).2.2.1 (by omega)
  have hL := byt_lt sig (15 * i) 15
  have e : (if bitN sig (FracCodec.decode smallRad N) i then 2 ^ 120 else 0) = bitW sig N i % 2 * 2 ^ 120 := by
    rw [bit_ext sig N i hi]
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [chainN, e, lo_ext, dig_eq N (by omega)]
  have hB : bitW sig N i % 2 < 2 := Nat.mod_lt _ (by decide)
  refine node_of_slot h (by omega) ?_ ?_ ?_ ?_
  all_goals try simp only [slot1, slot2, if_pos hi]
  all_goals generalize bitW sig N i % 2 = B at *
  all_goals omega

theorem mnode_at {t : MachineState} {sig : Sig} {N j : Nat} (h : Slots t sig N 169) (hj : j < 36) :
    NodeAt t (BitVec.ofNat 64 (mnodeA j)) (nodeN sig (FracCodec.decode smallRad N) j) := by
  have hD := dig_lt N (i := 11 + (133 + j)) (by omega)
  have hD' := (smallRad_le (11 + (133 + j)) (by omega)).2.2.2.1 (by omega)
  have hL := byt_lt sig (15 * (133 + j)) 15
  rw [nodeN, lo_ext, show 12 + N_CHAINS + j = 11 + (133 + j) by show 12 + 132 + j = _; omega, dig_eq N (by omega),
    show 1 + N_CHAINS + j = 133 + j by show 1 + 132 + j = _; omega, show mnodeA j = 0x2000 + 32 * (133 + j) by unfold mnodeA; omega]
  refine node_of_slot h (by omega) ?_ ?_ ?_ ?_
  all_goals try simp only [slot1, slot2, if_neg (show ¬ 133 + j < 133 by omega)]
  all_goals omega

/-! ### The parsed signature -/

theorem asm_chain (sig : Sig) (ds : List Nat) {i : Nat} (h : i < 133) : (asm sig ds).chainLike i = chainN sig ds i := by
  rcases i with _ | i
  · rfl
  · have := chainLike_succ (asm sig ds) ⟨i, by show i < 132; omega⟩
    rw [Nat.add_comm i 1]; exact this

theorem asm_carry (sig : Sig) (ds : List Nat) {c : Nat} (h : c < 5) : (asm sig ds).carried c = carryN sig ds c := by
  rcases c with _ | c
  · rfl
  · exact carried_succ (asm sig ds) ⟨c, by omega⟩

theorem sig_in_mem {t : MachineState} {sig : Sig} {N : Nat} (hs : Slots t sig N 169) (hh : Hd t sig N) (hc : Cars t sig N 5) :
    SigInMem t (asm sig (FracCodec.decode smallRad N)) := by
  have b88 := byt_lt sig 2600 11
  have d10 := dig_lt N (i := 10) (by decide)
  have d10' : smallRad.getD 10 0 = 256 := by decide +kernel
  have er : (asm sig (FracCodec.decode smallRad N)).r.toNat = byt sig 2600 11 + dig N 10 * 2 ^ 88 := by
    show (saltN sig (FracCodec.decode smallRad N)).toNat = _
    rw [saltN, salt_ext, dig_eq N (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show _ < 2 ^ 96; omega
  have s0 := byt_sub sig 2600 11 0 8 (by decide)
  have s1 := byt_sub sig 2600 11 8 3 (by decide)
  refine ⟨?_, ?_, fun l => ?_, fun c hc5 => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · refine hh.r0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s0]; omega
  · refine hh.r1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s1]; omega
  · have e : (asm sig (FracCodec.decode smallRad N)).ctr l = dig N l.val := dig_eq N (by omega)
    rw [e, ← hh.ctr l.val l.isLt]; congr 1; exact bv_ofNat_add _ _
  · have e : ADDR_CARRY + BitVec.ofNat 64 (16 * c) = BitVec.ofNat 64 (0x1090 + 16 * c) := bv_ofNat_add _ _
    obtain ⟨h0, h1⟩ := hc c hc5
    have b := byt_lt sig (2535 + 13 * c) 13
    have t0 := byt_sub sig (2535 + 13 * c) 13 0 8 (by decide)
    have t1 := byt_sub sig (2535 + 13 * c) 13 8 5 (by decide)
    rw [Nat.add_zero] at t0
    rw [asm_carry _ _ hc5, carryN, carry_ext, dig_eq N (by omega), e]
    refine ⟨h0.trans (BitVec.eq_of_toNat_eq ?_), ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [bv_ofNat_add, h1, t1]; congr 1; omega
  · rw [asm_chain _ _ hi]; exact chain_at hs hi
  · have e : (asm sig (FracCodec.decode smallRad N)).node j = nodeN sig (FracCodec.decode smallRad N) j := node_val _ ⟨j, hj⟩
    rw [e]; exact mnode_at hs hj

end ShrincsGolfCandidate.S2795.Machine.UnpackU
