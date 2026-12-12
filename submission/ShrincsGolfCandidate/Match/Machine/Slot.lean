import ShrincsGolfCandidate.Match.Machine.Defs

/-!
# Path nodes with copied low bits

A slot holds the sent part of a path node and a mask; the code joins it with the low bits of the node next to it.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem posNat_lt (p : HTPos) : p.nat < 2 ^ 37 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

/-- A nonce in the `step` field of a header. -/
theorem hdr_nonce (kind layer idx1 idx2 n : Nat) (hn : n < 128) :
    packHdr0 0 kind layer idx1 idx2 0 0 ||| (BitVec.ofNat 64 n <<< 33) = packHdr0 0 kind layer idx1 idx2 n 0 := by
  unfold packHdr0
  rw [bv_or_shift_eq_add (k := 33) (by omega) (by decide) (by omega)]
  refine congrArg _ ?_
  omega

/-- The nonce of the round-0 owner root in the `idx1` field of its header (`wireRootN`). -/
theorem hdr_root (n : Nat) (hn : n < 4096) :
    packHdr0 0 KIND_BGS_NODE 0 0 0 0 0 ||| (BitVec.ofNat 64 n <<< 16) = packHdr0 0 KIND_BGS_NODE 0 n 0 0 0 := by
  have k5 : KIND_BGS_NODE = 5 := rfl
  unfold packHdr0
  rw [k5, bv_or_shift_eq_add (k := 16) (by norm_num) (by omega) (by omega)]
  refine congrArg _ ?_
  omega

/-- The joined node. -/
def joined (v b : Nat) (cur : Node) : Node := BitVec.ofNat 129 (v + cur.toNat % 2 ^ b)

theorem join_words {v b : Nat} (hb : b ≤ 63) (hv : v % 2 ^ b = 0) (hlt : v + 2 ^ b ≤ 2 ^ 128) (cur : Node) :
    BitVec.ofNat 64 v ||| (BitVec.ofNat 64 (2 ^ b - 1) &&& nodeLo0 cur) = nodeLo0 (joined v b cur) ∧ BitVec.ofNat 64 (v / 2 ^ 64) = nodeLo1 (joined v b cur) ∧
      nodeHiBit (joined v b cur) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hv
  have hr : cur.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  have hn : (joined (2 ^ b * q) b cur).toNat = 2 ^ b * q + cur.toNat % 2 ^ b := by
    unfold joined; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : (nodeLo0 cur).toNat % 2 ^ b = cur.toNat % 2 ^ b := by
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have h64 : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← pow_add]; congr 1; omega
  have hd : (2 ^ b * q + cur.toNat % 2 ^ b) / 2 ^ 64 = 2 ^ b * q / 2 ^ 64 := by
    rw [h64, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hr, Nat.add_zero,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
  have hm : (2 ^ b * q + cur.toNat % 2 ^ b) % 2 ^ 64 = 2 ^ b * (q % 2 ^ (64 - b)) + cur.toNat % 2 ^ b := by
    rw [h64, Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.add_comm]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ b - 1)
      (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, hl,
      nodeLo0, BitVec.extractLsb'_toNat, hn, Nat.shiftRight_zero, hm, h64, Nat.mul_mod_mul_left, Nat.two_pow_add_eq_or_of_lt hr]
  · rw [BitVec.toNat_ofNat, nodeLo1, BitVec.extractLsb'_toNat, hn, Nat.shiftRight_eq_div_pow, hd]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

theorem getD_le {l : List Nat} {c : Nat} (h : ∀ x ∈ l, x ≤ c) (j : Nat) : l.getD j 0 ≤ c := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
theorem mBit_le (t d : Nat) : mBit t d ≤ 19 := getD_le (by unfold mBits; split <;> decide) _
theorem slotBits_le (p : HTPos) (j : Nat) : (slotBits p).getD j 0 ≤ 19 := by
  refine getD_le (fun x hx => ?_) j
  simp only [slotBits, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with ⟨k, -, rfl⟩ | ⟨l, -, k, -, rfl⟩
  · unfold ftsBits; split_ifs <;> [decide; exact mBit_le _ _]
  · unfold layBits; split_ifs <;> [exact Nat.zero_le _; exact mBit_le _ _]

theorem slotBase_ok (p : HTPos) (sg : ParsedSig) (hh : ∀ j, sg.hi j < 144) (j : Nat) :
    slotBase p sg j % 2 ^ (slotBits p).getD j 0 = 0 ∧ slotBase p sg j + 2 ^ (slotBits p).getD j 0 ≤ 2 ^ 128 := by
  have hb := slotBits_le p j
  unfold slotBase
  generalize (slotBits p).getD j 0 = b at *
  have h1 := (sg.stream.extractLsb' (slotOff p j) (120 - b)).isLt
  generalize (sg.stream.extractLsb' (slotOff p j) (120 - b)).toNat = x at *
  have h2 : (if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) < 144 := by split_ifs <;> [exact hh _; decide]
  generalize (if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) = y at *
  have h3 : 2 ^ 120 = 2 ^ (120 - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  constructor
  · rw [h3, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_mod_left]
  · have : (x + 1) * 2 ^ b ≤ 2 ^ 120 := h3 ▸ Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- What the code computes from a slot. -/
theorem SlotAt.join {s : MachineState} {a v b : Nat} (h : SlotAt s a v b) (hb : b ≤ 63) (hv : v % 2 ^ b = 0) (hlt : v + 2 ^ b ≤ 2 ^ 128) (cur : Node) :
    s.getMem (BitVec.ofNat 64 a) ||| (s.getMem (BitVec.ofNat 64 (a + 24)) &&& nodeLo0 cur) = nodeLo0 (joined v b cur) ∧
      s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 (joined v b cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (joined v b cur)) := by
  obtain ⟨h1, h2, h3⟩ := join_words hb hv hlt cur
  rw [h.lo, h.hi, h.mask, h3]; exact ⟨h1, h2, rfl⟩

theorem SlotsInMem.join {s : MachineState} {p : HTPos} {sg : ParsedSig} (h : SlotsInMem s p sg) (hh : ∀ j, sg.hi j < 144) {j : Nat} (hj : j < 36) (cur : Node) :
    s.getMem (BitVec.ofNat 64 (mnodeA j)) ||| (s.getMem (BitVec.ofNat 64 (mnodeA j + 24)) &&& nodeLo0 cur) = nodeLo0 (sibAt p sg j cur) ∧
      s.getMem (BitVec.ofNat 64 (mnodeA j + 8)) = nodeLo1 (sibAt p sg j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt p sg j cur)) :=
  (h j hj).join ((slotBits_le p j).trans (by decide)) (slotBase_ok p sg hh j).1 (slotBase_ok p sg hh j).2 cur

end ShrincsGolfCandidate.S2769.Machine
