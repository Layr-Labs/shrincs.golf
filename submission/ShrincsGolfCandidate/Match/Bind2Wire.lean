import ShrincsGolfCandidate.Match.Bind2Codec

/-!
# Equal path nodes give equal sent bits (`Bind2Wire.lean`)

`wire_back`: if every path node that the verifier makes (`sibAt`) is the node `S j`, the top digits are in range and the unused stream bits are 0
(`padOK`), then the sent top digits and the whole stream are those that the signer writes for the nodes `S j` (`streamOf`). It holds for any numbers
of matched bits and any offsets, so for all routes. `slotOff_end`: every route
uses the whole stream.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf ShrincsGolfCandidate.S2769

/-- Offset after `j` pieces of the widths `w`. -/
def offW (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => offW w j + w j

/-- A number below `2 ^ offW w n` is the sum of its pieces. -/
theorem pieces (w : Nat → Nat) (x : Nat) : ∀ n, x % 2 ^ offW w n = ((List.range n).map fun j => x / 2 ^ offW w j % 2 ^ w j * 2 ^ offW w j).sum
  | 0 => by simp [offW, Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← pieces w x n, offW, pow_add, Nat.mod_mul, List.map_singleton, List.sum_singleton,
      Nat.mul_comm (2 ^ offW w n)]

theorem shallow_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide
theorem slotBits_length (p : HTPos) : (slotBits p).length = N_MERKLE :=
  (stream_route p).1

theorem slotOff_eq (p : HTPos) : ∀ j ≤ N_MERKLE, slotOff p j = offW (fun j => 120 - (slotBits p).getD j 0) j
  | 0, _ => rfl
  | j + 1, h => by
    have hj : j < (slotBits p).length := by rw [slotBits_length]; omega
    rw [offW, ← slotOff_eq p j (by omega), slotOff, List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.getD_eq_getElem _ _ hj]
    rfl

/-- A path node from its top digit, its sent bits and its matched bits. -/
theorem node_parts {hi x b c : Nat} {y : Node} (hb : b ≤ 120) (hh : hi < HI_A) (hx : x < 2 ^ (120 - b)) (hc : c < 2 ^ b)
    (e : BitVec.ofNat 129 (hi * 2 ^ 120 + x * 2 ^ b + c) = y) : hi = y.toNat / 2 ^ 120 ∧ x = y.toNat % 2 ^ 120 / 2 ^ b := by
  have h1 : x * 2 ^ b + c < 2 ^ 120 := calc
    _ < (x + 1) * 2 ^ b := by rw [Nat.succ_mul]; omega
    _ ≤ 2 ^ (120 - b) * 2 ^ b := Nat.mul_le_mul_right _ hx
    _ = 2 ^ 120 := by rw [← pow_add, Nat.sub_add_cancel hb]
  have h2 : hi < 135 := hh
  have e' : y.toNat = hi * 2 ^ 120 + (x * 2 ^ b + c) := by
    rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  rw [e']
  generalize hz : x * 2 ^ b + c = z at h1
  have h3 : (hi * 2 ^ 120 + z) % 2 ^ 120 = z := by omega
  refine ⟨by omega, ?_⟩
  rw [h3, ← hz, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem mBit_le (t d : Nat) : mBit t d ≤ 120 := by
  unfold mBit
  by_cases h : d - 1 < (mBits t).length
  · rw [List.getD_eq_getElem _ _ h]
    have : ∀ x ∈ mBits t, x ≤ 120 := by unfold mBits; split <;> decide
    exact this _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem slotBits_le (p : HTPos) (j : Nat) : (slotBits p).getD j 0 ≤ 120 := by
  by_cases h : j < (slotBits p).length
  · rw [List.getD_eq_getElem _ _ h]
    have hm := List.getElem_mem h
    generalize (slotBits p)[j] = b at hm
    simp only [slotBits, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ⟨k, _, rfl⟩ | ⟨l, _, k, _, rfl⟩
    · unfold ftsBits; split_ifs; exacts [by decide, mBit_le _ _]
    · unfold layBits; split <;> first | exact Nat.zero_le _ | exact mBit_le _ _
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- **Equal path nodes, equal sent bits.** `cur` is the node next to path node `j`. -/
theorem wire_back {p : HTPos} {sg : ParsedSig} {L : List Node} (hh : ∀ j, sg.hi j < HI_A) (hp : padOK p sg = true)
    (hs : ∀ j < N_MERKLE, ∃ cur, sibAt p sg j cur = L.getD j 0) :
    sg.hi = (fun j => (L.getD j.val 0).toNat / 2 ^ 120) ∧ sg.stream = streamOf p L := by
  have key : ∀ j (hj : j < N_MERKLE), sg.hi ⟨j, hj⟩ = (L.getD j 0).toNat / 2 ^ 120 ∧
      (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat = (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 := fun j hj => by
    obtain ⟨cur, e⟩ := hs j hj
    unfold sibAt at e
    dsimp only at e
    rw [dif_pos hj] at e
    exact node_parts (slotBits_le p j) (hh _) (BitVec.isLt _) (Nat.mod_lt _ (Nat.two_pow_pos _)) e
  refine ⟨funext fun j => (key j.val j.isLt).1, BitVec.eq_of_toNat_eq ?_⟩
  have h0 := pieces (fun j => 120 - (slotBits p).getD j 0) sg.stream.toNat N_MERKLE
  rw [← slotOff_eq p _ le_rfl, Nat.mod_eq_of_lt (of_decide_eq_true hp)] at h0
  have h1 : sg.stream.toNat = ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j).sum := by
    refine h0.trans (congrArg List.sum (List.map_congr_left fun j hj => ?_))
    have hj := List.mem_range.1 hj
    rw [← slotOff_eq p j hj.le, ← (key j hj).2, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [streamOf, ← h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sg.stream.isLt]

/-- Every route uses all the stream bits. -/
theorem slotOff_end (p : HTPos) : slotOff p N_MERKLE = STREAM_BITS :=
  (stream_route p).2

end ShrincsGolfCandidate.S2769.Bind2
