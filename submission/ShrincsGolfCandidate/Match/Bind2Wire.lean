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

/-- `slotBits` from the two shallow flags. -/
def flagBits (s1 s3 : Nat) : List Nat :=
  (List.range (4 + (s1 + s3))).map (ftsBits (4 + (s1 + s3))) ++ (List.range 4).flatMap fun l =>
    (List.range ((if l = 1 then 10 - s1 else if l = 3 then 9 - s3 else 9) - 1 - (if l = 3 then 1 else 0))).map fun j =>
      if j + 1 = 0 then 0 else mBit l ((if l = 1 then 10 - s1 else if l = 3 then 9 - s3 else 9) - (j + 1))
theorem slotBits_flag (p : HTPos) : slotBits p = flagBits (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) := by
  have h : ∀ l < 4, pathLen l (p.leafAt l) = if l = 1 then 10 - shallow 1 p.lf1.val else if l = 3 then 9 - shallow 3 p.lf3.val else 9 := by
    have h0 : ¬ 512 ≤ p.lf0.val := Nat.not_le.2 p.lf0.isLt
    have h2 : ¬ 512 ≤ p.lf2.val := Nat.not_le.2 p.lf2.isLt
    intro l hl
    interval_cases l
    · show 9 - (if 512 ≤ p.lf0.val then 1 else 0) = 9; rw [if_neg h0]
    · rfl
    · show 9 - (if 512 ≤ p.lf2.val then 1 else 0) = 9; rw [if_neg h2]
    · rfl
  unfold slotBits flagBits layLen layBits
  refine congrArg₂ _ rfl ?_
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun l hl => ?_)
  rw [h l (List.mem_range.1 hl)]

theorem shallow_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide
theorem slotBits_length (p : HTPos) : (slotBits p).length = N_MERKLE := by
  have h : ∀ s1 < 2, ∀ s3 < 2, (flagBits s1 s3).length = N_MERKLE := by decide +kernel
  rw [slotBits_flag]; exact h _ (shallow_lt _ _) _ (shallow_lt _ _)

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
    · unfold layBits; split_ifs <;> first | exact Nat.zero_le _ | exact mBit_le _ _
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- **Equal path nodes and shallow nonces, equal sent bits.** `cur` is the node next to path node `j`. -/
theorem wire_back {p : HTPos} {sg : ParsedSig} {L : List Node} {n1 n3 : Nat}
    (hh : ∀ j, sg.hi j < HI_A) (hn : ∀ t : Fin 5, sg.nonce t < mNonce t.val) (hp : padOK p sg = true)
    (hs : ∀ j < N_MERKLE, ∃ cur, sibAt p sg j cur = L.getD j 0)
    (h1 : nonFull p sg 1 = n1) (h3 : nonFull p sg 3 = n3) :
    sg.hi = (fun j => (L.getD j.val 0).toNat / 2 ^ 120) ∧ sg.stream = streamOf p L n1 n3 := by
  have key : ∀ j (hj : j < N_MERKLE), sg.hi ⟨j, hj⟩ = (L.getD j 0).toNat / 2 ^ 120 ∧
      (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat = (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 := fun j hj => by
    obtain ⟨cur, e⟩ := hs j hj
    unfold sibAt at e
    dsimp only at e
    rw [dif_pos hj] at e
    exact node_parts (slotBits_le p j) (hh _) (BitVec.isLt _) (Nat.mod_lt _ (Nat.two_pow_pos _)) e
  have hnon1 : sg.non 1 < mNonce 1 := by unfold ParsedSig.non; rw [dif_pos (by decide)]; exact hn ⟨1, by decide⟩
  have hnon3 : sg.non 3 < mNonce 3 := by unfold ParsedSig.non; rw [dif_pos (by decide)]; exact hn ⟨3, by decide⟩
  have hhi1 : nonHi p sg 1 = if shallow 1 p.lf1.val = 1 then n1 / mNonce 1 else 0 := by
    by_cases hs1 : shallow 1 p.lf1.val = 1
    · rw [if_pos hs1, ← h1, nonFull, Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hnon1, Nat.zero_add]
    · rw [if_neg hs1]; unfold nonHi; rw [if_neg (by intro h; exact hs1 h.2), if_neg (by omega)]
  have hhi3 : nonHi p sg 3 = if shallow 3 p.lf3.val = 1 then n3 / mNonce 3 else 0 := by
    by_cases hs3 : shallow 3 p.lf3.val = 1
    · rw [if_pos hs3, ← h3, nonFull, Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hnon3, Nat.zero_add]
    · rw [if_neg hs3]; unfold nonHi; rw [if_neg (by omega), if_neg (by intro h; exact hs3 h.2)]
  refine ⟨funext fun j => (key j.val j.isLt).1, BitVec.eq_of_toNat_eq ?_⟩
  let w : Nat → Nat := fun j =>
    if j < N_MERKLE then 120 - (slotBits p).getD j 0
    else if j = N_MERKLE then shallow 1 p.lf1.val
    else 2 * shallow 3 p.lf3.val
  have hoff : ∀ j ≤ N_MERKLE, offW w j = slotOff p j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [offW, ih (by omega), slotOff_eq p (j + 1) hj, offW, ← slotOff_eq p j (by omega)]
      simp only [w, if_pos (show j < N_MERKLE by omega)]
  have hoff1 : offW w (N_MERKLE + 1) = slotOff p N_MERKLE + shallow 1 p.lf1.val := by
    rw [offW, hoff N_MERKLE le_rfl]; simp [w]
  have hoff2 : offW w (N_MERKLE + 2) = slotOff p N_MERKLE + extraNonceBits p := by
    rw [offW, hoff1]; simp only [w, extraNonceBits, show ¬ (N_MERKLE + 1 < N_MERKLE) by decide,
      show ¬ (N_MERKLE + 1 = N_MERKLE) by decide, ite_false]; omega
  have h0 := pieces w sg.stream.toNat (N_MERKLE + 2)
  rw [hoff2, Nat.mod_eq_of_lt (of_decide_eq_true hp).1, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h0
  have hbase : ((List.range N_MERKLE).map fun j => sg.stream.toNat / 2 ^ offW w j % 2 ^ w j * 2 ^ offW w j).sum =
      ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j).sum := by
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.1 hj
    rw [hoff j hj.le, show w j = 120 - (slotBits p).getD j 0 from if_pos hj, ← (key j hj).2, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hp1 : sg.stream.toNat / 2 ^ offW w N_MERKLE % 2 ^ w N_MERKLE * 2 ^ offW w N_MERKLE =
      if shallow 1 p.lf1.val = 1 then (n1 / mNonce 1) * 2 ^ slotOff p N_MERKLE else 0 := by
    rw [hoff N_MERKLE le_rfl, show w N_MERKLE = shallow 1 p.lf1.val by simp [w]]
    by_cases hs1 : shallow 1 p.lf1.val = 1
    · have hext : (sg.stream.extractLsb' (slotOff p N_MERKLE) 1).toNat =
          sg.stream.toNat / 2 ^ slotOff p N_MERKLE % 2 ^ 1 := by
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      rw [hs1, if_pos rfl, ← hext]
      have e : (sg.stream.extractLsb' (slotOff p N_MERKLE) 1).toNat = nonHi p sg 1 := by unfold nonHi; rw [if_pos ⟨rfl, hs1⟩]
      rw [e, hhi1, if_pos hs1]
    · have hs0 : shallow 1 p.lf1.val = 0 := by have := shallow_lt 1 p.lf1.val; omega
      rw [hs0, if_neg (by omega), pow_zero, Nat.mod_one, Nat.zero_mul]
  have hp2 : sg.stream.toNat / 2 ^ offW w (N_MERKLE + 1) % 2 ^ w (N_MERKLE + 1) * 2 ^ offW w (N_MERKLE + 1) =
      if shallow 3 p.lf3.val = 1 then (n3 / mNonce 3) * 2 ^ (slotOff p N_MERKLE + shallow 1 p.lf1.val) else 0 := by
    rw [hoff1, show w (N_MERKLE + 1) = 2 * shallow 3 p.lf3.val by simp [w]]
    by_cases hs3 : shallow 3 p.lf3.val = 1
    · have hext : (sg.stream.extractLsb' (slotOff p N_MERKLE + shallow 1 p.lf1.val) 2).toNat =
          sg.stream.toNat / 2 ^ (slotOff p N_MERKLE + shallow 1 p.lf1.val) % 2 ^ 2 := by
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      rw [hs3, if_pos rfl, show 2 * 1 = 2 by rfl, ← hext]
      have e : (sg.stream.extractLsb' (slotOff p N_MERKLE + shallow 1 p.lf1.val) 2).toNat = nonHi p sg 3 := by
        unfold nonHi; rw [if_neg (by omega), if_pos ⟨rfl, hs3⟩]
      rw [e, hhi3, if_pos hs3]
    · have hs0 : shallow 3 p.lf3.val = 0 := by have := shallow_lt 3 p.lf3.val; omega
      rw [hs0, if_neg (by omega), Nat.mul_zero, pow_zero, Nat.mod_one, Nat.zero_mul]
  rw [hbase, hp1, hp2] at h0
  rw [streamOf, ← h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sg.stream.isLt]

/-- **Every route fits the stream** (including the up to 3 shallow-leaf nonce high bits). -/
theorem slotOff_end (p : HTPos) : slotOff p N_MERKLE + extraNonceBits p ≤ STREAM_BITS := by
  have h : ∀ s1 < 2, ∀ s3 < 2, (((flagBits s1 s3).take N_MERKLE).map fun b => 120 - b).sum + (s1 + 2 * s3) ≤ STREAM_BITS := by decide +kernel
  unfold slotOff extraNonceBits
  rw [slotBits_flag]
  exact h _ (shallow_lt _ _) _ (shallow_lt _ _)

end ShrincsGolfCandidate.S2769.Bind2
