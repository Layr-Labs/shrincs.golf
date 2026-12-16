-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

/-- The suffix digit and the low word are the quotient by the entire
modulus. Its residue is supplied by the other child. -/
theorem node_parts {hi x w c m R : Nat} {y : Node} (hm : 0 < m)
    (hR : m * (R * 2 ^ w) = MERKLE_RADIX) (hh : hi < R) (hx : x < 2 ^ w) (hc : c < m)
    (e : BitVec.ofNat 129 ((hi * 2 ^ w + x) * m + c) = y) :
    hi = y.toNat / m / 2 ^ w ∧ x = y.toNat / m % 2 ^ w := by
  have bound {a b d n : Nat} (ha : a < n) (hb : b < d) : a * d + b < n * d := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right d ha)
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hb _
  have fit := bound (bound hh hx) hc
  rw [Nat.mul_comm (R * 2 ^ w) m, hR] at fit
  rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fit.trans (by decide)),
    Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, Nat.add_zero,
    Nat.mul_comm hi, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  exact ⟨rfl,rfl⟩

theorem slot_index {p : HTPos} {j : Nat} (hj : j < N_MERKLE) :
    slotIndex p j < N_MERKLE ∧ slotBack p (slotIndex p j) = j :=
  (slot_order_spec _ (slot_mod_spec p).1).1 _ hj
theorem slot_back {p : HTPos} {k : Nat} (hk : k < N_MERKLE) :
    slotBack p k < N_MERKLE ∧ slotIndex p (slotBack p k) = k :=
  (slot_order_spec _ (slot_mod_spec p).1).2 _ hk

theorem highOf_lt (p : HTPos) (L : List Node) (k : Fin N_MERKLE)
    (h : InMerkle (L.getD (slotBack p k) 0)) : highOf p L k < pathRad.getD k 0 := by
  obtain ⟨hj,he⟩ := slot_back (p := p) k.isLt
  obtain ⟨hm,hR⟩ := (slot_mod_spec p).2.2 _ hj
  rw [he] at hR
  unfold highOf
  dsimp only
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.div_lt_iff_lt_mul hm,
    Nat.mul_comm _ (slotMod p _)]
  exact h.trans_eq hR.symm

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
theorem wire_back {p : HTPos} {sg : ParsedSig} {L : List Node}
    (hh : ∀ j, sg.hi j < pathRad.getD j.val 0) (hp : padOK p sg = true)
    (hs : ∀ j < N_MERKLE, ∃ cur, sibAt p sg j cur = L.getD j 0) :
    sg.hi = (fun j => highOf p L j.val) ∧ sg.stream = streamOf p L := by
  have key (j : Nat) (hj : j < N_MERKLE) :
      hiN sg (slotIndex p j) = (L.getD j 0).toNat / slotMod p j / 2 ^ slotWidth p j ∧
      (sg.stream.extractLsb' (slotOff p j) (slotWidth p j)).toNat =
        (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j := by
    obtain ⟨cur,e⟩ := hs j hj
    obtain ⟨hm,hR⟩ := (slot_mod_spec p).2.2 j hj
    have hk := (slot_index (p := p) hj).1
    have hb : hiN sg (slotIndex p j) < pathRad.getD (slotIndex p j) 0 := by
      rw [hiN, dif_pos hk]; exact hh _
    exact node_parts hm hR hb (BitVec.isLt _) (Nat.mod_lt cur.toNat hm) e
  constructor
  · funext k
    obtain ⟨hj,he⟩ := slot_back (p := p) k.isLt
    have h := (key _ hj).1
    rw [he,hiN_val] at h
    exact h
  · apply BitVec.eq_of_toNat_eq
    have h0 := pieces (fun j => 120 - (slotBits p).getD j 0) sg.stream.toNat N_MERKLE
    rw [← slotOff_eq p _ le_rfl, Nat.mod_eq_of_lt (of_decide_eq_true hp)] at h0
    have h1 : sg.stream.toNat = ((List.range N_MERKLE).map fun j =>
        (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j * 2 ^ slotOff p j).sum := by
      refine h0.trans (congrArg List.sum (List.map_congr_left fun j hj => ?_))
      have hj := List.mem_range.1 hj
      rw [← slotOff_eq p j hj.le, ← (key j hj).2, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      rfl
    rw [streamOf, ← h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sg.stream.isLt]

/-- Every route uses all the stream bits. -/
theorem slotOff_end (p : HTPos) : slotOff p N_MERKLE = STREAM_BITS :=
  (stream_route p).2

private theorem red_lt {H lo hi e : Nat} (hl : lo < 2 ^ e) (hh : hi < H) : lo + hi * 2 ^ e < H * 2 ^ e :=
  calc _ < 2 ^ e + hi * 2 ^ e := Nat.add_lt_add_right hl _
    _ = (hi + 1) * 2 ^ e := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh

/-- A number written in pieces of `w j` bits: its size, and each piece. -/
theorem sum_lt {w x : Nat → Nat} (hx : ∀ j, x j < 2 ^ w j) : ∀ n, ((List.range n).map fun j => x j * 2 ^ offW w j).sum < 2 ^ offW w n
  | 0 => by simp [offW]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, offW, Nat.add_comm (offW w n), pow_add]
    exact red_lt (sum_lt hx n) (hx n)
theorem sum_piece {w x : Nat → Nat} (hx : ∀ j, x j < 2 ^ w j) {j : Nat} : ∀ n, j < n → ((List.range n).map fun j => x j * 2 ^ offW w j).sum / 2 ^ offW w j % 2 ^ w j = x j
  | n + 1, hj => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · have hle : ∀ m, j + 1 ≤ m → offW w j + w j ≤ offW w m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact ih.trans (Nat.le_add_right _ _)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle n h)
      rw [hd, show x n * 2 ^ (offW w j + w j + d) = 2 ^ offW w j * (2 ^ w j * (x n * 2 ^ d)) by ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact sum_piece hx n h
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (sum_lt hx j), Nat.zero_add, Nat.mod_eq_of_lt (hx j)]

theorem piece_lt (p : HTPos) (L : List Node) (j : Nat) :
    (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j < 2 ^ slotWidth p j :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stream_toNat (p : HTPos) (L : List Node) : (streamOf p L).toNat = ((List.range N_MERKLE).map fun j =>
    (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j * 2 ^ offW (slotWidth p) j).sum ∧
    (streamOf p L).toNat < 2 ^ slotOff p N_MERKLE := by
  have e : ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j * 2 ^ slotOff p j) = (List.range N_MERKLE).map fun j =>
      (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j * 2 ^ offW (slotWidth p) j :=
    List.map_congr_left fun j hj => by rw [slotOff_eq p j (List.mem_range.1 hj).le]; rfl
  have hlt := sum_lt (w := slotWidth p) (piece_lt p L) N_MERKLE
  have hle : slotOff p N_MERKLE ≤ STREAM_BITS := (slotOff_end p).le
  rw [show offW (slotWidth p) N_MERKLE = slotOff p N_MERKLE from (slotOff_eq p _ le_rfl).symm] at hlt
  have hs : (streamOf p L).toNat = _ := (BitVec.toNat_ofNat _ _).trans (by rw [e, Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hle))])
  exact ⟨hs, hs ▸ hlt⟩

/-- A matching residue suffices to restore the complete path node on any route. -/
theorem sibAt_fwd {p : HTPos} {sg : ParsedSig} {L : List Node}
    (h1 : sg.hi = fun j => highOf p L j.val) (h2 : sg.stream = streamOf p L)
    {j : Nat} (hj : j < N_MERKLE) (cur : Node)
    (ha : cur.toNat % slotMod p j = (L.getD j 0).toNat % slotMod p j) :
    sibAt p sg j cur = L.getD j 0 := by
  have e : (sg.stream.extractLsb' (slotOff p j) (slotWidth p j)).toNat =
      (L.getD j 0).toNat / slotMod p j % 2 ^ slotWidth p j := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L).1,
      slotOff_eq p j hj.le]
    exact sum_piece (w := slotWidth p) (piece_lt p L) N_MERKLE hj
  obtain ⟨hk,he⟩ := slot_index (p := p) hj
  unfold sibAt
  dsimp only
  rw [e, dif_pos hk, h1]
  dsimp only [highOf]
  rw [he, ha, Nat.div_add_mod', Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]

end ShrincsGolfCandidate.S2769.Bind2
