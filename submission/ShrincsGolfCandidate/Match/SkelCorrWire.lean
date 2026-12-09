import ShrincsGolfCandidate.Match.SkelCorrTree

/-! # Path nodes come back from the stream (`SkelCorrWire.lean`): `sibAt_fwd`, `pad_fwd`, `topJoin_fwd`, `auth0_join` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bind2 (offW slotOff_eq slotOff_end slotBits_le)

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

theorem piece_lt (p : HTPos) (L : List Node) (j : Nat) : (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 < 2 ^ (120 - (slotBits p).getD j 0) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add, Nat.add_sub_cancel' (slotBits_le p j)]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stream_toNat (p : HTPos) (L : List Node) : (streamOf p L).toNat = ((List.range N_MERKLE).map fun j =>
    (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ offW (fun j => 120 - (slotBits p).getD j 0) j).sum ∧
    (streamOf p L).toNat < 2 ^ slotOff p N_MERKLE := by
  have e : ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j) = (List.range N_MERKLE).map fun j =>
      (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ offW (fun j => 120 - (slotBits p).getD j 0) j :=
    List.map_congr_left fun j hj => by rw [slotOff_eq p j (List.mem_range.1 hj).le]
  have hlt := sum_lt (piece_lt p L) N_MERKLE
  have hle : slotOff p N_MERKLE ≤ STREAM_BITS := (slotOff_end p).le
  rw [← slotOff_eq p _ le_rfl] at hlt
  have hs : (streamOf p L).toNat = _ := (BitVec.toNat_ofNat _ _).trans (by rw [e, Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hle))])
  exact ⟨hs, hs ▸ hlt⟩

theorem node_join {b : Nat} (hb : b ≤ 120) (x cur : Node) (ha : agree b cur x = true) :
    BitVec.ofNat 129 (x.toNat / 2 ^ 120 * 2 ^ 120 + x.toNat % 2 ^ 120 / 2 ^ b * 2 ^ b + cur.toNat % 2 ^ b) = x := by
  have e : cur.toNat % 2 ^ b = x.toNat % 2 ^ 120 % 2 ^ b := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]; exact beq_iff_eq.1 ha
  rw [e, Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A sent path node comes back.** -/
theorem sibAt_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} (h1 : sg.hi = fun j => (L.getD j.val 0).toNat / 2 ^ 120) (h2 : sg.stream = streamOf p L) {j : Nat}
    (hj : j < N_MERKLE) (cur : Node) (ha : agree ((slotBits p).getD j 0) cur (L.getD j 0) = true) : sibAt p sg j cur = L.getD j 0 := by
  have e : (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat = (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L).1, slotOff_eq p j hj.le]
    exact sum_piece (w := fun j => 120 - (slotBits p).getD j 0) (piece_lt p L) N_MERKLE hj
  unfold sibAt
  dsimp only
  rw [e, dif_pos hj, h1]
  exact node_join (slotBits_le p j) _ _ ha
theorem pad_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} (h2 : sg.stream = streamOf p L) : padOK p sg = true := by
  unfold padOK; rw [h2]; exact decide_eq_true (stream_toNat p L).2

/-! ### Carried nodes -/

theorem auth0_join (l : Nat) {x : Node} (hx : InMerkle x) : auth0Join l (auth0Strip l x).1 (auth0Strip l x).2 = some x := by
  unfold auth0Join auth0Strip
  dsimp only
  rw [Nat.div_add_mod', if_pos (show x.toNat < MERKLE_RADIX from hx), BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem authTop_join {x : Node} (hx : InMerkle x) :
    authTopJoin (authTopStrip x).1 (authTopStrip x).2 (x.toNat / 2 ^ mBit 3 1 / HMSG_T % K_TOP) = some (x.toNat / 2 ^ mBit 3 1) := by
  unfold authTopJoin authTopStrip
  dsimp only
  have e1 : K_TOP * (x.toNat / 2 ^ mBit 3 1 / (K_TOP * HMSG_T)) + x.toNat / 2 ^ mBit 3 1 / HMSG_T % K_TOP = x.toNat / 2 ^ mBit 3 1 / HMSG_T := by
    rw [Nat.mul_comm K_TOP HMSG_T, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  rw [e1, Nat.div_add_mod', if_pos ((Nat.div_mul_le_self _ _).trans_lt hx)]
theorem authTopJoin_mono {rem carry b1 b2 v : Nat} (hle : b1 ≤ b2) (h : authTopJoin rem carry b2 = some v) :
    ∃ v1, authTopJoin rem carry b1 = some v1 := by
  unfold authTopJoin at h ⊢
  dsimp only at h ⊢
  split_ifs at h with hv
  have hle' : ((K_TOP * rem + b1) * HMSG_T + carry) * 2 ^ mBit 3 1 ≤ ((K_TOP * rem + b2) * HMSG_T + carry) * 2 ^ mBit 3 1 :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left hle _)) _)
  rw [if_pos (lt_of_le_of_lt hle' hv)]
  exact ⟨_, rfl⟩
theorem authTop_join_zero {x : Node} (hx : InMerkle x) : ∃ v, authTopJoin (authTopStrip x).1 (authTopStrip x).2 0 = some v :=
  authTopJoin_mono (Nat.zero_le _) (authTop_join hx)
theorem topJoin_fwd {x cur : Node} (ha : agree (mBit 3 1) cur x = true) : topJoin (x.toNat / 2 ^ mBit 3 1) cur = x := by
  have e : cur.toNat % 2 ^ mBit 3 1 = x.toNat % 2 ^ mBit 3 1 := beq_iff_eq.1 ha
  unfold topJoin; rw [e, Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InMerkle x) : (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ 104 := by
  have h : ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := by decide +kernel
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))
theorem authTop_rem {x : Node} (hx : InMerkle x) : (authTopStrip x).1 < AUTH_TOP_HI * 2 ^ 80 := by
  have h : MERKLE_RADIX ≤ 2 ^ mBit 3 1 * (K_TOP * HMSG_T * (AUTH_TOP_HI * 2 ^ 80)) := by decide +kernel
  exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx h))

end ShrincsGolfCandidate.S2769.Corr
