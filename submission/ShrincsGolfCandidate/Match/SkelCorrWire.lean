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

def streamW (p : HTPos) (j : Nat) : Nat :=
  if j < N_MERKLE then 120 - (slotBits p).getD j 0
  else if j = N_MERKLE then shallow 1 p.lf1.val
  else 2 * shallow 3 p.lf3.val

def streamX (p : HTPos) (L : List Node) (n1 n3 : Nat) (j : Nat) : Nat :=
  if j < N_MERKLE then (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0
  else if j = N_MERKLE then (if shallow 1 p.lf1.val = 1 then n1 / mNonce 1 else 0)
  else (if shallow 3 p.lf3.val = 1 then n3 / mNonce 3 else 0)

theorem streamW_off (p : HTPos) : ∀ j ≤ N_MERKLE, offW (streamW p) j = slotOff p j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [offW, streamW_off p j (by omega), slotOff_eq p (j + 1) hj, offW, ← slotOff_eq p j (by omega)]
    simp only [streamW, if_pos (show j < N_MERKLE by omega)]

theorem streamW_off1 (p : HTPos) : offW (streamW p) (N_MERKLE + 1) = slotOff p N_MERKLE + shallow 1 p.lf1.val := by
  rw [offW, streamW_off p N_MERKLE le_rfl]; simp [streamW]

theorem streamW_off2 (p : HTPos) : offW (streamW p) (N_MERKLE + 2) = slotOff p N_MERKLE + extraNonceBits p := by
  rw [offW, streamW_off1]; simp only [streamW, extraNonceBits, show ¬ (N_MERKLE + 1 < N_MERKLE) by decide,
    show ¬ (N_MERKLE + 1 = N_MERKLE) by decide, ite_false]; omega

theorem streamX_lt (p : HTPos) (L : List Node) {n1 n3 : Nat} (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3) (j : Nat) :
    streamX p L n1 n3 j < 2 ^ streamW p j := by
  unfold streamX streamW
  by_cases h1 : j < N_MERKLE
  · rw [if_pos h1, if_pos h1]; exact piece_lt p L j
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j = N_MERKLE
    · rw [if_pos h2, if_pos h2]
      by_cases hs1 : shallow 1 p.lf1.val = 1
      · rw [if_pos hs1, hs1]
        unfold nonLim at hn1; simp only [show (1 : Nat) < 4 by decide, HTPos.leafAt, hs1, and_self, ite_true] at hn1
        change n1 < 7 at hn1; change n1 / 6 < 2; omega
      · rw [if_neg hs1]; exact Nat.two_pow_pos _
    · rw [if_neg h2, if_neg h2]
      by_cases hs3 : shallow 3 p.lf3.val = 1
      · rw [if_pos hs3, hs3]
        unfold nonLim at hn3; simp only [show (3 : Nat) < 4 by decide, HTPos.leafAt, hs3, and_self, ite_true] at hn3
        change n3 < 12 at hn3; change n3 / 5 < 4; omega
      · rw [if_neg hs3]; exact Nat.two_pow_pos _

theorem stream_toNat (p : HTPos) (L : List Node) {n1 n3 : Nat} (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3) :
    (streamOf p L n1 n3).toNat = ((List.range (N_MERKLE + 2)).map fun j => streamX p L n1 n3 j * 2 ^ offW (streamW p) j).sum ∧
    (streamOf p L n1 n3).toNat < 2 ^ (slotOff p N_MERKLE + extraNonceBits p) := by
  have hsum : ((List.range (N_MERKLE + 2)).map fun j => streamX p L n1 n3 j * 2 ^ offW (streamW p) j).sum =
      ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j).sum +
      (if shallow 1 p.lf1.val = 1 then (n1 / mNonce 1) * 2 ^ slotOff p N_MERKLE else 0) +
      (if shallow 3 p.lf3.val = 1 then (n3 / mNonce 3) * 2 ^ (slotOff p N_MERKLE + shallow 1 p.lf1.val) else 0) := by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h0 : ((List.range N_MERKLE).map fun j => streamX p L n1 n3 j * 2 ^ offW (streamW p) j) =
        (List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j :=
      List.map_congr_left fun j hj => by
        have hj := List.mem_range.1 hj
        rw [streamW_off p j hj.le]; simp [streamX, hj]
    have h1 : streamX p L n1 n3 N_MERKLE * 2 ^ offW (streamW p) N_MERKLE =
        if shallow 1 p.lf1.val = 1 then (n1 / mNonce 1) * 2 ^ slotOff p N_MERKLE else 0 := by
      rw [streamW_off p N_MERKLE le_rfl]; simp only [streamX, lt_irrefl, ite_false, ite_true]; split_ifs <;> simp
    have h2 : streamX p L n1 n3 (N_MERKLE + 1) * 2 ^ offW (streamW p) (N_MERKLE + 1) =
        if shallow 3 p.lf3.val = 1 then (n3 / mNonce 3) * 2 ^ (slotOff p N_MERKLE + shallow 1 p.lf1.val) else 0 := by
      rw [streamW_off1]; simp only [streamX, show ¬ (N_MERKLE + 1 < N_MERKLE) by decide,
        show ¬ (N_MERKLE + 1 = N_MERKLE) by decide, ite_false]; split_ifs <;> simp
    rw [h0, h1, h2]
  have hlt := sum_lt (streamX_lt p L hn1 hn3) (N_MERKLE + 2)
  rw [streamW_off2] at hlt
  have hle : slotOff p N_MERKLE + extraNonceBits p ≤ STREAM_BITS := slotOff_end p
  have hs : (streamOf p L n1 n3).toNat = ((List.range (N_MERKLE + 2)).map fun j => streamX p L n1 n3 j * 2 ^ offW (streamW p) j).sum := by
    rw [streamOf, BitVec.toNat_ofNat, ← hsum, Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hle))]
  exact ⟨hs, hs ▸ hlt⟩

theorem node_join {b : Nat} (hb : b ≤ 120) (x cur : Node) (ha : agree b cur x = true) :
    BitVec.ofNat 129 (x.toNat / 2 ^ 120 * 2 ^ 120 + x.toNat % 2 ^ 120 / 2 ^ b * 2 ^ b + cur.toNat % 2 ^ b) = x := by
  have e : cur.toNat % 2 ^ b = x.toNat % 2 ^ 120 % 2 ^ b := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]; exact beq_iff_eq.1 ha
  rw [e, Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A sent path node comes back.** -/
theorem sibAt_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} {n1 n3 : Nat}
    (h1 : sg.hi = fun j => (L.getD j.val 0).toNat / 2 ^ 120) (h2 : sg.stream = streamOf p L n1 n3)
    (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3) {j : Nat}
    (hj : j < N_MERKLE) (cur : Node) (ha : agree ((slotBits p).getD j 0) cur (L.getD j 0) = true) : sibAt p sg j cur = L.getD j 0 := by
  have e : (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat = (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L hn1 hn3).1, ← streamW_off p j hj.le]
    have hsp := sum_piece (w := streamW p) (streamX_lt p L hn1 hn3) (N_MERKLE + 2) (by omega : j < N_MERKLE + 2)
    simpa [streamW, streamX, hj] using hsp
  unfold sibAt
  dsimp only
  rw [e, dif_pos hj, h1]
  exact node_join (slotBits_le p j) _ _ ha

theorem nonHi_fwd1 {p : HTPos} {sg : ParsedSig} {L : List Node} {n1 n3 : Nat}
    (h2 : sg.stream = streamOf p L n1 n3) (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3) :
    nonHi p sg 1 = if shallow 1 p.lf1.val = 1 then n1 / mNonce 1 else 0 := by
  unfold nonHi
  by_cases hs1 : shallow 1 p.lf1.val = 1
  · rw [if_pos ⟨rfl, hs1⟩, if_pos hs1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L hn1 hn3).1, ← streamW_off p N_MERKLE le_rfl]
    have hsp := sum_piece (w := streamW p) (streamX_lt p L hn1 hn3) (N_MERKLE + 2) (by omega : N_MERKLE < N_MERKLE + 2)
    simpa [streamW, streamX, hs1] using hsp
  · rw [if_neg (fun h => hs1 h.2), if_neg (by omega), if_neg hs1]

theorem nonHi_fwd3 {p : HTPos} {sg : ParsedSig} {L : List Node} {n1 n3 : Nat}
    (h2 : sg.stream = streamOf p L n1 n3) (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3) :
    nonHi p sg 3 = if shallow 3 p.lf3.val = 1 then n3 / mNonce 3 else 0 := by
  unfold nonHi
  by_cases hs3 : shallow 3 p.lf3.val = 1
  · rw [if_neg (by omega), if_pos ⟨rfl, hs3⟩, if_pos hs3, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L hn1 hn3).1, ← streamW_off1 p]
    have hsp := sum_piece (w := streamW p) (streamX_lt p L hn1 hn3) (N_MERKLE + 2) (by omega : N_MERKLE + 1 < N_MERKLE + 2)
    simpa [streamW, streamX, hs3] using hsp
  · rw [if_neg (by omega), if_neg (fun h => hs3 h.2), if_neg hs3]

theorem nonFull_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} {n1 n3 nl : Nat} {l : Nat} (hl : l < 4)
    (h2 : sg.stream = streamOf p L n1 n3) (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3) (hnl : nl < nonLim p l)
    (hlo : sg.non l = nl % mNonce l) (he1 : l = 1 → nl = n1) (he3 : l = 3 → nl = n3) :
    nonFull p sg l = nl := by
  unfold nonFull
  rw [hlo]
  interval_cases l
  · have hhi : nonHi p sg 0 = 0 := by unfold nonHi; rw [if_neg (by omega), if_neg (by omega)]
    have hlim : nonLim p 0 = mNonce 0 := by unfold nonLim; split_ifs <;> decide
    rw [hlim] at hnl; rw [hhi, Nat.mod_eq_of_lt hnl]; omega
  · rw [he1 rfl, nonHi_fwd1 h2 hn1 hn3]
    by_cases hs1 : shallow 1 p.lf1.val = 1
    · rw [if_pos hs1, Nat.mod_add_div]
    · rw [if_neg hs1, Nat.mul_zero, Nat.add_zero]
      have hlim : nonLim p 1 = mNonce 1 := by unfold nonLim; rw [if_neg (by simp [HTPos.leafAt, hs1])]
      rw [hlim] at hn1; exact Nat.mod_eq_of_lt hn1
  · have hhi : nonHi p sg 2 = 0 := by unfold nonHi; rw [if_neg (by omega), if_neg (by omega)]
    have hlim : nonLim p 2 = mNonce 2 := by unfold nonLim; split_ifs <;> decide
    rw [hlim] at hnl; rw [hhi, Nat.mod_eq_of_lt hnl]; omega
  · rw [he3 rfl, nonHi_fwd3 h2 hn1 hn3]
    by_cases hs3 : shallow 3 p.lf3.val = 1
    · rw [if_pos hs3, Nat.mod_add_div]
    · rw [if_neg hs3, Nat.mul_zero, Nat.add_zero]
      have hlim : nonLim p 3 = mNonce 3 := by unfold nonLim; rw [if_neg (by simp [HTPos.leafAt, hs3])]
      rw [hlim] at hn3; exact Nat.mod_eq_of_lt hn3

theorem pad_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} {n1 n3 : Nat}
    (h2 : sg.stream = streamOf p L n1 n3) (hn1 : n1 < nonLim p 1) (hn3 : n3 < nonLim p 3)
    (hlo1 : sg.non 1 = n1 % mNonce 1) (hlo3 : sg.non 3 = n3 % mNonce 3) : padOK p sg = true := by
  unfold padOK
  refine decide_eq_true ⟨?_, ?_, ?_⟩
  · rw [h2]; exact (stream_toNat p L hn1 hn3).2
  · rw [nonFull_fwd (by decide) h2 hn1 hn3 hn1 hlo1 (fun _ => rfl) (by omega)]; exact hn1
  · rw [nonFull_fwd (by decide) h2 hn1 hn3 hn3 hlo3 (by omega) (fun _ => rfl)]; exact hn3

/-! ### Carried nodes -/

theorem auth0_join (l : Nat) {x : Node} (hx : InMerkle x) : auth0Join l (auth0Strip l x).1 (auth0Strip l x).2 = some x := by
  unfold auth0Join auth0Strip
  dsimp only
  rw [Nat.div_add_mod', if_pos (show x.toNat < MERKLE_RADIX from hx), BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem authTop_join {x : Node} (hx : InMerkle x) : authTopJoin (authTopStrip x).1 (authTopStrip x).2 = some (x.toNat / 2 ^ mBit 3 1) := by
  unfold authTopJoin authTopStrip
  dsimp only
  rw [Nat.div_add_mod', if_pos ((Nat.div_mul_le_self _ _).trans_lt hx)]
theorem topJoin_fwd {x cur : Node} (ha : agree (mBit 3 1) cur x = true) : topJoin (x.toNat / 2 ^ mBit 3 1) cur = x := by
  have e : cur.toNat % 2 ^ mBit 3 1 = x.toNat % 2 ^ mBit 3 1 := beq_iff_eq.1 ha
  unfold topJoin; rw [e, Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InMerkle x) : (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ 104 := by
  have h : ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := by decide +kernel
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))
theorem authTop_rem {x : Node} (hx : InMerkle x) : (authTopStrip x).1 < AUTH_TOP_HI * 2 ^ 80 := by
  have h : MERKLE_RADIX ≤ 2 ^ mBit 3 1 * (HMSG_T * (AUTH_TOP_HI * 2 ^ 80)) := by decide +kernel
  exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx h))

end ShrincsGolfCandidate.S2769.Corr
