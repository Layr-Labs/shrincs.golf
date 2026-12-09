import ShrincsGolfCandidate.Match.CodeWFireSt

/-! # Firewall: rounds 2 to 12 (`CodeWFireY.lean`, copy of `S2795/FireY.lean`)

Sibling `B` of round `m` is known but not opened. Signatures below its children have leaf `B` in round `m`, so they have no part in the
rest of the coverage, and their last two owner symbols can be shifted. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

variable {ι : Type*} {j : Nat} {t : Choice}

theorem mk_gen {U R e : Nat} (he : e < 512) (h : 3 ≤ R) (h' : R ≤ 14) : (∀ r, r + 3 ≤ R → owner U (mk R e) r = 0) ∧
    owner U (mk R e) (R - 2) = (if R = 3 then e / 128 else e / 64) ∧ owner U (mk R e) (R - 1) = e / 8 ∧ owner U (mk R e) R = e := by
  rcases Nat.eq_or_lt_of_le h with rfl | h3
  · have := mk_three (U := U) he
    exact ⟨fun r hr => by obtain rfl : r = 0 := by omega
                          exact this.1, by simpa using this.2.1, this.2.2.1, this.2.2.2⟩
  · rw [if_neg (by omega)]; exact mk_hi he h3 h'

theorem mk_leaf0 (R e r : Nat) (hr : r < 15) (h : R ≤ r ∨ r + 3 < R) : (mk R e).leaf r = 0 := by
  rw [mk_leaf _ _ _ hr, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_mod]

theorem owner_same {s c : Choice} {r : Nat} (hr : r ≤ 15) (h : owner (2 ^ j) s r = 0) : owner (2 ^ j) (act s c) r = owner (2 ^ j) c r := by
  rw [owner_act s c r hr, h, Nat.zero_xor]
theorem leaf_same {s c : Choice} {r : Nat} (h : s.leaf r = 0) : (act s c).leaf r = c.leaf r := by rw [leaf_act, h, Nat.zero_xor]

/-- Relevant owners for sibling `B` of round `m`. -/
def RelY (m B r o : Nat) : Prop :=
  (r = m → 0 < o ∧ o < 8) ∧ (r = m + 1 → o < 8 ∧ o ≠ B) ∧ (r = m + 2 → o < 64 ∧ o / 8 ≠ B) ∧ (r = m + 3 → o / 64 ≠ B)

theorem meets_top (c : Choice) (h : t.leaf 1 = 0) (d : Nat) (h1 : 8 ≤ c.leaf 1) : meets 1 d t c ↔ d = 0 := by
  have := leaf_lt c 1
  rw [roundL_lo (by omega)] at this
  unfold meets agr
  rw [h, roundL_lo (by omega)]
  rcases d with _ | d
  · have : 1 ≤ c.leaf 1 / 2 ^ 3 := by omega
    simp only [Nat.sub_zero, Nat.zero_div, Nat.zero_add, Nat.reduceSub, iff_true]
    exact ⟨by omega, .inl (by omega)⟩
  · simp only [Nat.zero_div, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false, not_and]
    intro h2
    exfalso
    have : 2 ^ (4 - (d + 1)) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    rcases Nat.div_eq_zero_iff.mp h2.symm with h3 | h3
    · exact absurd h3 (by positivity)
    · exact absurd (lt_of_lt_of_le h3 this) (by omega)

theorem kpY {m B e : Nat} (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) (hB : 0 < B ∧ B < 8) (he : e < 64) {c : Choice}
    (h1 : owner (2 ^ j) c (m + 1) % 8 = B) (h2 : owner (2 ^ j) c (m + 1) ≠ B) (h3 : 8 ≤ e → owner (2 ^ j) c (m + 1) % 64 = B) :
    Kp (2 ^ j) t no2 (RelY m B) c (act (mk (m + 1) e) c) := by
  obtain ⟨a0, a1, a2, a3⟩ := mk_gen (U := 2 ^ j) (R := m + 1) (e := e) (by omega) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := mk_late (U := 2 ^ j) (R := m + 1) (e := e) (by omega) a3
  have s0 := dig3 (2 ^ j) c (r := m) (by omega) (by omega)
  have s1 : owner (2 ^ j) c (m + 2) / 8 = owner (2 ^ j) c (m + 1) % 64 ∧ _ := dig3 (2 ^ j) c (r := m + 1) (by omega) (by omega)
  have lt := fun r (h : 0 < r) => owner_lt (2 ^ j) c h
  have z1 : owner (2 ^ j) (mk (m + 1) e) (m - 1) = 0 := by
    have : owner (2 ^ j) (mk (m + 1) e) (m - 1) = _ := a1
    rw [this]; split_ifs <;> omega
  have ow : ∀ r ≤ 14, r < m ∨ m + 4 ≤ r → owner (2 ^ j) (act (mk (m + 1) e) c) r = owner (2 ^ j) c r := fun r hr h => by
    refine owner_same (by omega) ?_
    rcases h with h | h
    · rcases Nat.lt_or_ge r (m - 1) with h' | h'
      · exact a0 r (by omega)
      · obtain rfl : r = m - 1 := by omega
        exact z1
    · have := b3 (r - (m + 4)) (by omega)
      rwa [show m + 1 + 3 + (r - (m + 4)) = r by omega] at this
  have z2 : e < 8 → owner (2 ^ j) (act (mk (m + 1) e) c) m = owner (2 ^ j) c m := fun h => by
    refine owner_same (by omega) ?_
    have : owner (2 ^ j) (mk (m + 1) e) m = _ := a2
    omega
  have lf : ∀ r ≤ 14, r < m - 1 ∨ m + 1 ≤ r → (act (mk (m + 1) e) c).leaf r = c.leaf r := fun r hr h => by
    refine leaf_same ?_
    rcases h with h | h
    · rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
      split_ifs with h5
      · have h6 := roundL_mid (r := r + 2) (by omega) (by omega)
        have : 3 ≤ roundL (r + 1) := by unfold roundL; split_ifs <;> omega
        have : 2 ^ 6 ≤ 2 ^ (roundL (r + 1) + roundL (r + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      · exact Nat.zero_mod _
    · exact mk_leaf0 _ _ _ (by omega) (by omega)
  have s2 : m + 2 < 14 → owner (2 ^ j) c (m + 3) / 8 = owner (2 ^ j) c (m + 2) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := m + 2) (by omega) h
  have l1 := lt (m + 1) (by omega)
  have l0 := lt m (by omega)
  -- round `m - 1`
  have key : owner (2 ^ j) c (m - 1) = 0 → 8 ≤ e → m = 2 ∧ c.leaf 1 = 8 := fun h h' => by
    have h3 := h3 h'
    rcases Nat.eq_or_lt_of_le hm with rfl | h4
    · have := dig4 (2 ^ j) c (r := 1) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this h h2 s0 h3
      refine ⟨rfl, ?_⟩
      omega
    · exfalso
      have := dig3 (2 ^ j) c (r := m - 1) (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      omega
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => ?_, lf 14 le_rfl (by omega), rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : r < m ∨ m + 4 ≤ r
    · rw [ow r hr' hx, ho]
    · have : r = m ∨ r = m + 1 ∨ r = m + 2 ∨ r = m + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · by_cases h8 : e < 8
        · rw [z2 h8, ho]
        · have := r1 rfl; have := h3 (by omega); omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; have := s2 (by omega); omega
  · by_cases hx : r < m ∨ m + 4 ≤ r
    · rw [ow r (by omega) hx]
      refine ⟨h0, ?_⟩
      by_cases hl : r < m - 1 ∨ m + 1 ≤ r
      · exact (meets_congr (lf r (by omega) hl) rfl d).mpr hme
      · obtain rfl : r = m - 1 := by omega
        by_cases h8 : e < 8
        · refine (meets_congr (leaf_same ?_) rfl d).mpr hme
          rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_pos (by omega), roundL_mid (r := m - 1 + 1) (by omega) (by omega),
            Nat.div_eq_of_lt (by omega), Nat.zero_mod]
        · obtain ⟨rfl, hl8⟩ := key h0 (by omega)
          have h9 : (act (mk (2 + 1) e) c).leaf 1 = e / 8 ^^^ 8 := by
            rw [leaf_act, hl8]; congr 1
            have : (mk 3 e).leaf 1 = e / 8 % 16 := mk_leaf 3 e 1 (by omega)
            rw [show 2 + 1 = 3 from rfl, this]; omega
          have h10 : 8 ≤ e / 8 ^^^ 8 := by
            have : ∀ y < 8, 8 ≤ y ^^^ 8 := by decide
            exact this _ (by omega)
          exact (meets_top _ (ht.leaf 1) d (by omega)).mpr ((meets_top _ (ht.leaf 1) d (by omega)).mp hme)
    · exfalso
      have : r = m ∨ r = m + 1 ∨ r = m + 2 ∨ r = m + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · have := s2 (by omega); omega
  · by_cases hx : 14 < m ∨ m + 4 ≤ 14
    · rw [ow 14 le_rfl hx, h0]
    · exfalso
      have : 14 = m + 2 ∨ 14 = m + 3 := by omega
      rcases this with h | h
      · rw [h] at h0; omega
      · have := s2 (by omega); rw [h] at h0; omega

end ShrincsGolfCandidate.CodeW.Fire
