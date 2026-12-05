import ShrincsGolfCandidate.V3.CounterWire

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

theorem raw_expand (c : Groups) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i = groupSize i * index c i + j i % groupSize i := by
  have hfts : c.fts.toNat < 8388608 := c.fts.isLt
  have hht0 : c.ht0.toNat < 2097152 := c.ht0.isLt
  have hlo1 : c.lo1.toNat < 262144 := c.lo1.isLt
  have hlo2 : c.lo2.toNat < 1048576 := c.lo2.isLt
  have hlo3 : c.lo3.toNat < 131072 := c.lo3.isLt
  have hrank : c.rank.toNat < 512 := c.rank.isLt
  fin_cases i
  · change (3 * c.fts.toNat + j 0 % 3) % 33554432 = 3 * c.fts.toNat + j 0 % 3
    apply Nat.mod_eq_of_lt
    omega
  · change (3 * c.ht0.toNat + j 1 % 3) % 8388608 = 3 * c.ht0.toNat + j 1 % 3
    apply Nat.mod_eq_of_lt
    omega
  · change (2 * (c.lo1.toNat + 262144 * (c.rank.toNat % 13)) + j 2 % 2) % 8388608 = 2 * (c.lo1.toNat + 262144 * (c.rank.toNat % 13)) + j 2 % 2
    apply Nat.mod_eq_of_lt
    omega
  · change (2 * (c.lo2.toNat + 1048576 * (c.rank.toNat / 13 % 3)) + j 3 % 2) % 8388608 = 2 * (c.lo2.toNat + 1048576 * (c.rank.toNat / 13 % 3)) + j 3 % 2
    apply Nat.mod_eq_of_lt
    omega
  · change (2 * (c.lo3.toNat + 131072 * (c.rank.toNat / 39)) + j 4 % 2) % 4194304 = 2 * (c.lo3.toNat + 131072 * (c.rank.toNat / 39)) + j 4 % 2
    apply Nat.mod_eq_of_lt
    omega

theorem quotient_expand (c : Groups) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i / groupSize i = index c i := by
  rw [raw_expand]
  have pos : 0 < groupSize i := by fin_cases i <;> decide
  rw [Nat.mul_add_div pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.add_zero]

theorem compress_expand (c : Groups) (j : Fin 5 → Nat) :
    compress (expand c j) = c := by
  have hfts : c.fts.toNat < 8388608 := c.fts.isLt
  have hht0 : c.ht0.toNat < 2097152 := c.ht0.isLt
  have hlo1 : c.lo1.toNat < 262144 := c.lo1.isLt
  have hlo2 : c.lo2.toNat < 1048576 := c.lo2.isLt
  have hlo3 : c.lo3.toNat < 131072 := c.lo3.isLt
  have hrank : c.rank.toNat < 512 := c.rank.isLt
  have q0 : (expand c j).fts.toNat / 3 = c.fts.toNat := quotient_expand c j 0
  have q1 : (expand c j).ht0.toNat / 3 = c.ht0.toNat := quotient_expand c j 1
  have q2 : (expand c j).ht1.toNat / 2 = (c.lo1.toNat + 262144 * (c.rank.toNat % 13)) := quotient_expand c j 2
  have q3 : (expand c j).ht2.toNat / 2 = (c.lo2.toNat + 1048576 * (c.rank.toNat / 13 % 3)) := quotient_expand c j 3
  have q4 : (expand c j).ht3.toNat / 2 = (c.lo3.toNat + 131072 * (c.rank.toNat / 39)) := quotient_expand c j 4
  apply Groups.ext <;> apply BitVec.eq_of_toNat_eq
  · change ((expand c j).fts.toNat / 3) % 8388608 = c.fts.toNat
    rw [q0]
    omega
  · change ((expand c j).ht0.toNat / 3) % 2097152 = c.ht0.toNat
    rw [q1]
    omega
  · change ((expand c j).ht1.toNat / 2) % 262144 = c.lo1.toNat
    rw [q2]
    omega
  · change ((expand c j).ht2.toNat / 2) % 1048576 = c.lo2.toNat
    rw [q3]
    omega
  · change ((expand c j).ht3.toNat / 2) % 131072 = c.lo3.toNat
    rw [q4]
    omega
  · change (((expand c j).ht1.toNat / 2 / 262144) + 13 *
        (((expand c j).ht2.toNat / 2 / 1048576) + 3 * ((expand c j).ht3.toNat / 2 / 131072))) % 512 = c.rank.toNat
    rw [q2, q3, q4]
    simp only [Nat.add_mul_div_left _ _ (by decide : 0 < 262144),
      Nat.add_mul_div_left _ _ (by decide : 0 < 1048576),
      Nat.add_mul_div_left _ _ (by decide : 0 < 131072),
      Nat.div_eq_of_lt hlo1, Nat.div_eq_of_lt hlo2, Nat.div_eq_of_lt hlo3, Nat.zero_add]
    have h := Nat.div_add_mod (c.rank.toNat / 13) 3
    rw [Nat.div_div_eq_div_mul] at h
    change 3 * (c.rank.toNat / 39) + c.rank.toNat / 13 % 3 = c.rank.toNat / 13 at h
    have d := Nat.div_add_mod c.rank.toNat 13
    omega

private theorem mixed_digits (a b c : Nat) (ha : a < 13) (hb : b < 3) (hc : c < 13) :
    let r := a + 13 * (b + 3 * c)
    r < 512 ∧ r % 13 = a ∧ r / 13 % 3 = b ∧ r / 39 = c := by
  dsimp
  omega

theorem index_compress (c : Raw)
    (bound : ∀ i, raw c i < groupSize i * capGroups i) (i : Fin 5) :
    index (compress c) i = raw c i / groupSize i := by
  have h0 : c.fts.toNat < 25165824 := bound 0
  have h1 : c.ht0.toNat < 6291456 := bound 1
  have h2 : c.ht1.toNat < 6815744 := bound 2
  have h3 : c.ht2.toNat < 6291456 := bound 3
  have h4 : c.ht3.toNat < 3407872 := bound 4
  let a := c.ht1.toNat / 2 / 262144
  let b := c.ht2.toNat / 2 / 1048576
  let d := c.ht3.toNat / 2 / 131072
  let r := a + 13 * (b + 3 * d)
  obtain ⟨hr, h1d, h2d, h3d⟩ := mixed_digits a b d (by dsimp [a]; omega)
    (by dsimp [b]; omega) (by dsimp [d]; omega)
  have reduced : r % 512 = r := Nat.mod_eq_of_lt hr
  fin_cases i
  · change (c.fts.toNat / 3) % 8388608 = c.fts.toNat / 3
    omega
  · change (c.ht0.toNat / 3) % 2097152 = c.ht0.toNat / 3
    omega
  · change (c.ht1.toNat / 2) % 262144 + 262144 * (r % 512 % 13) = c.ht1.toNat / 2
    rw [reduced, h1d]
    dsimp [a]
    omega
  · change (c.ht2.toNat / 2) % 1048576 + 1048576 * (r % 512 / 13 % 3) = c.ht2.toNat / 2
    rw [reduced, h2d]
    dsimp [b]
    omega
  · change (c.ht3.toNat / 2) % 131072 + 131072 * (r % 512 / 39) = c.ht3.toNat / 2
    rw [reduced, h3d]
    dsimp [d]
    omega

theorem expand_compress (c : Raw) (bound : ∀ i, raw c i < groupSize i * capGroups i) :
    expand (compress c) (fun i => raw c i % groupSize i) = c := by
  have eq (i : Fin 5) : raw (expand (compress c) (fun i => raw c i % groupSize i)) i = raw c i := by
    rw [raw_expand, index_compress c bound, Nat.mod_mod]
    exact Nat.div_add_mod _ _
  apply Raw.ext <;> apply BitVec.eq_of_toNat_eq
  · exact eq 0
  · exact eq 1
  · exact eq 2
  · exact eq 3
  · exact eq 4

theorem pack_unpack (w : Bytes 2943) (j : Fin 5 → Nat) : pack (unpack w j) = w := by
  simp only [pack, unpack, read_writeLong, compress_expand, write_readShort]

theorem unpack_pack (w : Bytes 2944)
    (bound : ∀ i, raw (readLong w).2 i < groupSize i * capGroups i) :
    unpack (pack w) (fun i => raw (readLong w).2 i % groupSize i) = w := by
  simp only [unpack, pack, read_writeShort, expand_compress _ bound, write_readLong]

end ShrincsGolfCandidate.V3.CounterWire
