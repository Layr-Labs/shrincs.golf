import ShrincsGolfCandidate.V3.CounterWire

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

theorem low_lt (c : Groups) (i : Fin 5) : lowDigit c i < 32768 := by
  fin_cases i
  · exact c.loF.isLt
  · exact c.lo0.isLt
  · exact c.lo1.isLt
  · exact c.lo2.isLt
  · exact c.lo3.isLt

theorem rank_digits (r : Nat) :
    mixedRank (highDigit r 0) (highDigit r 1) (highDigit r 2) (highDigit r 3) (highDigit r 4) = r := by
  have a := Nat.div_add_mod r 25
  have b := Nat.div_add_mod (r/25) 27
  have c := Nat.div_add_mod (r/25/27) 26
  have d := Nat.div_add_mod (r/25/27/26) 17
  change r%25 + 25*(r/25%27 + 27*(r/25/27%26 + 26*(r/25/27/26%17 + 17*(r/25/27/26/17)))) = r
  omega

private theorem digits_rank (f a b c d : Nat) (ha : a<25) (hb : b<27) (hc : c<26) (hd : d<17) :
    highDigit (mixedRank f a b c d) = ![f,a,b,c,d] := by
  let r := mixedRank f a b c d
  have q1 : r/25 = b+27*(c+26*(d+17*f)) := by
    change (a+25*_)/25 = _
    rw [Nat.add_mul_div_left _ _ (by decide : 0<25), Nat.div_eq_of_lt ha, Nat.zero_add]
  have q2 : r/25/27 = c+26*(d+17*f) := by
    rw [q1, Nat.add_mul_div_left _ _ (by decide : 0<27), Nat.div_eq_of_lt hb, Nat.zero_add]
  have q3 : r/25/27/26 = d+17*f := by
    rw [q2, Nat.add_mul_div_left _ _ (by decide : 0<26), Nat.div_eq_of_lt hc, Nat.zero_add]
  funext i; fin_cases i
  · change r/25/27/26/17 = f
    rw [q3, Nat.add_mul_div_left _ _ (by decide : 0<17), Nat.div_eq_of_lt hd, Nat.zero_add]
  · change (a+25*_ )%25 = a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · change r/25%27 = b
    rw [q1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · change r/25/27%26 = c
    rw [q2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · change r/25/27/26%17 = d
    rw [q3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

theorem raw_expand (c : Groups) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i = groupSize i * index c i + j i % groupSize i := by
  have hr : c.rank.toNat < 33554432 := c.rank.isLt
  have hl := low_lt c i
  fin_cases i
  · change (7*(c.loF.toNat + 32768*(c.rank.toNat/25/27/26/17)) + j 0%7) % 33554432 = 7*(c.loF.toNat + 32768*(c.rank.toNat/25/27/26/17)) + j 0%7
    change c.loF.toNat<32768 at hl
    apply Nat.mod_eq_of_lt
    omega
  · change (7*(c.lo0.toNat + 32768*(c.rank.toNat%25)) + j 1%7) % 8388608 = 7*(c.lo0.toNat + 32768*(c.rank.toNat%25)) + j 1%7
    change c.lo0.toNat<32768 at hl
    apply Nat.mod_eq_of_lt
    omega
  · change (7*(c.lo1.toNat + 32768*(c.rank.toNat/25%27)) + j 2%7) % 8388608 = 7*(c.lo1.toNat + 32768*(c.rank.toNat/25%27)) + j 2%7
    change c.lo1.toNat<32768 at hl
    apply Nat.mod_eq_of_lt
    omega
  · change (7*(c.lo2.toNat + 32768*(c.rank.toNat/25/27%26)) + j 3%7) % 8388608 = 7*(c.lo2.toNat + 32768*(c.rank.toNat/25/27%26)) + j 3%7
    change c.lo2.toNat<32768 at hl
    apply Nat.mod_eq_of_lt
    omega
  · change (7*(c.lo3.toNat + 32768*(c.rank.toNat/25/27/26%17)) + j 4%7) % 4194304 = 7*(c.lo3.toNat + 32768*(c.rank.toNat/25/27/26%17)) + j 4%7
    change c.lo3.toNat<32768 at hl
    apply Nat.mod_eq_of_lt
    omega

theorem quotient_expand (c : Groups) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i / 7 = index c i := by
  rw [raw_expand]
  change (7*index c i + j i%7)/7 = _
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0<7)), Nat.add_zero]

theorem compress_expand (c : Groups) (j : Fin 5 → Nat) : compress (expand c j) = c := by
  have lo (i : Fin 5) : (raw (expand c j) i /7)%32768 = lowDigit c i := by
    rw [quotient_expand, index, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt c i)]
  have hi (i : Fin 5) : raw (expand c j) i /7/32768 = highDigit c.rank.toNat i := by
    rw [quotient_expand, index, Nat.add_mul_div_left _ _ (by decide : 0<32768),
      Nat.div_eq_of_lt (low_lt c i), Nat.zero_add]
  apply Groups.ext <;> apply BitVec.eq_of_toNat_eq
  · exact lo 0
  · exact lo 1
  · exact lo 2
  · exact lo 3
  · exact lo 4

  · change (mixedRank (raw (expand c j) 0/7/32768) (raw (expand c j) 1/7/32768)
        (raw (expand c j) 2/7/32768) (raw (expand c j) 3/7/32768) (raw (expand c j) 4/7/32768)) % 33554432 = _
    rw [hi, hi, hi, hi, hi, rank_digits, Nat.mod_eq_of_lt c.rank.isLt]

theorem index_compress (c : Raw) (bound : ∀ i, raw c i < groupSize i * capGroups i) (i : Fin 5) :
    index (compress c) i = raw c i / groupSize i := by
  let h (i : Fin 5) := raw c i /7/32768
  let r := mixedRank (h 0) (h 1) (h 2) (h 3) (h 4)
  have h0 : h 0 < 94 := by
    have v := bound 0; change raw c 0 < 21561344 at v
    dsimp only [h]; omega
  have h1 : h 1 < 25 := by
    have v := bound 1; change raw c 1 < 5734400 at v
    dsimp only [h]; omega
  have h2 : h 2 < 27 := by
    have v := bound 2; change raw c 2 < 6193152 at v
    dsimp only [h]; omega
  have h3 : h 3 < 26 := by
    have v := bound 3; change raw c 3 < 5963776 at v
    dsimp only [h]; omega
  have h4 : h 4 < 17 := by
    have v := bound 4; change raw c 4 < 3899392 at v
    dsimp only [h]; omega

  have rr : r < 33554432 := by dsimp only [r, mixedRank]; omega
  have cr : (compress c).rank.toNat = r := Nat.mod_eq_of_lt rr
  have hi (v : Fin 5) : highDigit r v = h v := by
    have d := congrFun (digits_rank (h 0) (h 1) (h 2) (h 3) (h 4) h1 h2 h3 h4) v
    fin_cases v <;> exact d
  have lo (v : Fin 5) : lowDigit (compress c) v = raw c v/7%32768 := by fin_cases v <;> rfl
  rw [index, cr, hi, lo, Nat.add_comm]
  exact Nat.div_add_mod _ _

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

theorem pack_unpack (w : Bytes 2942) (j : Fin 5 → Nat) : pack (unpack w j) = w := by
  simp only [pack, unpack, read_writeLong, compress_expand, write_readShort]

theorem unpack_pack (w : Bytes 2944)
    (bound : ∀ i, raw (readLong w).2 i < groupSize i * capGroups i) :
    unpack (pack w) (fun i => raw (readLong w).2 i % groupSize i) = w := by
  simp only [unpack, pack, read_writeShort, expand_compress _ bound, write_readLong]

end ShrincsGolfCandidate.V3.CounterWire
