import ShrincsGolfCandidate.V3.CounterWire

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

theorem raw_expand (c : Groups) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i = groupSize i * index c i + j i % groupSize i := by
  obtain ⟨h0,h1,h2,h3,hm⟩ := Compact2942.CounterGroups.expanded_widths c
  fin_cases i
  · change (7 * (Compact2942.CounterGroups.unpack c).message + j 0 % 7) % (2^25) = _
    apply Nat.mod_eq_of_lt
    omega
  · change (8 * (Compact2942.CounterGroups.unpack c).layer0 + j 1 % 8) % (2^23) = _
    apply Nat.mod_eq_of_lt
    omega
  · change (7 * (Compact2942.CounterGroups.unpack c).layer1 + j 2 % 7) % (2^23) = _
    apply Nat.mod_eq_of_lt
    omega
  · change (7 * (Compact2942.CounterGroups.unpack c).layer2 + j 3 % 7) % (2^23) = _
    apply Nat.mod_eq_of_lt
    omega
  · change (7 * (Compact2942.CounterGroups.unpack c).layer3 + j 4 % 7) % (2^22) = _
    apply Nat.mod_eq_of_lt
    omega

theorem quotient_expand (c : Groups) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i / groupSize i = index c i := by
  rw [raw_expand]
  have pos : 0 < groupSize i := by fin_cases i <;> decide
  rw [Nat.mul_add_div pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.add_zero]

theorem compress_expand (c : Groups) (j : Fin 5 → Nat) :
    compress (expand c j) = c := by
  have eq : rawGroups (expand c j) = Compact2942.CounterGroups.unpack c := by
    change Compact2942.CounterGroups.Groups.mk _ _ _ _ _ = _
    rw [show (expand c j).ht0.toNat / 8 = _ from quotient_expand c j 1,
      show (expand c j).ht1.toNat / 7 = _ from quotient_expand c j 2,
      show (expand c j).ht2.toNat / 7 = _ from quotient_expand c j 3,
      show (expand c j).ht3.toNat / 7 = _ from quotient_expand c j 4,
      show (expand c j).fts.toNat / 7 = _ from quotient_expand c j 0]
    rfl
  exact (congrArg Compact2942.CounterGroups.pack eq).trans (Compact2942.CounterGroups.pack_unpack c)

theorem index_compress (c : Raw)
    (bound : ∀ i, raw c i < groupSize i * capGroups i) (i : Fin 5) :
    index (compress c) i = raw c i / groupSize i := by
  have fits : Compact2942.CounterGroups.Fits (rawGroups c) :=
    ⟨Nat.div_lt_of_lt_mul (bound 1), Nat.div_lt_of_lt_mul (bound 2),
     Nat.div_lt_of_lt_mul (bound 3), Nat.div_lt_of_lt_mul (bound 4),
     Nat.div_lt_of_lt_mul (bound 0)⟩
  simp only [index, compress, Compact2942.CounterGroups.unpack_pack _ fits]
  fin_cases i <;> rfl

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
