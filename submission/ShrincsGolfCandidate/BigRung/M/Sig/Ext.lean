import ShrincsGolfCandidate.BigRung.Spec.Bridge

namespace ShrincsGolfCandidate.BigRung.M.Sig

open Spec (SigFlat FOREST_TREES CHILD_VALUES FOREST_HEIGHT LAYERS layer)

private theorem bit_of_field {n pos width j : ℕ} {a b : BitVec n}
    (he : Spec.bitField a pos width = Spec.bitField b pos width) (hj : j < width) :
    a.getLsbD (pos + j) = b.getLsbD (pos + j) := by
  have hit := congrArg (fun v : ℕ => v.testBit j) he
  simpa only [Spec.bitField, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and] using hit

private theorem mem_coe_range {n k : ℕ} (h : k ∈ (List.finRange n).flatMap (fun x => [x.val])) : k < n := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_singleton] at h
  obtain ⟨x, rfl⟩ := h; exact x.isLt

theorem partsOf_injective : Function.Injective Spec.partsOf := by
  intro a b equalParts
  simp only [Spec.partsOf, Spec.SigParts.mk.injEq, List.ofFn_inj] at equalParts
  obtain ⟨rand, digest, ctrs, trees, layers⟩ := equalParts
  have fval (t : Fin FOREST_TREES) (u : Fin CHILD_VALUES) : Spec.forestValue a t u = Spec.forestValue b t u :=
    congrFun (List.ofFn_injective (congrArg Prod.fst (congrFun trees t))) u
  have fpath (t : Fin FOREST_TREES) (e : Fin FOREST_HEIGHT) : Spec.forestPath a t e = Spec.forestPath b t e :=
    congrFun (List.ofFn_injective (congrArg Prod.snd (congrFun trees t))) e
  have lval (i : Fin LAYERS) (c : Fin (layer i).chains) : Spec.layerValue a i c = Spec.layerValue b i c :=
    congrFun (List.ofFn_injective (congrArg Prod.fst (congrFun layers i))) c
  have lpath (i : Fin LAYERS) (e : Fin (layer i).height) : Spec.layerPath a i e = Spec.layerPath b i e :=
    congrFun (List.ofFn_injective (congrArg Prod.snd (congrFun layers i))) e
  have slot (k : ℕ) (hk : k < Spec.SLOTS) : Spec.getSlot a k = Spec.getSlot b k := by
    have covered := List.mem_range.mpr hk
    rw [← Spec.slots_cover, Spec.allSlots] at covered
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_range, or_assoc] at covered
    rcases covered with rfl | ⟨t, ht, ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩⟩ | ⟨i, ⟨c, hc, rfl⟩ | ⟨e, he, rfl⟩⟩
    · exact rand
    · simpa only [Spec.forestValue, Spec.lo_mk129] using congrArg Spec.lo (fval ⟨t, mem_coe_range ht⟩ ⟨u, hu⟩)
    · exact fpath ⟨t, mem_coe_range ht⟩ ⟨e, he⟩
    · simpa only [Spec.layerValue, Spec.lo_mk129] using congrArg Spec.lo (lval i ⟨c, hc⟩)
    · exact lpath i ⟨e, he⟩
  have slots : a.slots = b.slots := by
    funext k; simpa only [Spec.getSlot, k.isLt, dif_pos] using slot k k.isLt
  apply congrArg₂ SigFlat.mk slots
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have covered := List.mem_range.mpr hk
  rw [← Spec.tailBits_cover, Spec.allTailBits] at covered
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_range, or_assoc] at covered
  rcases covered with hd | ⟨i, j, hj, rfl⟩ | ⟨t, ht, u, hu, rfl⟩ | ⟨i, c, hc, rfl⟩
  · simpa only [Nat.zero_add] using bit_of_field digest hd
  · exact bit_of_field (congrFun ctrs i) hj
  · simpa only [Spec.forestValue, Spec.xbit_mk129] using congrArg Spec.xbit (fval ⟨t, mem_coe_range ht⟩ ⟨u, hu⟩)
  · simpa only [Spec.layerValue, Spec.xbit_mk129] using congrArg Spec.xbit (lval i ⟨c, hc⟩)

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.partsOf_injective
