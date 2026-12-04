import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualCollision
import ShrincsGolfCandidate.BigRung.Sec.LabelsProofsNodes

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf Spec Sites BlindRates Extract Extract.SpecBridge LabelsProofs AssemblyVirtual

set_option backward.isDefEq.respectTransparency false

private theorem childrenFit {width height : ℕ} (address : BitVec width)
    (fits : SubtreeFits width (height + 1) address.toNat) :
    (2 * address).toNat = 2 * address.toNat ∧
    (2 * address + 1).toNat = 2 * address.toNat + 1 ∧
    SubtreeFits width height (2 * address).toNat ∧ SubtreeFits width height (2 * address + 1).toNat := by
  have rightFit : (2 * address.toNat + 1 + 1) * 2 ^ height ≤ 2 ^ width := calc
    _ = (address.toNat + 1) * 2 ^ (height + 1) := by rw [pow_succ]; ring
    _ ≤ _ := fits
  have leftFit := (Nat.mul_le_mul_right (2 ^ height) (Nat.le_succ (2 * address.toNat + 1))).trans rightFit
  have bound := (Nat.le_mul_of_pos_right (2 * address.toNat + 1 + 1) (pow_pos (by decide : 0 < 2) height)).trans rightFit
  have leftBits : BitVec.ofNat width (2 * address.toNat) = 2 * address := by rw [BitVec.ofNat_mul, ofNat_addr]; rfl
  have rightBits : BitVec.ofNat width (2 * address.toNat + 1) = 2 * address + 1 := by rw [BitVec.ofNat_add, leftBits]; rfl
  have leftNat : (2 * address).toNat = 2 * address.toNat := by
    rw [← leftBits, toNat_ofNat_of_lt (by omega)]
  have rightNat : (2 * address + 1).toNat = 2 * address.toNat + 1 := by
    rw [← rightBits, toNat_ofNat_of_lt (by omega)]
  exact ⟨leftNat, rightNat, by rwa [SubtreeFits, leftNat], by rwa [SubtreeFits, rightNat]⟩

/-- An in-range forest node second preimage collides with the 128-bit label at the parsed site. -/
theorem fnodeCollision (hash : Hash) (sk : SecretKey) {idx level position : ℕ} {left right : BitVec 128}
    (hr : FRange (.fnode idx level position left right))
    (he : (FS hash sk).SecondPreimage (.fnode idx level position left right)) :
    SiteCollision hash sk (.fnode idx level position left right) := by
  obtain ⟨childLevel, hlevel, mismatch, output⟩ := he
  change level = childLevel + 1 at hlevel
  subst level
  obtain ⟨encoded, idxBound, _, levelBound, posBound⟩ := frame_fnode hr
  let index := BitVec.ofNat 40 idx
  let address := BitVec.ofNat 12 position
  let height : Fin FOREST_HEIGHT := ⟨childLevel, levelBound⟩
  have heightNat : height.val = childLevel := rfl
  have indexNat : index.toNat = idx := index40 idxBound
  have addressNat : address.toNat = position := toNat_ofNat_of_lt <| calc
    position < _ := posBound
    _ ≤ FOREST_TREES * 2 ^ FOREST_HEIGHT :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ ≤ 2 ^ 12 := by decide
  have fits : SubtreeFits 12 (childLevel + 1) address.toNat := by
    rw [SubtreeFits, addressNat]
    exact (Nat.mul_le_mul_right _ posBound).trans (by
      rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel levelBound]; decide)
  obtain ⟨leftNat, rightNat, leftFit, rightFit⟩ := childrenFit address fits
  refine ⟨.fnode index height address, ?_, ?_, ?_⟩
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_fnode]; exact addrFnode_eq_some.mpr ⟨index, height, address, left, right, rfl, rfl⟩
  · intro same
    rw [encoded] at same
    change fnodeQuery _ _ _ left right = (Site.fnode index height address).wire _ at same
    have vals := (fnodeQuery_injective same).2.2.2
    apply mismatch
    refine ⟨vals.1.trans ?_, vals.2.trans ?_⟩
    · simpa only [Fin.val_castSucc, leftNat, indexNat, addressNat, heightNat, Scheme.fnodeH] using
        fnodeAt_eq hash sk index height.castSucc (2 * address) leftFit
    · simpa only [Fin.val_castSucc, rightNat, indexNat, addressNat, heightNat, Scheme.fnodeH] using
        fnodeAt_eq hash sk index height.castSucc (2 * address + 1) rightFit
  · change T128 (hash _) = T128 (labelTable hash sk (.fnode index height address))
    apply output.trans
    symm
    simpa only [Site.fnodeAt_succ, Fin.val_succ, indexNat, addressNat, heightNat, Scheme.fnodeH] using
      fnodeAt_eq hash sk index height.succ address fits

/-- An in-range layer node second preimage collides with the 128-bit label at the parsed site. -/
theorem onodeCollision (hash : Hash) (sk : SecretKey) {layerIndex level position : ℕ} {left right : BitVec 128}
    (hr : FRange (.onode layerIndex level position left right))
    (he : (FS hash sk).SecondPreimage (.onode layerIndex level position left right)) :
    SiteCollision hash sk (.onode layerIndex level position left right) := by
  obtain ⟨childLevel, hlevel, mismatch, output⟩ := he
  change level = childLevel + 1 at hlevel
  subst level
  obtain ⟨layerBound, encoded, _, levelBound, posBound⟩ := frame_onode hr
  let tree : Fin LAYERS := ⟨layerIndex, layerBound⟩
  let address := BitVec.ofNat 40 position
  let height : Fin (layer tree).height := ⟨childLevel, levelBound⟩
  have treeNat : tree.val = layerIndex := rfl
  have heightNat : height.val = childLevel := rfl
  have addressNat : address.toNat = position := index40 posBound
  have fits : SubtreeFits 40 (childLevel + 1) address.toNat := by
    have bound := hr.1.2.2.2
    rw [frozen_shape_off] at bound
    have maxHeight : (layer tree).height ≤ 10 := (Spec.layer_chains_le tree).2
    have levelFits : childLevel + 1 ≤ 40 := levelBound.trans (maxHeight.trans (by decide))
    have addressBound : position < 2 ^ (40 - (childLevel + 1)) :=
      bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [SubtreeFits, addressNat]
    exact (Nat.mul_le_mul_right _ addressBound).trans (by rw [← pow_add, Nat.sub_add_cancel levelFits])
  obtain ⟨leftNat, rightNat, leftFit, rightFit⟩ := childrenFit address fits
  refine ⟨.onode tree height address, ?_, ?_, ?_⟩
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_onode]; exact addrOnode_eq_some.mpr ⟨tree, height, address, left, right, rfl, rfl⟩
  · intro same
    rw [encoded] at same
    change onodeQuery _ _ _ left right = (Site.onode tree height address).wire _ at same
    have vals := (onodeQuery_injective same).2.2.2
    apply mismatch
    refine ⟨vals.1.trans ?_, vals.2.trans ?_⟩
    · simpa only [Fin.val_castSucc, leftNat, treeNat, addressNat, heightNat, Scheme.onodeH] using
        onodeAt_eq hash sk tree height.castSucc (2 * address) leftFit
    · simpa only [Fin.val_castSucc, rightNat, treeNat, addressNat, heightNat, Scheme.onodeH] using
        onodeAt_eq hash sk tree height.castSucc (2 * address + 1) rightFit
  · change T128 (hash _) = T128 (labelTable hash sk (.onode tree height address))
    apply output.trans
    symm
    simpa only [Site.onodeAt_succ, Fin.val_succ, treeNat, addressNat, heightNat, Scheme.onodeH] using
      onodeAt_eq hash sk tree height.succ address fits

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.fnodeCollision
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.onodeCollision
