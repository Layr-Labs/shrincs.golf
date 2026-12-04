import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualCollision
import ShrincsGolfCandidate.BigRung.Sec.LabelsProofsNodes

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf Spec Sites BlindRates Extract Extract.SpecBridge LabelsProofs

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem fgrpCollision (hash : Hash) (sk : SecretKey) {idx gc : ℕ} {group : Fin child.k}
    {ends : Fin child.s → BitVec 129} (hr : FRange (.fgrp idx gc group ends))
    (he : (FS hash sk).SecondPreimage (.fgrp idx gc group ends)) : SiteCollision hash sk (.fgrp idx gc group ends) := by
  obtain ⟨encoded, hi, hg⟩ := frame_fgrp hr
  let site := Site.fgrp (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) group
  refine ⟨site, ?_, ?_, ?_⟩
  · simp only [sites_addr, encoded, addr, classOf_fgrp]
    exact addrFgrp_eq_some.mpr ⟨_, _, group, ends, rfl, rfl⟩
  · intro eq; apply he.1
    change _ = site.wire (labelTable hash sk) at eq
    simp only [encoded, site, Site.wire, Site.input, Site.fend, fslot_eq, fval, index40 hi, child12 hg] at eq
    exact (fgrpQuery_injective eq).2.2.2
  · change _ = T129 (labelTable hash sk (.fgrp _ _ group))
    rw [labelsSlot.fgrp]; simp only [gval, index40 hi, child12 hg]; exact he.2

theorem fpkCollision (hash : Hash) (sk : SecretKey) {idx gc : ℕ} {ends : Fin child.k → BitVec 129}
    (hr : FRange (.fpk idx gc ends)) (he : (FS hash sk).SecondPreimage (.fpk idx gc ends)) :
    SiteCollision hash sk (.fpk idx gc ends) := by
  obtain ⟨encoded, hi, hg⟩ := frame_fpk hr
  let site := Site.fpk (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc)
  refine ⟨site, ?_, ?_, ?_⟩
  · simp only [sites_addr, encoded, addr, classOf_fpk]
    exact addrFpk_eq_some.mpr ⟨_, _, ends, rfl, rfl⟩
  · intro eq; apply he.1
    change _ = site.wire (labelTable hash sk) at eq
    simp only [encoded, site, Site.wire, Site.input, Site.gend, gslot_eq, gval, index40 hi, child12 hg] at eq
    exact (fpkQuery_injective eq).2.2
  · change _ = T128 (labelTable hash sk (.fpk _ _))
    rw [LabelsProofs.fpk_eq, index40 hi, child12 hg]; exact he.2

theorem frootCollision (hash : Hash) (sk : SecretKey) {idx : ℕ} {roots : Fin (shapeOf frozen).kt → BitVec 128}
    (hr : FRange (.froot idx roots)) (he : (FS hash sk).SecondPreimage (.froot idx roots)) :
    SiteCollision hash sk (.froot idx roots) := by
  obtain ⟨encoded, hi⟩ := frame_froot hr
  let site := Site.froot (BitVec.ofNat 40 idx)
  refine ⟨site, ?_, ?_, ?_⟩
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_froot]; exact addrFroot_eq_some.mpr ⟨_, roots, rfl, rfl⟩
  · intro eq; apply he.1
    change _ = site.wire (labelTable hash sk) at eq
    simp only [encoded, site, Site.wire, Site.input, rootAt_eq, index40 hi] at eq
    exact (frootQuery_injective eq).2
  · change _ = T128 (labelTable hash sk (.froot _))
    rw [froot_eq, index40 hi]; exact he.2

theorem opkCollision (hash : Hash) (sk : SecretKey) {layerId key : ℕ}
    {ends : Fin ((shapeOf frozen).l layerId) → BitVec 129} (hr : FRange (.opk layerId key ends))
    (he : (FS hash sk).SecondPreimage (.opk layerId key ends)) : SiteCollision hash sk (.opk layerId key ends) := by
  obtain ⟨hi, encoded, hk⟩ := frame_opk hr
  let i : Fin LAYERS := ⟨layerId, hi⟩
  let site := Site.opk i (BitVec.ofNat 40 key)
  refine ⟨site, ?_, ?_, ?_⟩
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_opk]; exact addrOpk_eq_some.mpr ⟨i, _, _, rfl, rfl⟩
  · intro eq; apply he.1
    change _ = site.wire (labelTable hash sk) at eq
    simp only [encoded, site, Site.wire, Site.input, Site.oend, oslot_eq, oval, index40 hk] at eq
    funext chain
    let c : Fin (layer i).chains := Fin.cast (can_layer_l i) chain
    change ends chain = ((FS hash sk).ots i.val key).val ((FS hash sk).oseed i.val key) chain
      ((frozen.layer i.val).radix chain.val - 1)
    rw [frozen_radix i chain.val c.isLt]
    exact congrFun (opkQuery_injective_layer eq).2 c
  · change _ = T128 (labelTable hash sk (.opk i _))
    rw [LabelsProofs.opk_eq, index40 hk]; exact he.2

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.fgrpCollision
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.fpkCollision
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.frootCollision
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.opkCollision
