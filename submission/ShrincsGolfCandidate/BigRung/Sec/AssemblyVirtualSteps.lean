import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.Extract.FrameInj
import ShrincsGolfCandidate.BigRung.Sec.LabelsProofsSlot

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf Spec Sites BlindRates Extract Extract.SpecBridge LabelsProofs

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

structure StepFrame (hash : Hash) (sk : SecretKey) (call : FCall) (site : Site) (honest : Prop) : Prop where
  addr : sites.addr (frame frozen call) = some site
  wire : frame frozen call = sites.wire site (labelTable hash sk) ↔ honest
  kept : (FS hash sk).SecondPreimage call →
    low site.width (hash (frame frozen call)) = low site.width (labelTable hash sk site)

theorem index40 {idx : ℕ} (h : idx < 2 ^ 39) : (BitVec.ofNat 40 idx).toNat = idx :=
  toNat_ofNat_of_lt (lt_trans h (by decide))

theorem child12 {gc : ℕ} (h : gc < 512) : (BitVec.ofNat 12 gc).toNat = gc :=
  toNat_ofNat_of_lt (lt_trans h (by decide))

theorem fstepFrame (hash : Hash) (sk : SecretKey) (idx gc : ℕ) (group : Fin child.k)
    (chain : Fin child.s) (pos : Fin (child.w - 1)) (value : BitVec 129)
    (hr : FRange (.fstep idx gc group chain pos.val value)) :
    StepFrame hash sk (.fstep idx gc group chain pos.val value)
      (.fstep (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) group chain pos)
      (value = ((FS hash sk).child idx gc).cval ((FS hash sk).fseed idx gc) group chain pos.val) := by
  obtain ⟨encoded, hi, hg, _⟩ := frame_fstep hr
  constructor
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_fstep]; exact addrFstep_eq_some.mpr ⟨_, _, group, chain, pos, value, rfl, rfl⟩
  · rw [encoded]; change _ = (Site.fstep _ _ _ _ _).wire _ ↔ _
    simp only [Site.wire, Site.input, fslot_eq, fval, index40 hi, child12 hg]
    exact ⟨fun h => (fstepQuery_injective h).2.2.2.2.2, fun h => congrArg _ h⟩
  · intro he
    change _ = T129 (labelTable hash sk (.fstep _ _ _ _ _))
    rw [labelsSlot.fstep]; simp only [fval, index40 hi, child12 hg]; exact he.2

theorem fgstepFrame (hash : Hash) (sk : SecretKey) (idx gc : ℕ) (group : Fin child.k)
    (pos : Fin (child.w2 - 1)) (value : BitVec 129) (hr : FRange (.fgstep idx gc group pos.val value)) :
    StepFrame hash sk (.fgstep idx gc group pos.val value)
      (.fgstep (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) group pos)
      (value = ((FS hash sk).child idx gc).gval ((FS hash sk).fseed idx gc) group pos.val) := by
  obtain ⟨encoded, hi, hg, _⟩ := frame_fgstep hr
  constructor
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_fgstep]; exact addrFgstep_eq_some.mpr ⟨_, _, group, pos, value, rfl, rfl⟩
  · rw [encoded]; change _ = (Site.fgstep _ _ _ _).wire _ ↔ _
    simp only [Site.wire, Site.input, gslot_eq, gval, index40 hi, child12 hg]
    exact ⟨fun h => (fgstepQuery_injective h).2.2.2.2, fun h => congrArg _ h⟩
  · intro he
    change _ = T129 (labelTable hash sk (.fgstep _ _ _ _))
    rw [labelsSlot.fgstep]; simp only [gval, index40 hi, child12 hg]; exact he.2

theorem ostepFrame (hash : Hash) (sk : SecretKey) (i : Fin LAYERS) (key : ℕ)
    (chain : Fin (layer i).chains) (pos : Fin ((layer i).radix - 1)) (value : BitVec 129)
    (hr : FRange (.ostep i.val key (extChain i chain) pos.val value)) :
    StepFrame hash sk (.ostep i.val key (extChain i chain) pos.val value)
      (.ostep i (BitVec.ofNat 40 key) chain pos)
      (value = ((FS hash sk).ots i.val key).val ((FS hash sk).oseed i.val key) (extChain i chain) pos.val) := by
  obtain ⟨_, encoded, hk, _, _⟩ := frame_ostep hr
  constructor
  · rw [encoded]; change addr _ = _
    rw [addr, classOf_ostep]; exact addrOstep_eq_some.mpr ⟨i, _, chain, pos, value, rfl, rfl⟩
  · rw [encoded]; change _ = (Site.ostep i _ chain pos).wire _ ↔ _
    simp only [Site.wire, Site.input, oslot_eq, oval, index40 hk]
    exact ⟨fun h => (ostepQuery_injective h).2.2.2.2, fun h => congrArg _ h⟩
  · intro he
    change _ = T129 (labelTable hash sk (.ostep i _ chain pos))
    rw [labelsSlot.ostep]; simp only [oval, index40 hk]; exact he.2

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.fstepFrame
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.fgstepFrame
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.ostepFrame
