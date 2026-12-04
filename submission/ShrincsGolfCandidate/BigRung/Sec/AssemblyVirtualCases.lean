import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualTuples

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf Spec Sites Extract Extract.SpecBridge LabelsProofs

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem collision_of_secondPreimage (hash : Hash) (sk : SecretKey)
    (forest : ∀ {idx height node : ℕ} {left right : BitVec 128}, FRange (.fnode idx height node left right) →
      (FS hash sk).SecondPreimage (.fnode idx height node left right) → SiteCollision hash sk (.fnode idx height node left right))
    (tree : ∀ {i height node : ℕ} {left right : BitVec 128}, FRange (.onode i height node left right) →
      (FS hash sk).SecondPreimage (.onode i height node left right) → SiteCollision hash sk (.onode i height node left right))
    {call : FCall} (hr : FRange call) (he : (FS hash sk).SecondPreimage call) : SiteCollision hash sk call := by
  cases call with
  | mdig => exact False.elim he
  | odig => exact False.elim he
  | fstep idx gc group chain pos value =>
    obtain ⟨_, _, _, hp⟩ := frame_fstep hr
    let p : Fin (child.w - 1) := ⟨pos, by omega⟩
    exact (fstepFrame hash sk idx gc group chain p value hr).collision he.1 he
  | fgstep idx gc group pos value =>
    obtain ⟨_, _, _, hp⟩ := frame_fgstep hr
    let p : Fin (child.w2 - 1) := ⟨pos, by omega⟩
    exact (fgstepFrame hash sk idx gc group p value hr).collision he.1 he
  | ostep layerId key chain pos value =>
    obtain ⟨hi, _, _, hc, hp⟩ := frame_ostep hr
    let i : Fin LAYERS := ⟨layerId, hi⟩
    let c : Fin (layer i).chains := ⟨chain.val, hc⟩
    change pos + 1 < (layer i).radix at hp
    let p : Fin ((layer i).radix - 1) := ⟨pos, by omega⟩
    exact (ostepFrame hash sk i key c p value hr).collision he.1 he
  | fgrp => exact fgrpCollision hash sk hr he
  | fpk => exact fpkCollision hash sk hr he
  | opk => exact opkCollision hash sk hr he
  | froot => exact frootCollision hash sk hr he
  | fnode => exact forest hr he
  | onode => exact tree hr he

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.collision_of_secondPreimage
