import ShrincsGolfCandidate.BigRung.Sec.LabelsStatements

namespace ShrincsGolfCandidate.BigRung.Sec.OrphanRow

open ShrincsGolf
open Extract.SpecBridge

private theorem sign_isSome_of_search (hash : Hash) (sk : SecretKey) (msg : Message)
    (ctr : ℕ) (fields : Spec.Gen.DigestFields)
    (hs : Spec.eval hash (Spec.search (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk msg))) msg)
      Spec.frozen.parseDigest 0 (2 ^ Spec.frozen.dctrBits)) = some (ctr, fields)) :
    (Spec.eval hash (Spec.sign Spec.frozen sk msg)).isSome =
      (Spec.eval hash (Spec.layersSign Spec.frozen sk fields.idx 0
        ((FS hash sk).fkeyH fields.idx) Spec.frozen.d)).isSome := by
  have root := forest_fkey Spec.frozen hash sk frozenConv (fun _ _ => 0) fields.idx fields.cs
    (some (fields.ranks.map Spec.frozen.unrankCodeword)) (by
      intro words heq tree
      obtain rfl := Option.some.inj heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases fields.ranks[tree]? with
      | none => exact Spec.wordOk_nil _
      | some rank => exact Spec.unrankCodeword_ok _ _)
  change _ = (FS hash sk).fkeyH fields.idx at root
  simp only [Spec.sign, Spec.eval_bind, Spec.eval_ask, hs, root]
  cases Spec.eval hash (Spec.layersSign Spec.frozen sk fields.idx 0
    ((FS hash sk).fkeyH fields.idx) Spec.frozen.d) <;> rfl

theorem orphanRow : LabelsStatements.OrphanRow := by
  intro hash sk msg msg' ctr ctr' fields fields' hs hs' hidx
  rw [sign_isSome_of_search hash sk msg ctr fields hs,
    sign_isSome_of_search hash sk msg' ctr' fields' hs', hidx]

end ShrincsGolfCandidate.BigRung.Sec.OrphanRow

#print axioms ShrincsGolfCandidate.BigRung.Sec.OrphanRow.orphanRow
