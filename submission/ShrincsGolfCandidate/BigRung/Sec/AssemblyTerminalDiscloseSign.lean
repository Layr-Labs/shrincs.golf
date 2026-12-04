import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestLayers

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf Spec

/-- The pure signer discloses only for a message on which it actually returns a signature,
including the case in which a digest accepted but a later layer search failed. -/
theorem sign_of_discPure (hash : Hash) (sk : SecretKey) (m : Message) {d : BlindDisclosure.Disc}
    (hd : Labels.discPure hash sk m = some d) : ∃ b, Spec.eval hash (Spec.sign frozen sk m) = some b := by
  have hs := Labels.digest_search_transcript hash sk m
  unfold Labels.discPure at hd
  cases ha : (Labels.honestOutcome hash sk m).2.2 with
  | none => simp [ha] at hd
  | some answer =>
    cases hf : frozen.parseDigest answer with
    | none => simp [ha, hf] at hd
    | some fields =>
      simp only [ha, hf, Option.bind_some, Option.map_some] at hs
      rw [Labels.sign_after_digest hash sk m _ fields hs]
      simp only [ha, hf, Labels.codesOf_parse answer fields hf, Labels.forest_root_read hash sk (Labels.parsed_idx_lt hf),
        ← Labels.msgAt_zero hash sk fields.idx, Labels.layersPure_rows hash sk (Labels.parsed_idx_lt hf) 0 frozen.d (by omega)] at hd
      obtain ⟨rows, hrows, _⟩ := Option.map_eq_some_iff.mp hd
      exact ⟨_, Option.map_eq_some_iff.mpr ⟨rows, hrows, rfl⟩⟩

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.sign_of_discPure
