import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestParts

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec

theorem signerHonest : SignerHonest := by
  intro H sk m
  change runL H sk (signL m) = pure (Spec.eval H (Spec.sign frozen sk m))
  have hfail : Spec.eval H (Spec.search (Spec.digestInput (T128 (H (randQuery sk m))) m) frozen.parseDigest 0
      (2 ^ frozen.dctrBits)) = none → Spec.eval H (Spec.sign frozen sk m) = none := by
    intro hf
    simp only [Spec.sign, Spec.eval_bind, Spec.eval_ask, hf, Spec.eval_pure]
  have hs := digest_search_transcript H sk m
  rcases hout : honestOutcome H sk m with ⟨R, rejects, accepted⟩
  have hR : T128 (H (randQuery sk m)) = R := congrArg Prod.fst hout
  rw [hout] at hs
  rw [signL, runL_bind, runL_request, pure_bind, hout]
  cases accepted with
  | none => exact (runL_pure H sk none).trans (congrArg _ (hfail hs).symm)
  | some a =>
    cases hf : frozen.parseDigest a with
    | none =>
      simp only [Option.bind_some, hf, Option.map_none] at hs
      simp only [hf, runL_pure, hfail hs]
    | some f =>
      simp only [Option.bind_some, hf, Option.map_some] at hs
      rw [sign_after_digest H sk m rejects.length f hs]
      have hi := parsed_idx_lt hf
      have hnode : Sites.sites.width (.froot (BitVec.ofNat 40 f.idx)) = .w128 := rfl
      simp only [hf, Functor.map, Option.map_some, codesOf_parse a f hf,
        runL_bind, runL_node H sk _ hnode, pure_bind, runL_layers, forest_root_read H sk hi,
        ← msgAt_zero H sk f.idx, layersPure_rows H sk hi 0 frozen.d (by omega)]
      cases hr : rows H sk f.idx 0 frozen.d with
      | none => exact runL_pure ..
      | some ls =>
        simp only [runL_bind, runL_disc, runL_pure, Option.map_some, packRows, render_ctrs, hR]
        erw [pure_bind]
        let d := discOf f (codeFor f) ls
        have hfp : runL H sk (fpartsL (honestLabs H sk d) d f) = pure (forestAt H sk f).2 :=
          runL_fparts H sk hf ls
        have hlp : runL H sk (lpartsL (honestLabs H sk d) d f.idx) =
            pure ((renderRows H sk f.idx 0 ls).map Prod.snd) := runL_lparts H sk hf ls hr
        simp only [d] at hfp hlp
        rw [hfp, pure_bind, hlp, pure_bind]

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.signerHonest
