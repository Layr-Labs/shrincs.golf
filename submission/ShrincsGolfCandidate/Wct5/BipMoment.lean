import ShrincsGolfCandidate.Wct5.Budgets

namespace ShrincsGolfCandidate.Wct5.BipFilteredBudget
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Scheme Codebook Budgets
open scoped BigOperators ENNReal
open private expectedValue_bind expectedValue_map withRandomOracle_map moment_of_bound zSign V_signIdeal
  evalWithAnswerFn_honest_keygen_comp_aux evalWithAnswerFn_honest_sign_comp_aux
  from ShrincsGolfCandidate.Wct5.Budgets

theorem compressionBudgets_of_honest_counts (sub : Submission)
    (keyBlocks : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
      (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = KEYGEN_BLOCKS)
    (signBlocks : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
      (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = compBlocks h (signIdeal (sk, msg))) :
    sub.CompressionBudgets := by
  intro sk program budget hbudget
  rw [expectedValue_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    apply expectedValue_le_of_support
    intro result hr
    rw [withRandomOracle, StateT.run'_eq, support_map] at hr
    obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
    dsimp only at heq; subst heq
    obtain ⟨h, _, hh⟩ :=
      (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
        (sub.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, keyBlocks h sk msg]
    exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_BLOCKS
      (by unfold BUDGET_KEYGEN; norm_num) keygen_blocks_le
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) =
          zSign ^ n := by
      intro n
      unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle (sub.honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> sub.honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map, expectedValue_map]
    rw [hmap1]
    rw [expectedValue_withRandomOracle_congr
      ((fun r => r.compressions .sign) <$> sub.honest sk msg)
      (Prod.snd <$> countBlocks (signIdeal (sk, msg)))
      (fun h => by
        rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
        exact signBlocks h sk msg)]
    have hmap2 : expectedValue (withRandomOracle (Prod.snd <$> countBlocks (signIdeal (sk, msg))))
          (fun n => zSign ^ n) = V zSign (signIdeal (sk, msg)) ∅ := by
      rw [withRandomOracle_map, expectedValue_map, withRandomOracle, StateT.run'_eq,
        expectedValue_map]
      rfl
    rw [hmap2]
    exact V_signIdeal sk msg

/-- Transfer the two cost laws to any serialization whose keygen succeeds and whose
keygen and signing program runs have the underlying construction's compression counts. -/
theorem compressionBudgets_of_run_counts (sub : Submission)
    (keyOK : ∀ (h : Hash) (sk : SecretKey), (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (keyBlocks : ∀ (h : Hash) (sk : SecretKey),
      (evalWithAnswerFn h (sub.run .keygen sk)).compressions = KEYGEN_BLOCKS)
    (signBlocks : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
      (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = compBlocks h (signIdeal (sk, msg))) :
    sub.CompressionBudgets :=
  compressionBudgets_of_honest_counts sub
    (fun h sk msg => evalWithAnswerFn_honest_keygen_comp_aux sub h sk msg _ (keyBlocks h sk))
    (fun h sk msg => evalWithAnswerFn_honest_sign_comp_aux sub h sk msg _ (keyOK h sk) (signBlocks h sk msg))

end ShrincsGolfCandidate.Wct5.BipFilteredBudget
