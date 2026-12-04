import ShrincsGolfCandidate.Bgs4.Scan.Spec
import ShrincsGolfCandidate.Bgs4.Budgets
import ShrincsGolfCandidate.Bgs4.Machine.Images

/-! Compression-budget transfer for the 2,996-byte scan submission (copy of the 2,997 version
    with `ScanSpec.programs`). -/

namespace ShrincsGolfCandidate.Bgs4.ScanBudgetTransfer
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Wire Codebook Scheme Budgets Machine.Images
open scoped BigOperators ENNReal
open private evalWithAnswerFn_honest_keygen_comp_aux evalWithAnswerFn_honest_sign_comp_aux
  evalWithAnswerFn_keygenIdeal_exists expectedValue_bind expectedValue_map zSign
  withRandomOracle_map moment_of_bound V_signIdeal from ShrincsGolfCandidate.Bgs4.Budgets

abbrev Output := ∀ (h : Hash) (p : Program) (input : Input ScanSpec.sizes p),
  (evalWithAnswerFn h (shortSubmission.run p input)).output=evalWithAnswerFn h (ScanSpec.programs p input)
abbrev Counts := ∀ (h : Hash) (p : Program) (input : Input ScanSpec.sizes p),
  (evalWithAnswerFn h (shortSubmission.run p input)).compressions=compBlocks h (ScanSpec.programs p input)

theorem blocks_map {α β : Type} (h : Hash) (f : α→β) (q : OracleComp HashSpec α) :
    compBlocks h (f <$> q)=compBlocks h q := by
  induction q using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind x k ih =>
    rw [map_bind]
    change x.blocks+compBlocks h (f <$> k (h x))=x.blocks+compBlocks h (k (h x))
    rw [ih (h x)]

theorem budgets (out : Output) (costs : Counts) : shortSubmission.CompressionBudgets := by
  have kg (h : Hash) (sk : SecretKey) (msg : Message) :=
    evalWithAnswerFn_honest_keygen_comp_aux shortSubmission h sk msg KEYGEN_BLOCKS
      ((costs h .keygen sk).trans (compBlocks_keygenIdeal h sk))
  have sg (h : Hash) (sk : SecretKey) (msg : Message) :
      (evalWithAnswerFn h (shortSubmission.honest sk msg)).compressions .sign=compBlocks h (signIdeal (sk,msg)) := by
    have kgOK : (evalWithAnswerFn h (shortSubmission.run .keygen sk)).output.isSome := by
      obtain ⟨pk,ok⟩ := evalWithAnswerFn_keygenIdeal_exists h sk
      have proj := out h .keygen sk
      change _ = evalWithAnswerFn h (keygenIdeal sk) at proj
      exact congrArg Option.isSome (proj.trans ok)
    apply evalWithAnswerFn_honest_sign_comp_aux _ _ _ _ _ kgOK
    exact (costs h .sign (sk,msg)).trans (blocks_map h _ _)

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
        (shortSubmission.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, kg h sk msg]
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
    have hmap1 : expectedValue (withRandomOracle (shortSubmission.honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> shortSubmission.honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map, expectedValue_map]
    rw [hmap1]
    rw [expectedValue_withRandomOracle_congr
      ((fun r => r.compressions .sign) <$> shortSubmission.honest sk msg)
      (Prod.snd <$> countBlocks (signIdeal (sk, msg)))
      (fun h => by
        rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
        exact sg h sk msg)]
    have hmap2 : expectedValue (withRandomOracle (Prod.snd <$> countBlocks (signIdeal (sk, msg))))
          (fun n => zSign ^ n) = V zSign (signIdeal (sk, msg)) ∅ := by
      rw [withRandomOracle_map, expectedValue_map, withRandomOracle, StateT.run'_eq,
        expectedValue_map]
      rfl
    rw [hmap2]
    exact V_signIdeal sk msg


end ShrincsGolfCandidate.Bgs4.ScanBudgetTransfer
