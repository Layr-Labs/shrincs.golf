import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness

/-!
# `M167_2832` Budgets (`Budgets.lean`)

Exports the three competition budget & completeness statements parameterized over any RV64IM
`(layout : Layout) (image : Program → Riscv.Image)` satisfying `OutputRefines` and `CompRefines`:
- `submission_completeness`: `(m167Sub layout image).Completeness` (`≥ 1 - 2^-128`)
- `submission_compressionBudgets`: `(m167Sub layout image).CompressionBudgets`
  (keygen `392,639 ≤ 395,263`; sign `E[2^(16 N / 3,744,996)] ≤ 2^16`)
- `submission_verificationCompressionLimit`: `(m167Sub layout image).VerificationCompressionLimit`
  (verify `≤ 2,316`, `5024 · 2316 = 11,635,584 ≤ 11,637,704 = 4121 · 2824`)
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

/-- **Completeness.** -/
theorem submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (m167Sub layout image).Completeness :=
  completeness_core href

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

private theorem compBlocks_idealProgram_keygen (h : Hash) (sk : SecretKey) :
    compBlocks h (idealProgram .keygen sk) = KEYGEN_COMPS :=
  (compBlocks_map h some (keygenIdeal sk)).trans (compBlocks_keygenIdeal h sk)

private theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    compBlocks h (idealProgram .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg sig)).trans_le
    (compBlocks_verifyIdeal_le h pk msg sig)

private theorem evalWithAnswerFn_honest_keygen_comp {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).compressions .keygen = KEYGEN_COMPS := by
  apply evalWithAnswerFn_honest_keygen_comp_aux (m167Sub layout image) h sk msg KEYGEN_COMPS
  rw [hcomp h .keygen sk]
  exact compBlocks_idealProgram_keygen h sk

private theorem evalWithAnswerFn_honest_sign_comp {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).compressions .sign =
      compBlocks h (signIdeal sk msg) := by
  have hkg : (evalWithAnswerFn h ((m167Sub layout image).run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (some <$> keygenIdeal sk)).isSome = true
    rw [evalWithAnswerFn_map]
    rfl
  exact evalWithAnswerFn_honest_sign_comp_aux (m167Sub layout image) h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

private theorem moment_of_bound (lambda budget count : Nat) (hpos : 0 < budget) (hle : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg lambda)

/-- **Compression budgets** (`.keygen` deterministic `392,639 ≤ 395,263`; `.sign` memoized PR moment `≤ 2^16`). -/
theorem submission_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image) :
    (m167Sub layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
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
        ((m167Sub layout image).honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, evalWithAnswerFn_honest_keygen_comp hcomp h sk msg]
    exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_COMPS
      (by unfold BUDGET_KEYGEN; norm_num) keygen_le_budget
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n; unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((m167Sub layout image).honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> (m167Sub layout image).honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash,
        evalWithAnswerFn h ((fun r => r.compressions .sign) <$> (m167Sub layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (signIdeal sk msg)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq]
    rw [expectedValue_countBlocks_eq_V zSign (signIdeal sk msg)]
    exact V_signIdeal_le sk msg

/-- **Verification compression limit**: every verify run spends `≤ 2,317` blocks and
    `5024 · 2316 ≤ 4121 · 2824`. -/
theorem submission_verificationCompressionLimit {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) :
    (m167Sub layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  have hle : compBlocks h (idealProgram .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
    compBlocks_idealProgram_verify_le h msg pk sig
  have hlim : VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_COMPS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * (m167Sub layout image).sizes.signature := by
    change 5024 * VERIFY_COMPS_CERT ≤ 4121 * S_BYTES_CERT
    rw [Nat.mul_comm]
    exact verify_le_budget
  exact le_trans (Nat.mul_le_mul_left _ hle) hlim

end ShrincsGolfCandidate.M167_2832.Budgets
