-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.UnsentAgain
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.Match.BudCount

/-! Transfer the indexed programs' compression moments to the honest experiment.
Output refinement and call domination count repeated guard visits in the signer. -/
namespace ShrincsGolfCandidate.S2769.Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2769.Bud (SearchFn WordFn againU keygenIdealS signIdealS compBlocks_verifyIdeal_le)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map
  evalWithAnswerFn_countBlocks expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (IdealSecure security_of_ideal)
open scoped ENNReal

variable {S : SearchFn} {U : WordFn}

def CompRefinesS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).compressions = compBlocks h (idealProgramS S U p input)

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal signIdealS keygenIdealS

/-! ### Compression budgets -/

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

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

theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    compBlocks h (idealProgramS S U .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg sig)).trans_le
    (compBlocks_verifyIdeal_le h pk msg sig)

private theorem evalWithAnswerFn_honest_keygen_comp {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .keygen = compBlocks h (keygenIdealS S sk) := by
  apply evalWithAnswerFn_honest_keygen_comp_aux (sub69 layout image) h sk msg
  rw [hcomp h .keygen sk]
  exact compBlocks_map h some (keygenIdealS S sk)

private theorem evalWithAnswerFn_honest_sign_comp {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefinesS S U layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .sign =
      compBlocks h (signIdealS S U sk msg) := by
  have hkg : (evalWithAnswerFn h ((sub69 layout image).run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (some <$> keygenIdeal sk)).isSome = true
    rw [evalWithAnswerFn_map]
    rfl
  exact evalWithAnswerFn_honest_sign_comp_aux (sub69 layout image) h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **Compression budgets**: both are moments now. -/
theorem budgetsS {layout : Layout} {image : Program → Riscv.Image} (H : ∀ sk msg, V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (href : OutputRefines layout image) (hcomp : CompRefinesS S U layout image) : (sub69 layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_KEYGEN) = Match2769.zKey ^ n := by
      intro n; unfold Match2769.zKey
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => Match2769.zKey ^ (r.compressions .keygen)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg)) (fun n => Match2769.zKey ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (keygenIdealS S sk)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_keygen_comp hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V Match2769.zKey (keygenIdealS S sk)]
    exact K sk
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n; unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg)) (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (signIdealS S U sk msg)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V zSign (signIdealS S U sk msg)]
    exact H sk msg

theorem verifyLimitS {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) : (sub69 layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  refine le_trans (Nat.mul_le_mul_left _ (compBlocks_idealProgram_verify_le h msg pk sig)) ?_
  exact Bud.verify_compression_allowance

/-- Transfer the ideal security guarantee and the indexed search budgets. -/
theorem certificate_of_programs (hsec : IdealSecure (sizes := Sizes69) idealProgram)
    {layout : Layout} {image : Program → Riscv.Image} {C : Nat}
    (H : ∀ sk msg, V zSign (signIdealS searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16)
    (K : ∀ sk, V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16)
    (hadm : (sub69 layout image).Admission) (hok : ∀ p, ProgOkP layout image p)
    (hcyc : (sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) :
    ShrincsGolf.Certificate (sub69 layout image) C :=
  have href := outputRefinesP hok
  have hcomp : CompRefinesS searchP (againU fullUP) layout image := fun h p i => (hok p h i).2.1
  { admission := hadm
    completeness := submission_completeness href
    compressionBudgets := budgetsS H K href hcomp
    verificationCycles := hcyc
    verificationCycleLimit := hclim
    verificationCompressionLimit := verifyLimitS hcomp
    security := security_of_ideal (sub := sub69 layout image) hsec href (callsDomP hok)
    termination := fun h p i => (hok p h i).2.2.2 }

end ShrincsGolfCandidate.S2769.Top
