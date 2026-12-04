import ShrincsGolfCandidate.Bgs4.WidthPublicCost
import ShrincsGolfCandidate.Bgs4.WidthPublicSecurity
import ShrincsGolfCandidate.Bgs4.WidthSignedWire
import ShrincsGolfCandidate.Bgs4.Machine.WidthKeygenFinal

namespace ShrincsGolfCandidate.Bgs4.WidthCertificate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Scheme Wire Budgets Security.FiniteTable Machine.WidthImages
open scoped BigOperators ENNReal
open private evalWithAnswerFn_honest_keygen_comp_aux evalWithAnswerFn_honest_sign_comp_aux
  evalWithAnswerFn_keygenIdeal_exists expectedValue_bind expectedValue_map zSign withRandomOracle_map moment_of_bound
  from ShrincsGolfCandidate.Bgs4.Budgets
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def SignRole := ∀ (h : Hash) (i : SecretKey × Message),
  (evalWithAnswerFn h (submission.run .sign i)).output=evalWithAnswerFn h (WidthPublic.sign i) ∧
  (evalWithAnswerFn h (submission.run .sign i)).cycles<CYCLE_LIMIT ∧
  (evalWithAnswerFn h (submission.run .sign i)).compressions=compBlocks h (WidthPublic.sign i) ∧
  calls h (WidthPublic.sign i) ≤ calls h (submission.run .sign i)
def VerifyRole := ∀ (h : Hash) (i : Message × PublicKey × WidthWire.Short),
  (evalWithAnswerFn h (submission.run .verify i)).output=evalWithAnswerFn h (WidthPublic.verify i) ∧
  (evalWithAnswerFn h (submission.run .verify i)).cycles≤597800 ∧
  (evalWithAnswerFn h (submission.run .verify i)).compressions=compBlocks h (WidthPublic.verify i) ∧
  calls h (WidthPublic.verify i) ≤ calls h (submission.run .verify i)
abbrev Outputs := ∀ (h : Hash) (p : Program) (i : Input submission.sizes p),
  (evalWithAnswerFn h (submission.run p i)).output=evalWithAnswerFn h (WidthPublic.programs p i)

private theorem budgets (sign : SignRole) : submission.CompressionBudgets := by
  have kg (h : Hash) (sk : SecretKey) (msg : Message) :=
    evalWithAnswerFn_honest_keygen_comp_aux submission h sk msg 388607 (Machine.WidthProject.joined_keygen h sk).2.2.1
  have sg (h : Hash) (sk : SecretKey) (msg : Message) :
      (evalWithAnswerFn h (submission.honest sk msg)).compressions .sign=compBlocks h (WidthPublic.sign (sk,msg)) := by
    have kgOK : (evalWithAnswerFn h (submission.run .keygen sk)).output.isSome := by
      rw [(Machine.WidthProject.joined_keygen h sk).1,WidthProjected.keygen,WidthAction.eval_run]
      obtain ⟨pk,eq⟩ := evalWithAnswerFn_keygenIdeal_exists (WidthProjected.hash h) sk
      exact congrArg Option.isSome eq
    exact evalWithAnswerFn_honest_sign_comp_aux _ _ _ _ _ kgOK (sign h _).2.2.1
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
        (submission.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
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
    have hmap1 : expectedValue (withRandomOracle (submission.honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> submission.honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map, expectedValue_map]
    rw [hmap1]
    rw [expectedValue_withRandomOracle_congr
      ((fun r => r.compressions .sign) <$> submission.honest sk msg)
      (Prod.snd <$> countBlocks (WidthPublic.sign (sk, msg)))
      (fun h => by
        rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
        exact sg h sk msg)]
    have hmap2 : expectedValue (withRandomOracle (Prod.snd <$> countBlocks (WidthPublic.sign (sk, msg))))
          (fun n => zSign ^ n) = V zSign (WidthPublic.sign (sk, msg)) ∅ := by
      rw [withRandomOracle_map, expectedValue_map, withRandomOracle, StateT.run'_eq,
        expectedValue_map]
      rfl
    rw [hmap2]
    exact WidthPublic.sign_moment sk msg


private theorem complete (out : Outputs) : submission.Completeness := by
  intro sk
  apply WidthBudget.projected_all
  intro h good
  have hhon (msg : Message) : (evalWithAnswerFn h (submission.honest sk msg)).success=true := by
    obtain ⟨pk,sig,k,g,v⟩ := WidthSigner.filtered_programs h sk msg (good msg)
    have hk := (out h .keygen sk).trans k
    have hs := (out h .sign (sk,msg)).trans g
    have hv := (out h .verify (msg,pk,sig)).trans v
    simp only [Submission.honest,evalWithAnswerFn_bind,hk,hs,hv,evalWithAnswerFn_pure];rfl
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← submission.honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList
theorem admission : submission.Admission := by decide

theorem of_roles (sg : SignRole) (vf : VerifyRole) : ShrincsGolf.Certificate submission 597800 := by
  have out : Outputs := by
    intro h p i;cases p with
    | keygen => exact (Machine.WidthProject.joined_keygen h i).1
    | sign => exact (sg h i).1
    | verify => exact (vf h i).1
  refine ⟨admission,complete out,budgets sg,fun h i => (vf h i).2.1,by decide,?_,
    security_of_ideal WidthPublic.ideal_secure out ?_,?_⟩
  · intro h i
    rw [(vf h i).2.2.1]
    have cap := WidthPublic.verify_cost h i
    change 5024*compBlocks h (WidthPublic.verify i)≤4121*2989
    omega
  · intro h p i;cases p with
    | keygen =>
      have keyCalls := (WidthAction.calls_run WidthProjected.wots h (keygenIdeal i)).trans
        (Machine.WidthProject.calls_keygenIdeal (WidthProjected.hash h) i)
      exact (keyCalls.trans (Machine.WidthProject.joined_keygen h i).2.2.2.symm).le
    | sign => exact (sg h i).2.2.2
    | verify => exact (vf h i).2.2.2
  · intro h p i;cases p with
    | keygen => exact (Machine.WidthProject.joined_keygen h i).2.1
    | sign => exact (sg h i).2.1
    | verify => exact lt_of_le_of_lt (vf h i).2.1 (by decide)
#print axioms of_roles
end ShrincsGolfCandidate.Bgs4.WidthCertificate
