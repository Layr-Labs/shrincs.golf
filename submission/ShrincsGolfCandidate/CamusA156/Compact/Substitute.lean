-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.VerifyView

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000

specialize_rom "_private.ShrincsGolfCandidate.CamusA156.Scheme.Security.SecurityTransport.0.A156.Early.SecurityTransport.programs_game_runFixed_congr"

noncomputable section
namespace A156.Compact
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Early.CoinsLift
open A156.Yukon A156.Eager A156.Early.SecurityTransport
open scoped Classical ENNReal
attribute [local irreducible] evalWithAnswerFn Submission.run A156.Yukon.log

def Same (i j : Implementation) : Prop :=
  ∀ (h : Hash) (p : Program) (x : Input exactSizes p),
    let a := (submitted i).run p x
    let b := (submitted j).run p x
    A156.Yukon.log h a = A156.Yukon.log h b ∧
      (evalWithAnswerFn h a).output = (evalWithAnswerFn h b).output

variable {i j : Implementation}

theorem Same.cost (eq : Same i j) (h : Hash) (p : Program) (x : Input exactSizes p) :
    (evalWithAnswerFn h ((submitted i).run p x)).compressions =
    (evalWithAnswerFn h ((submitted j).run p x)).compressions :=
  (run_priced (submitted i) h p x).1.trans ((congrArg Paid.blocks (eq h p x).1).trans
    (run_priced (submitted j) h p x).1.symm)

theorem Same.play (eq : Same i j) (sk : SecretKey) (msg : ShrincsGolf.Message) (h : Hash) :
    evalWithAnswerFn h ((submitted i).honest sk msg) =
    evalWithAnswerFn h ((submitted j).honest sk msg) := by
  unfold Submission.honest
  simp only [evalWithAnswerFn_bind, (eq h .keygen sk).2, eq.cost h .keygen sk]
  cases kg : (evalWithAnswerFn h ((submitted j).run .keygen sk)).output with
  | none => rfl
  | some pk =>
    simp only [evalWithAnswerFn_bind, (eq h .sign (sk,msg)).2, eq.cost h .sign (sk,msg)]
    cases sg : (evalWithAnswerFn h ((submitted j).run .sign (sk,msg))).output with
    | none => rfl
    | some sig =>
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      erw [(eq h .verify (msg,pk,sig)).2, eq.cost h .verify (msg,pk,sig)]
      rfl

theorem oracle_law {α : Type} (p q : OracleComp HashSpec α)
    (e : ∀ h, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[withRandomOracle p] = 𝒮[withRandomOracle q] := by
  let D := footprint p ∪ footprint q
  rw [withRandomOracle,withRandomOracle,hashEager p D Finset.subset_union_left,
    hashEager q D Finset.subset_union_right]
  apply evalSPMF_bind_congr' _
  intro g
  rw [e]

theorem Same.complete (eq : Same i j) (good : (submitted j).Completeness) :
    (submitted i).Completeness := by
  intro sk
  have law := oracle_law ((submitted i).everyMessageSucceeds sk)
      ((submitted j).everyMessageSucceeds sk) (fun h => by
    apply Bool.eq_iff_iff.mpr
    rw [every,every]
    exact forall_congr' fun m => by rw [eq.play sk m h])
  have p := good sk
  rw [probOutput_def,law]
  exact p

theorem Same.budgets (eq : Same i j) (good : (submitted j).CompressionBudgets) :
    (submitted i).CompressionBudgets := by
  intro sk p budget hp
  have law : 𝒮[do let m ← ($ᵗ ShrincsGolf.Message : ProbComp ShrincsGolf.Message); withRandomOracle ((submitted i).honest sk m)] =
             𝒮[do let m ← ($ᵗ ShrincsGolf.Message : ProbComp ShrincsGolf.Message); withRandomOracle ((submitted j).honest sk m)] := by
    apply evalSPMF_bind_congr' _
    intro m
    exact oracle_law _ _ (eq.play sk m)
  refine le_trans (le_of_eq ?_) (good sk p budget hp)
  apply tsum_congr
  intro x
  rw [probOutput_def,probOutput_def,law]

theorem Same.secure (eq : Same i j) (good : (submitted j).Security) :
    (submitted i).Security := by
  intro adv Q cut
  have law : 𝒮[(submitted i).securityExperiment adv] = 𝒮[(submitted j).securityExperiment adv] := by
    erw [←machine_experiment (submitted i) adv,←machine_experiment (submitted j) adv]
    apply counted_ext
    intro h
    apply congrArg evalSPMF
    apply Rebuilt.Early.SecurityTransport.programs_game_runFixed_congr
    intro p input
    unfold machinePrograms
    erw [evalWithAnswerFn_map,evalWithAnswerFn_map,calls_eq_log_length,calls_eq_log_length,
      A156.Yukon.log_map,A156.Yukon.log_map]
    exact ⟨(eq h p input).2,congrArg List.length (eq h p input).1⟩
  exact (probEvent_congr' (fun _ _ => Iff.rfl) law).trans_le (good adv Q cut)
end A156.Compact
end
