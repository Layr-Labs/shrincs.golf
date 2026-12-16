-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.SkelCorrect
import ShrincsGolfCandidate.Match.UnsentSignFts
import ShrincsGolfCandidate.S2795.Budgets

/-! Transfer the all-message bound through verification and machine output refinement. -/
namespace ShrincsGolfCandidate.S2769.Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram Site)
open ShrincsGolfCandidate.S2769.CapU (allSigns eval_allSigns)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map evalWithAnswerFn_countBlocks withRandomOracle_event_le
  expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open scoped BigOperators ENNReal

/-- The machine code returns what `idealProgram` returns, spends the same blocks, and makes at least as many calls. -/
def OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).output = evalWithAnswerFn h (idealProgram p input)
def CompRefines (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).compressions = compBlocks h (idealProgram p input)
def CallsDom (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  calls h (idealProgram p input) ≤ calls h ((sub69 layout image).run p input)

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

/-! ### Completeness and costs -/

theorem evalWithAnswerFn_honest_success_of_sign {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h ((sub69 layout image).run .keygen sk)).output =
      some (evalWithAnswerFn h (keygenIdeal sk)) :=
    (href h .keygen sk).trans (by
      change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
      rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure])
  have hsg : (evalWithAnswerFn h ((sub69 layout image).run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg) := href h .sign (sk, msg)
  cases hsig : evalWithAnswerFn h (signIdeal sk msg) with
  | none => simp [hsig] at hsign
  | some sig =>
    have hvr : (evalWithAnswerFn h ((sub69 layout image).run .verify
        (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output = some () :=
      (href h .verify (msg, evalWithAnswerFn h (keygenIdeal sk), sig)).trans (by
        change evalWithAnswerFn h ((fun ok => if ok then some () else none) <$>
          verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = some ()
        rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure,
          Corr.verify_sign h sk msg sig hsig, if_pos rfl])
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hsg, hsig, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h ((sub69 layout image).run .verify
      (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output.isSome = true
    exact congrArg Option.isSome hvr

theorem evalWithAnswerFn_everyMessageSucceeds_of_good {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    evalWithAnswerFn h ((sub69 layout image).everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg (hgood msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← (sub69 layout image).honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

section
variable (hOwners : ∀ (sk : SecretKey) (t : Red.HTab) (base : Hash) (gd : GoodDigest),
  (evalWithAnswerFn (Red.planted sk t base) (ftsRoundsM (skSeedOf sk) gd ROUNDS [])).1 =
    Red.ownerTops t.vals (Red.posFin gd.pos))
include hOwners

/-- The signer simulation uses the same oracle for all messages. -/
theorem signer_total_of_owners (sk : SecretKey) :
    Pr[= false | withRandomOracle (allSigns sk)] ≤
      (2 ^ 136)⁻¹ + (2 ^ 146)⁻¹ := by
  let _ : Finite Site := Red.PkACD.finite_site
  let _ : Fintype Site := Fintype.ofFinite _
  exact CapU.signerCap_exact (Red.Bank.simulates_of CapU.listLaws fun k t base =>
    ⟨Red.PkACD.eval_htLeavesM k t base, hOwners k t base⟩) sk

/-- Only the output correspondence depends on the choice of machine images. -/
theorem submission_completeness_of_owners {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (sub69 layout image).Completeness := by
  intro sk
  have hsum : Pr[= true | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)) (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  have hle : Pr[= false | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] ≤ FAILURE := by
    rw [FAILURE, one_div]
    refine le_trans ?_ ((signer_total_of_owners hOwners sk).trans CapU.total_le)
    rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput]
    refine withRandomOracle_event_le _ _ _ _ fun h hf => ?_
    by_contra hne
    have hgood := (eval_allSigns h sk).mp (Bool.eq_true_of_not_eq_false hne)
    rw [evalWithAnswerFn_everyMessageSucceeds_of_good href h sk hgood] at hf
    cases hf
  exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hle)

end

/-- All 2^256 messages use the same planted circuit and oracle. -/
theorem signer_total (sk : SecretKey) :
    Pr[= false | withRandomOracle (allSigns sk)] ≤ (2 ^ 136)⁻¹ + (2 ^ 146)⁻¹ :=
  signer_total_of_owners (fun sk t base => (Red.SignU.inputs sk t base).owners) sk

theorem submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (sub69 layout image).Completeness :=
  submission_completeness_of_owners (fun sk t base => (Red.SignU.inputs sk t base).owners) href

end ShrincsGolfCandidate.S2769.Top
