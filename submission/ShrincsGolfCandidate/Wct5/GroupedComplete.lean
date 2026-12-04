import ShrincsGolfCandidate.Wct5.GroupedHonest
import ShrincsGolfCandidate.Wct5.GroupedPrograms
import ShrincsGolfCandidate.Wct5.Budgets

namespace ShrincsGolfCandidate.Wct5.GroupedIdeal
set_option backward.isDefEq.respectTransparency false
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedScheme GroupedWire GroupedHonest

/-- Any RISC-V submission that implements the three grouped entry programs inherits
    all-message completeness from the full H42 signer and the honest expansion theorem. -/
theorem completeness_of_refinement (layout : Layout) (images : Program → Riscv.Image)
    (replay : ∀ h sk msg pk w, evalWithAnswerFn h (keygenIdeal sk) = some pk →
      evalWithAnswerFn h (signIdeal (sk,msg)) = some w →
      evalWithAnswerFn h (expand msg pk (pack w)) = some w)
    (out : ∀ (h : Hash) (p : Program) (x : Input sizes p),
      (evalWithAnswerFn h ((⟨sizes,layout,images⟩ : Submission).run p x)).output =
        evalWithAnswerFn h (programs p x)) :
    (⟨sizes,layout,images⟩ : Submission).Completeness := by
  apply Budgets.completeness_of_honest_success
  intro h sk msg ok
  have key : ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
    unfold keygenIdeal
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) with ⟨root,a,s⟩
    exact ⟨nodeLo root,rfl⟩
  obtain ⟨pk,hpk⟩ := key
  cases hs : evalWithAnswerFn h (signIdeal (sk,msg)) with
  | none => simp [hs] at ok
  | some w =>
    have k := (out h .keygen sk).trans hpk
    have sg := out h .sign (sk,msg)
    have vr := out h .verify (msg,pk,pack w)
    rw [eval_sign,hs] at sg
    rw [eval_verify,replay h sk msg pk w hpk hs] at vr
    change _ = some (pack w) at sg
    change _ = some () at vr
    simp only [Submission.honest,evalWithAnswerFn_bind,k,sg,vr,evalWithAnswerFn_pure]
    rfl

end ShrincsGolfCandidate.Wct5.GroupedIdeal
