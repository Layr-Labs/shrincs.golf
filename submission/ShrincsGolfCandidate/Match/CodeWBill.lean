-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
import ShrincsGolfCandidate.Match.CodeWLaw
import ShrincsGolfCandidate.Match.CodeWTables
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.View
open Paired (Selection)
theorem Route.mean_mono {U q r : ℕ} {m : ℚ} (e : q ≤ r) (hr : Route.MeanLe U r m) :
    Route.MeanLe U q m := by
  have step (k : ℕ) : avgSig k (Route.covDir U) ≤ avgSig (k+1) (Route.covDir U) := by
    unfold avgSig
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Selection)), umean_prod]
    refine le_trans (le_of_eq (umean_const Selection _).symm)
      (umean_mono fun a => umean_mono fun H => Cen.covDir_mono ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ, by simp [Fin.consEquiv]⟩
  exact (monotone_nat_of_le_succ step e).trans hr
end ShrincsGolfCandidate.CodeW.View
