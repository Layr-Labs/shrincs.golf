-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairTSCnt
import ShrincsGolfCandidate.S2795.PairTSProg
/-! Coefficients of the other signatures. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace P512S
open P512T
theorem cF0 : ∀ k < 64, ∀ h < 28, cF 0 (Sb (k / 8)) (Sb (k % 8)) (h / 7) (h % 7) =
    (((CFP.getD 0 []).getD k []).getD h 0 : ℤ) - (((CFN.getD 0 []).getD k []).getD h 0 : ℤ) := by decide +kernel
theorem cF1 : ∀ k < 64, ∀ h < 28, cF 1 (Sb (k / 8)) (Sb (k % 8)) (h / 7) (h % 7) =
    (((CFP.getD 1 []).getD k []).getD h 0 : ℤ) - (((CFN.getD 1 []).getD k []).getD h 0 : ℤ) := by decide +kernel
theorem cF2 : ∀ k < 64, ∀ h < 28, cF 2 (Sb (k / 8)) (Sb (k % 8)) (h / 7) (h % 7) =
    (((CFP.getD 2 []).getD k []).getD h 0 : ℤ) - (((CFN.getD 2 []).getD k []).getD h 0 : ℤ) := by decide +kernel
theorem cF_chk : ∀ d < 3, ∀ k < 64, ∀ h < 28, cF d (Sb (k / 8)) (Sb (k % 8)) (h / 7) (h % 7) =
    (((CFP.getD d []).getD k []).getD h 0 : ℤ) - (((CFN.getD d []).getD k []).getD h 0 : ℤ) := fun d hd => by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [cF0, cF1, cF2]
end P512S
