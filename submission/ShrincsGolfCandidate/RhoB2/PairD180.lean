import ShrincsGolfCandidate.RhoB2.PairSymmetry
import ShrincsGolfCandidate.RhoB2.TKShapeKernels

/-!
# RHO-B2 · specialisation to Fable T1's concrete kernels `tkD180` / `tkIt34`

The only remaining hypothesis is the soundness of the kernels for the codebook (`TKSound`), or
equivalently RHO-B1's two obligations `TablesSound` (canonical leaves suffice) and `KernelFold`.
-/

namespace ShrincsGolfCandidate.RhoB2

open ShrincsGolfCandidate.Fable.T1.PairDP

variable {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] (dig : C → Fin 7 → ℕ)

theorem exactPairCover_le_tkD180 (hT : TKSound dig tkD180) (q : ℕ) :
    exactPairCover dig (2 ^ tkD180.u) q ≤ (pairNum tkD180 q : ℝ) / (pairDen tkD180 q : ℝ) :=
  exactPairCover_le dig tkD180 hT tkShape_D180 tkD180_u q

theorem exactPairCover_le_tkIt34 (hT : TKSound dig tkIt34) (q : ℕ) :
    exactPairCover dig (2 ^ tkIt34.u) q ≤ (pairNum tkIt34 q : ℝ) / (pairDen tkIt34 q : ℝ) :=
  exactPairCover_le dig tkIt34 hT tkShape_It34 tkIt34_u q

/-- D180 from RHO-B1's tables (scale `2^96`). -/
theorem exactPairCover_le_tkD180_tables (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig tkD180.K fUb f2Ub JUb F3Ub) (hKF : KernelFold tkD180 fUb f2Ub JUb F3Ub) (q : ℕ) :
    exactPairCover dig (2 ^ tkD180.u) q ≤ (pairNum tkD180 q : ℝ) / (pairDen tkD180 q : ℝ) :=
  exactPairCover_le_of_tables dig tkD180 fUb f2Ub JUb F3Ub hTS hKF tkShape_D180 tkD180_u q

end ShrincsGolfCandidate.RhoB2
