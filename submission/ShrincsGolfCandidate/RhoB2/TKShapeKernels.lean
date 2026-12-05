import ShrincsGolfCandidate.RhoB2.PairLayerSpec
import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
import ShrincsGolfCandidate.Fable.T1.RhoKernelsIt34

/-! RHO-B2 · `TKShape` (outer list lengths) of Fable T1's concrete kernels, by `decide`. -/

namespace ShrincsGolfCandidate.RhoB2

open ShrincsGolfCandidate.Fable.T1.PairDP

theorem tkShape_D180 : TKShape tkD180 where
  mc2_le := by decide
  S2_len := by decide
  SJ_len := by decide
  S1_len := by decide
  M_len := by decide
  X_len := by decide
  XA_len := by decide
  XB_len := by decide
  M_row := by decide
  X_row := by decide

theorem tkShape_It34 : TKShape tkIt34 where
  mc2_le := by decide
  S2_len := by decide
  SJ_len := by decide
  S1_len := by decide
  M_len := by decide
  X_len := by decide
  XA_len := by decide
  XB_len := by decide
  M_row := by decide
  X_row := by decide

theorem tkD180_u : 1 ≤ tkD180.u := by decide
theorem tkIt34_u : 1 ≤ tkIt34.u := by decide

end ShrincsGolfCandidate.RhoB2
