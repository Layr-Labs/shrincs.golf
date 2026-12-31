import ShrincsGolfCandidate.S2795.PairR1Core
set_option debug.skipKernelTC true
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
structure Part (q : ℕ) (G H O : Finset I) : Prop where
  GH : Disjoint G H
  GO : Disjoint G O
  HO : Disjoint H O
  un : G ∪ H ∪ O = univ
  card : G.card + H.card + O.card = q
theorem Part.all {q : ℕ} {G H O : Finset I} (h : Part q G H O) (P : Finset L16) (r : I → L16) : hs univ P r = hs G P r + hs H P r + hs O P r := by
  rw [← h.un, hs_union (disjoint_union_left.mpr ⟨h.GO, h.HO⟩), hs_union h.GH]
end P512S
