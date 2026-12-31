import ShrincsGolfCandidate.S2795.PairR1M
set_option debug.skipKernelTC true
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
theorem bh_add {q : ℕ} {kb kh : ℚ} {Y : Tab} (hb : YClo q kb Y) (hh : HClo q kh Y) {x j k : ℕ} (j' k' : ℕ) (hq : x + (j + j') + (k + k') ≤ q) :
    Y x (j + j') (k + k') ≤ kb ^ j' * kh ^ k' * Y x j k := by
  have b0 : 0 ≤ kb := zero_le_one.trans hb.k1
  have h0 : 0 ≤ kh := zero_le_one.trans hh.k1
  calc _ ≤ kh ^ k' * Y x (j + j') k := h_add hh k' (by omega)
    _ ≤ kh ^ k' * (kb ^ j' * Y x j k) := mul_le_mul_of_nonneg_left (clo_add hb j' (by omega)) (by positivity)
    _ = _ := by ring
noncomputable def c1Hc (p : I → Own1 n) (t t' : Own1 n) : Finset I := c1L p t \ (c1G p t ∪ c1G p t')
structure Part4 (q : ℕ) (G G' H O : Finset I) : Prop where
  gg : Disjoint G G'
  go : Disjoint (G ∪ G') (H ∪ O)
  ho : Disjoint H O
  un : (G ∪ G') ∪ (H ∪ O) = univ
  card : G.card + G'.card + H.card + O.card = q
theorem Part4.all {q : ℕ} {G G' H O : Finset I} (h : Part4 q G G' H O) (P : Finset L16) (r : I → L16) :
    hs univ P r = hs G P r + hs G' P r + (hs H P r + hs O P r) := by
  rw [← h.un, hs_union h.go, hs_union h.gg, hs_union h.ho]
end P512S
