import ShrincsGolfCandidate.S2795.PairR1Same
set_option debug.skipKernelTC true
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
def M14 (l : L16) : Finset L16 := univ.filter fun m => m ≠ l ∧ m ≠ l + 8
theorem dx_comm (l m : L16) : dx l m = dx m l := by revert l m; decide
theorem dx_inv (l m : L16) : dx l (dx l m) = m := by revert l m; decide
theorem mrg_nn {q : ℕ} {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {f : Fam} (ok : f.Ok q) {a b a' b' : ℕ} (h : a + b + a' + b' ≤ q) : 0 ≤ mrg K1 f a b a' b' :=
  sum_nonneg fun x hx => sum_nonneg fun y hy => by
    rw [mem_range] at hx hy
    have := ok.E0 x y (by omega); have := ok.e00; have := k0 a b x; have := k0 a' b' y; positivity
theorem b16_nn {q : ℕ} {γ : ℚ} (g : 0 ≤ γ) {U : Tab} (u : ∀ a b h, a + b + h ≤ q → 0 ≤ U a b h) {x H O : ℕ} (h : x + H + O ≤ q) : 0 ≤ b16 γ U x H O :=
  tri_nn (by norm_num) (by norm_num) g fun j i _ => bin_nn (by norm_num) (by norm_num) fun k _ => u _ _ _ (by omega)
theorem mean_list {α Ω : Type} [Fintype Ω] (L : List α) {F : α → Ω → ℚ} {B : α → ℚ} (h : ∀ a ∈ L, umean Ω (F a) ≤ B a) :
    umean Ω (fun r => (L.map fun a => F a r).sum) ≤ (L.map B).sum := by
  induction L with
  | nil => simp [umean]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [umean_add]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
end P512S
