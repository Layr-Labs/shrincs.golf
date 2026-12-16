-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathOwner
/-!
# One round with 16 leaves in integers (`PathStep.lean`)

`nxV` is the recursion that the kernel program evaluates: local law `w`, later table `U` by hits at the target leaf, scale `2 ^ E`.
-/
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
open Finset
open P512S (cdv le_cdv)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)

/-- Counts after `h` signatures of the low-bit class and `o` others; `t` leaves in `Ex`. -/
def TT2 (t h o : ℕ) (F : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := (TP 1 t (15 - t))^[h] ((TP 0 (1 + t) (15 - t))^[o] F)
/-- One entry before rounding, at score class `i`. -/
def ent16 (J n t s h o : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d * TT2 t h o (fun j k => cls J n d i (U x j k)) 0 e

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cls_div (J n d i : ℕ) (u : ℕ → ℕ) (c : ℚ) : cls J n d i (fun i' => (u i' : ℚ) / c) = ((cls J n d i u : ℕ) : ℚ) / c := by
  unfold cls; push_cast; rw [sum_div]; exact sum_congr rfl fun i' _ => by split_ifs <;> simp

/-- **One round with 16 leaves, integers.** -/
theorem step16 {Λ Θ : Type} [Fintype Λ] [Fintype Θ] (mo : ℕ) (l : L16) {t : ℕ} (ht : (Ex mo l).card = t) (ht' : t ≤ 15) {G L : Finset I} (hGL : G ⊆ L) {s h o q : ℕ}
    (hG : G.card = s) (hL : (L \ G).card = h) (ho : (Lᶜ).card = o) (hq : s + h + o = q) {J n E : ℕ} (hn : n = J ∨ n = J + 1)
    (f : (G → L16) → Λ → ℚ) (hf : ∀ r z, 0 ≤ f r z) (Y : (G → L16) → Λ → ℕ) (S : (I → L16) → Θ → ℕ) (X : (I → L16) → Θ → ℚ) (hX : ∀ r θ, 0 ≤ X r θ)
    {w : ℕ → ℕ → ℕ → ℕ} (hw : ∀ x e, x + e ≤ s → ∀ d, umean (G → L16) (fun r => umean Λ fun z => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ Y r z = d then f r z else 0) *
      (16 ^ s * 2 ^ 32) ≤ w x e d) (hD : ∀ x e, x + e ≤ s → ∀ d, 15 < d → w x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ r, ∀ i < n, umean Θ (fun θ => if min (S r θ) J = i then X r θ else 0) * 2 ^ E ≤
      U (hs G {l} r) (hs (L \ G) {l} r) (hs G (Ex mo l) r + hs (L \ G) (Ex mo l) r + hs Lᶜ ({l} ∪ Ex mo l) r) i)
    {i : ℕ} (hi : i < n) :
    umean (I → L16) (fun r => umean Λ fun z => umean Θ fun θ => if min (Y (fun i => r i.val) z + S r θ) J = i then f (fun i => r i.val) z * X r θ else 0) * 2 ^ E ≤
      cdv (ent16 J n t s h o w U i) (4 * q + 32) := by
  have pE : (0 : ℚ) < 2 ^ E := by positivity
  have r := round16 mo l hGL hG hL ho hq hn (D := 15) f hf Y S X hX (W := fun x e d => (w x e d : ℚ) / (16 ^ s * 2 ^ 32))
    (fun x e hx d => (le_div_iff₀ (by positivity)).mpr (hw x e hx d)) (fun x e hx d hd => by simp [hD x e hx d hd])
    (U := fun x j k i => (U x j k i : ℚ) / 2 ^ E) (fun r i hi => (le_div_iff₀ pE).mpr (hU r i hi)) (fun _ _ _ _ => by positivity) hi
  refine (mul_le_mul_of_nonneg_right r pE.le).trans (le_trans (le_of_eq ?_) (le_cdv _ _))
  have c1 : ((15 - t : ℕ) : ℚ) = 15 - t := by rw [Nat.cast_sub ht']; norm_num
  have e1 : ((1 : ℚ) / 16) = ((1 : ℕ) : ℚ) / 16 := by norm_num
  have e2 : ((16 : ℚ) - 1 - t) / 16 = ((15 - t : ℕ) : ℚ) / 16 := by rw [c1]; ring
  have e3 : ((0 : ℚ) / 16) = ((0 : ℕ) : ℚ) / 16 := by norm_num
  have e4 : ((1 : ℚ) + t) / 16 = ((1 + t : ℕ) : ℚ) / 16 := by push_cast; ring
  have e5 : ((16 : ℚ) - 0 - (1 + t)) / 16 = ((15 - t : ℕ) : ℚ) / 16 := by rw [c1]; ring
  simp only [ht, cls_div]
  rw [e1, e2, e3, e4, e5]
  simp only [TP_cast _ _ _ (16 : ℚ) _ (by norm_num)]
  unfold ent16 TT2
  push_cast
  simp only [sum_mul, sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  have e6 : (2 : ℚ) ^ (4 * q + 32) = 16 ^ s * 16 ^ h * 16 ^ o * 2 ^ 32 := by rw [← hq, ← pow_add, ← pow_add, pow_add, pow_mul]; norm_num
  rw [e6]; field_simp
end
end P512E
