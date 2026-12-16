-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.BudFPr
import ShrincsGolfCandidate.S2795.BudFPat
import ShrincsGolfCandidate.S2795.BudVSkip
import ShrincsGolfCandidate.S2795.BudVNum

/-!
# A leaf finds no word (`BudFLeaf.lean`)

The counter search fails if no answer up to the cap gives an accepted word, or if 14 skipped words come before the first accepted one.
On uniform answers that has chance at most `pF l = 2^-B + (q / 10^7)^14`.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Red ShrincsGolfCandidate.S2795.Budgets.SignV
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

/-- Answers that the search takes, and answers that it skips. -/
def Good {β : Type} (dec : BitVec 256 → Option β) (ok : β → Bool) (u : BitVec 256) : Prop := ∃ v, dec u = some v ∧ ok v = true
def Skip {β : Type} (dec : BitVec 256 → Option β) (ok : β → Bool) (u : BitVec 256) : Prop := ∃ v, dec u = some v ∧ ¬ ok v = true

theorem good_not_skip {β : Type} {dec : BitVec 256 → Option β} {ok : β → Bool} {u : BitVec 256} (h : Good dec ok u) : ¬ Skip dec ok u := by
  rintro ⟨v, e, n⟩
  obtain ⟨v', e', y⟩ := h
  rw [e] at e'; cases e'; exact n y

/-- No accepted answer, or `k + 1` skipped ones before the first accepted one. -/
def Miss {β : Type} (dec : BitVec 256 → Option β) (ok : β → Bool) (k : Nat) (us : List (BitVec 256)) : Prop :=
  (∀ u ∈ us, ¬ Good dec ok u) ∨ skips (Good dec ok) (Skip dec ok) k us

/-- A search on different places of a uniform table. -/
theorem pr_miss_le {α β : Type} [Fintype α] [DecidableEq α] (dec : BitVec 256 → Option β) (ok : β → Bool) (k : Nat) (qs : List α)
    (hq : qs.Nodup) (ρ : ℝ≥0∞) (hρ : pr (Skip dec ok) ≤ ρ * (pr (Good dec ok) + pr (Skip dec ok))) :
    pr (fun g : α → BitVec 256 => Miss dec ok k (qs.map g)) ≤ pr (fun u => ¬ Good dec ok u) ^ qs.length + ρ ^ (k + 1) :=
  (pr_or_le _ _).trans (add_le_add (pr_none_le (Good dec ok) _ hq) (pr_skips_le _ _ (fun _ => good_not_skip) ρ hρ _ hq k))

/-! ### Numbers -/

theorem pr_bits {P : BitVec 256 → Prop} (n : Nat) {m : Nat} (hm : m = 2 ^ 112) (h : (Finset.univ.filter P).card = n * m) : pr P = qE ((n : ℚ) / 2 ^ 144) := by
  have e := qE_div n (b := 2 ^ 144) (by positivity)
  have hc : Fintype.card (BitVec 256) = 2 ^ 144 * 2 ^ 112 := Budgets.card_bitVec_any 256
  have e2 : ((2 ^ 144 : Nat) : ℚ) = 2 ^ 144 := by push_cast; rfl
  rw [e2] at e
  unfold pr
  rw [h, hm, hc, e, Nat.cast_mul, Nat.cast_mul]
  refine ENNReal.mul_div_mul_right _ _ ?_ (ENNReal.natCast_ne_top _)
  exact_mod_cast (Nat.two_pow_pos 112).ne'

section
variable {l t : Nat} (hl : l < 4) (ht : t < htCarryT l)
include hl ht

theorem pr_good : pr (Good (decodeHWotsTarget l t) (skipOK l)) = qE (hit l) := by
  have h := card_target hl ht fun v => skipOK l v = true
  rw [ranks_skip hl] at h
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u; simp only [Finset.mem_filter, Good, Skip]

theorem pr_skip : pr (Skip (decodeHWotsTarget l t) (skipOK l)) = qE ((K_HIT_144 * (N_HTX l - N_SKIP l) : Nat) / 2 ^ 144) := by
  have h := card_target hl ht fun v => ¬ skipOK l v = true
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.range (N_HTX l)) fun r => skipOK l (unrankWots l r) = true
  rw [ranks_skip hl, Finset.card_range] at hn
  rw [show ((Finset.range (N_HTX l)).filter fun r => ¬ skipOK l (unrankWots l r) = true).card = N_HTX l - N_SKIP l by omega] at h
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u; simp only [Finset.mem_filter, Good, Skip]

theorem pr_not_good : pr (fun u => ¬ Good (decodeHWotsTarget l t) (skipOK l) u) = qE (1 - hit l) := by
  have h := pr_add_not (Good (decodeHWotsTarget l t) (skipOK l))
  rw [pr_good hl ht] at h
  have h1 : qE (hit l) + qE (1 - hit l) = 1 := by rw [← qE_add (hit_nn l) (sub_nonneg.2 (hit_le hl)), add_sub_cancel, qE_one]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans h1.symm)

theorem skip_share : pr (Skip (decodeHWotsTarget l t) (skipOK l)) ≤
    qE (skq l) * (pr (Good (decodeHWotsTarget l t) (skipOK l)) + pr (Skip (decodeHWotsTarget l t) (skipOK l))) := by
  have hn : N_SKIP l ≤ N_HTX l := (by decide +kernel : ∀ l < 4, N_SKIP l ≤ N_HTX l) l hl
  have h := Sheet.skips l hl
  have h2 : ((N_HTX l - N_SKIP l : Nat) : ℚ) * 10 ^ 7 ≤ Sheet.q l * N_HTX l := by exact_mod_cast h
  rw [pr_good hl ht, pr_skip hl ht, ← qE_add (hit_nn l) (by positivity), ← qE_mul (skq_nn l)]
  apply qE_mono
  unfold hit skq
  rw [← add_div, ← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_cancel' hn, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Nat.cast_mul, Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℚ) K_HIT_144]

/-- **Chance that a counter search finds no word.** -/
theorem miss_le {α : Type} [Fintype α] [DecidableEq α] (qs : List α) (hq : qs.Nodup) (hn : qs.length = htMaxCtr l) :
    pr (fun g : α → BitVec 256 => Miss (decodeHWotsTarget l t) (skipOK l) SKIP_K (qs.map g)) ≤ pF l := by
  refine (pr_miss_le _ _ _ _ hq (qE (skq l)) (skip_share hl ht)).trans ?_
  rw [hn]
  rw [pr_not_good hl ht]
  refine (add_le_add (miss_pow hl) le_rfl).trans (le_of_eq ?_)
  rw [← qE_pow (skq_nn l), ← qE_add (by positivity) (pow_nonneg (skq_nn l) _)]
  exact congrArg ENNReal.ofReal (Tail.pR_eq l)

end

end ShrincsGolfCandidate.S2795.BudF
