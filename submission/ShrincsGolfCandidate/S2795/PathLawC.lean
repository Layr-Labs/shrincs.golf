-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathLawB
/-!
# The exact local law of rounds 0 and 1, and the next state (`PathLawC.lean`)

`law_gen`: the generating function of covered share, score and hits is the closed sum of `count`. `next1`, `next0`: classes of owners after the round.
-/
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_nonneg)

section
attribute [local instance 10] Classical.propDecidable
variable {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (cp : Fin 4 → ℕ)
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Covered share of the words. -/
noncomputable def fr4 (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : ℚ := umean Om fun w => if cov4 dg M l r v w then 1 else 0
/-- Covered words from the thresholds. -/
noncomputable def tw (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : ℤ := Tc dg fun j => tau dg cp M l r v j

/-- A function `G` of the number of covered words on the grid, 0 outside. -/
noncomputable def gr (G : ℤ → ℤ) (a b c d : ℕ) : ℤ := if a < cp 0 + 2 ∧ b < cp 1 + 2 ∧ c < cp 2 + 2 ∧ d < cp 3 + 2 then G (Tc dg ![a, b, c, d]) else 0
/-- **The closed sum.** -/
noncomputable def LS (mo : ℕ) (G : ℤ → ℤ) (a b : ℕ) (Y V : ℤ) : ℤ :=
  ∑ x ∈ range (cp 0 + 2), ∑ y ∈ range (cp 1 + 2), ∑ z ∈ range (cp 2 + 2), ∑ u ∈ range (cp 3 + 2), nu (gr dg cp G) x y z u *
    (own dg cp mo ![x, y, z, u] Y V ^ a * FS mo (univ.filter fun j => ![x, y, z, u] j ≤ cp j) b Y V)

variable {dg cp}
theorem fr4_tw (hc : ∀ w j, dg w j ≤ cp j) (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (h : M.Nonempty ∨ ∃ i, r i = l) :
    fr4 dg M l r v = (tw dg cp M l r v : ℚ) / Fintype.card Om := by
  unfold fr4 umean tw Tc
  push_cast
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : cov4 dg M l r v w
  · rw [if_pos hw, ind_t ((cov_tau hc M l r v w h).mp hw)]; rfl
  · rw [if_neg hw, ind_f fun h' => hw ((cov_tau hc M l r v w h).mpr h')]; rfl
theorem fr4_zero (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (h : ¬ (M.Nonempty ∨ ∃ i, r i = l)) : fr4 dg M l r v = 0 := by
  unfold fr4 umean
  rw [sum_eq_zero fun w _ => if_neg fun h' => h h'.2, zero_div]

theorem sum_tw (hc : ∀ w j, dg w j ≤ cp j) {mo : ℕ} (hm : Mo mo) (G : ℤ → ℤ) (M : Finset Z) (l : L16) (Y V : ℤ) :
    ∑ r : Z → L16, ∑ v : M → Om, G (tw dg cp M l r v) * (Y ^ hs univ {l} r * V ^ hs univ (Ex mo l) r) = LS dg cp mo G M.card (Fintype.card Z - M.card) Y V := by
  unfold LS
  rw [← count hc hm M l Y V (gr dg cp G) (fun _ _ _ => if_neg (by omega)) (fun _ _ _ => if_neg (by omega)) (fun _ _ _ => if_neg (by omega)) fun _ _ _ => if_neg (by omega)]
  refine sum_congr rfl fun r _ => sum_congr rfl fun v _ => ?_
  have c := fun j => tau_cap hc M l r v j
  rw [gr, if_pos ⟨Nat.lt_succ_of_le (c 0), Nat.lt_succ_of_le (c 1), Nat.lt_succ_of_le (c 2), Nat.lt_succ_of_le (c 3)⟩]
  congr 2
  unfold tw; congr 1; funext j; fin_cases j <;> rfl

/-- **Local law, own owner used.** `H` is any function of the covered share (moment and score), `G` its integer form. -/
theorem law_gen (hc : ∀ w j, dg w j ≤ cp j) {mo : ℕ} (hm : Mo mo) {H : ℚ → ℚ} {G : ℤ → ℤ} {D : ℚ} (hG : ∀ T : ℤ, H ((T : ℚ) / Fintype.card Om) * D = G T)
    (M : Finset Z) (hM : M.Nonempty) (l : L16) (Y V : ℤ) :
    (∑ r : Z → L16, ∑ v : M → Om, H (fr4 dg M l r v) * ((Y : ℚ) ^ hs univ {l} r * (V : ℚ) ^ hs univ (Ex mo l) r)) * D =
      LS dg cp mo G M.card (Fintype.card Z - M.card) Y V := by
  rw [← sum_tw hc hm]
  push_cast
  simp_rw [sum_mul]
  exact sum_congr rfl fun r _ => sum_congr rfl fun v _ => by rw [fr4_tw hc M l r v (Or.inl hM), ← hG]; ring

/-- **Local law, own owner unused**: outcomes without a hit at the target leaf (`Y = 0`) give nothing. -/
theorem law_gen0 (hc : ∀ w j, dg w j ≤ cp j) {mo : ℕ} (hm : Mo mo) {H : ℚ → ℚ} {G : ℤ → ℤ} {D : ℚ} (hG : ∀ T : ℤ, H ((T : ℚ) / Fintype.card Om) * D = G T) (h0 : H 0 = 0)
    (l : L16) (Y V : ℤ) :
    (∑ r : Z → L16, ∑ v : (∅ : Finset Z) → Om, H (fr4 dg ∅ l r v) * ((Y : ℚ) ^ hs univ {l} r * (V : ℚ) ^ hs univ (Ex mo l) r)) * D =
      LS dg cp mo G 0 (Fintype.card Z) Y V - LS dg cp mo G 0 (Fintype.card Z) 0 V := by
  have e := fun Y => sum_tw hc hm G (∅ : Finset Z) l Y V
  simp only [card_empty, Nat.sub_zero] at e
  rw [← e, ← e]
  push_cast
  simp_rw [sum_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : ∃ i, r i = l
  · have : hs univ {l} r ≠ 0 := by
      obtain ⟨i, hi⟩ := h
      exact (card_pos.mpr ⟨i, by simpa using hi⟩).ne'
    rw [fr4_tw hc ∅ l r v (Or.inr h), ← hG, zero_pow this]; ring
  · have : hs univ {l} r = 0 := by
      unfold hs; rw [card_eq_zero, filter_eq_empty_iff]; intro i _ hi; exact h ⟨i, by simpa using hi⟩
    rw [fr4_zero ∅ l r v (by rintro (h' | h'); exacts [not_nonempty_empty h', h h']), h0, this]; simp
end

/-! ### The next state; owner of the next round: `(o * 16 + x) % 512` -/
/-- Round 1 to 2: next owner; next group (`% 64`); next low-bit class (`% 8`). -/
theorem next1 (o t : ℕ) (x l : L16) :
    ((o * 16 + x.val) % 512 = (t * 16 + l.val) % 512 ↔ o % 32 = t % 32 ∧ x = l) ∧
    ((o * 16 + x.val) % 512 % 64 = (t * 16 + l.val) % 512 % 64 ↔ o % 4 = t % 4 ∧ x = l) ∧
    ((o * 16 + x.val) % 512 % 8 = (t * 16 + l.val) % 512 % 8 ↔ x ∈ ({l} ∪ Ex 8 l : Finset L16)) := by
  have := x.isLt; have := l.isLt
  simp only [mem_union, mem_singleton, Ex, mem_filter, mem_univ, true_and, Fin.ext_iff, ne_eq]
  refine ⟨?_, ?_, ?_⟩ <;> omega
/-- Round 0 to 1: next owner; next group (`% 32`); next low-bit class (`% 4`). -/
theorem next0 (o t : ℕ) (x l : L16) :
    ((o * 16 + x.val) % 512 = (t * 16 + l.val) % 512 ↔ o % 32 = t % 32 ∧ x = l) ∧
    ((o * 16 + x.val) % 512 % 32 = (t * 16 + l.val) % 512 % 32 ↔ o % 2 = t % 2 ∧ x = l) ∧
    ((o * 16 + x.val) % 512 % 4 = (t * 16 + l.val) % 512 % 4 ↔ x ∈ ({l} ∪ Ex 4 l : Finset L16)) := by
  have := x.isLt; have := l.isLt
  simp only [mem_union, mem_singleton, Ex, mem_filter, mem_univ, true_and, Fin.ext_iff, ne_eq]
  refine ⟨?_, ?_, ?_⟩ <;> omega
theorem card_Ex : ∀ l : L16, (Ex 8 l).card = 1 ∧ (Ex 4 l).card = 3 := by decide +kernel

section
attribute [local instance 10] Classical.propDecidable
/-- **Rounds 0 and 1 for the real rule**: `round16` with moment `m` and score `sc` of the covered share. `M ⊆ G` are the signatures of the target's owner.
Exact weights on the right; with `tE` leaves in `Ex`. Round 1: `mo = 8`, round 0: `mo = 4` (`next1`, `next0`, `card_Ex`). -/
theorem round_cov {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) {I Θ : Type} [Fintype I] [DecidableEq I] [Fintype Θ] (m mo : ℕ) (sc : ℚ → ℕ) (l : L16)
    {G L : Finset I} (hGL : G ⊆ L) (M : Finset G) {J n D : ℕ} (hn : n = J ∨ n = J + 1) (hsc : ∀ f, sc f ≤ D)
    (S : (I → L16) → Θ → ℕ) (X : (I → L16) → Θ → ℚ) (hX : ∀ r θ, 0 ≤ X r θ)
    {U : ℕ → ℕ → ℕ → ℕ → ℚ} (hU : ∀ r, ∀ i < n, umean Θ (fun θ => if min (S r θ) J = i then X r θ else 0) ≤
      U (hs G {l} r) (hs (L \ G) {l} r) (hs G (Ex mo l) r + hs (L \ G) (Ex mo l) r + hs Lᶜ ({l} ∪ Ex mo l) r) i) (hU0 : ∀ x j k i, 0 ≤ U x j k i)
    {i : ℕ} (hi : i < n) :
    umean (I → L16) (fun r => umean (M → Om) fun v => umean Θ fun θ =>
        if min (sc (fr4 dg M l (fun i => r i.val) v) + S r θ) J = i then fr4 dg M l (fun i => r i.val) v ^ m * X r θ else 0) ≤
      ∑ x ∈ range (G.card + 1), ∑ e ∈ range (G.card - x + 1), ∑ d ∈ range (D + 1),
        umean (G → L16) (fun r => umean (M → Om) fun v => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ sc (fr4 dg M l r v) = d then fr4 dg M l r v ^ m else 0) *
        ((TP ((1 : ℚ) / 16) ((Ex mo l).card / 16) ((16 - 1 - (Ex mo l).card) / 16))^[(L \ G).card]
          ((TP ((0 : ℚ) / 16) ((1 + (Ex mo l).card) / 16) ((16 - 0 - (1 + (Ex mo l).card)) / 16))^[(Lᶜ).card] fun j k => cls J n d i (U x j k))) 0 e :=
  round16 mo l hGL rfl rfl rfl rfl hn (fun r v => fr4 dg M l r v ^ m)
    (fun _ _ => pow_nonneg (umean_nonneg fun _ => by split_ifs <;> norm_num) m) (fun r v => sc (fr4 dg M l r v)) S X hX (fun _ _ _ _ => le_rfl)
    (fun x e _ d hd => by
      unfold umean
      rw [sum_eq_zero fun r _ => ?_, zero_div]
      rw [sum_eq_zero fun v _ => if_neg fun h => ?_, zero_div]
      have := hsc (fr4 dg M l r v); omega) hU hU0 hi
end
end P512E
