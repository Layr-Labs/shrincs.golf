import ShrincsGolfCandidate.RhoB2.PairModel

/-!
# RHO-B2 · leaf-tree facts: unique divergence depth, `2^(5-d)` leaves at depth `d`, symmetry

Proofs copied verbatim from the green EXT-4 `D180/BgsLocalDefs.lean` (same `sharesPrefix` /
`divergesAt` bodies), plus symmetry and the pair partition by LCA depth.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

theorem sharesPrefix_mono {k j : Nat} {a b : Fin 64}
    (hk : k ≤ j) (hj : j ≤ 6) (h : sharesPrefix j a b) : sharesPrefix k a b := by
  unfold sharesPrefix at h ⊢
  have hsub : 6 - k = (6 - j) + (j - k) := by omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem sharesPrefix_of_divergesAt_lt (a target : Fin 64) (j i : Fin 6)
    (h : divergesAt j a target) (hlt : i.val < j.val) : sharesPrefix (i.val + 1) a target :=
  sharesPrefix_mono (by omega) (by omega) h.1

theorem not_sharesPrefix_of_divergesAt_gt (a target : Fin 64) (j i : Fin 6)
    (h : divergesAt j a target) (hgt : j.val < i.val) : ¬ sharesPrefix (i.val + 1) a target :=
  fun hsp => h.2 (sharesPrefix_mono (by omega) (by omega) hsp)

theorem not_divergesAt_of_ne (a target : Fin 64) (j i : Fin 6)
    (hj : divergesAt j a target) (hne : i ≠ j) : ¬ divergesAt i a target := by
  intro hi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hi.2 (sharesPrefix_mono (by omega) (by omega) hj.1)
  · exact hj.2 (sharesPrefix_mono (by omega) (by omega) hi.1)

theorem exists_unique_divergesAt (target a : Fin 64) (hne : a ≠ target) :
    ∃! j : Fin 6, divergesAt j a target := by
  have h0 : sharesPrefix 0 a target := by
    unfold sharesPrefix; have := a.isLt; have := target.isLt; omega
  have h6 : ¬ sharesPrefix 6 a target := by
    unfold sharesPrefix; intro h; apply hne; exact Fin.ext (by simpa using h)
  have mkU : ∀ j : Fin 6, divergesAt j a target → ∃! j' : Fin 6, divergesAt j' a target :=
    fun j hj => ⟨j, hj, fun j' hj' => by_contra fun hne' => not_divergesAt_of_ne a target j j' hj hne' hj'⟩
  by_cases h1 : sharesPrefix 1 a target
  · by_cases h2 : sharesPrefix 2 a target
    · by_cases h3 : sharesPrefix 3 a target
      · by_cases h4 : sharesPrefix 4 a target
        · by_cases h5 : sharesPrefix 5 a target
          · exact mkU ⟨5, by decide⟩ ⟨h5, h6⟩
          · exact mkU ⟨4, by decide⟩ ⟨h4, h5⟩
        · exact mkU ⟨3, by decide⟩ ⟨h3, h4⟩
      · exact mkU ⟨2, by decide⟩ ⟨h2, h3⟩
    · exact mkU ⟨1, by decide⟩ ⟨h1, h2⟩
  · exact mkU ⟨0, by decide⟩ ⟨h0, h1⟩

theorem card_divergesAt (target : Fin 64) (j : Fin 6) :
    (Finset.univ.filter fun a : Fin 64 => divergesAt j a target).card = 2 ^ (5 - j.val) := by
  let s := 2 ^ (5 - j.val)
  have hsPos : 0 < s := Nat.two_pow_pos _
  have h2s : 2 ^ (6 - j.val) = s * 2 := by
    have : 6 - j.val = (5 - j.val) + 1 := by omega
    rw [this, pow_succ]
  let q := target.val / s
  let sib := if q % 2 = 0 then q + 1 else q - 1
  have hiff : ∀ a : Fin 64, divergesAt j a target ↔ a.val / s = sib := by
    intro a
    unfold divergesAt sharesPrefix
    rw [show 6 - (j.val + 1) = 5 - j.val by omega, h2s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    show (a.val / s / 2 = q / 2 ∧ a.val / s ≠ q) ↔ a.val / s = sib
    have aux : ∀ x y : Nat, (x / 2 = y / 2 ∧ x ≠ y) ↔ x = if y % 2 = 0 then y + 1 else y - 1 := by
      intro x y; split_ifs <;> omega
    exact aux (a.val / s) q
  have hbound : ∀ r : Fin s, sib * s + r.val < 64 := by
    intro r
    have hqLt : (sib + 1) * s ≤ 64 := by
      have hdiv : q < 64 / s := by
        have ht := target.isLt
        exact Nat.div_lt_of_lt_mul (by
          have : s ∣ 64 := by
            have : 64 = 2 ^ 6 := rfl
            rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
          rw [Nat.mul_div_cancel' this]; exact ht)
      have hdivEven : (64 / s) % 2 = 0 := by
        have : 64 / s = 2 ^ (j.val + 1) := by
          have h64 : 64 = 2 ^ (j.val + 1) * s := by
            change 2 ^ 6 = 2 ^ (j.val + 1) * 2 ^ (5 - j.val)
            rw [← pow_add, show j.val + 1 + (5 - j.val) = 6 by omega]
          rw [h64, Nat.mul_div_cancel _ hsPos]
        rw [this, pow_succ]; omega
      have aux2 : ∀ y m : Nat, y < m → m % 2 = 0 → (if y % 2 = 0 then y + 1 else y - 1) < m := by
        intro y m h1 h2; split_ifs <;> omega
      have hsibLt : sib < 64 / s := aux2 q (64 / s) hdiv hdivEven
      have hmul : s * (64 / s) = 64 := Nat.mul_div_cancel' (by
        change 2 ^ (5 - j.val) ∣ 2 ^ 6; exact Nat.pow_dvd_pow 2 (by omega))
      nlinarith
    have hr := r.isLt; nlinarith
  rw [show (2 ^ (5 - j.val) : Nat) = (Finset.univ : Finset (Fin s)).card by simp [s]]
  symm
  apply Finset.card_bij (fun (r : Fin s) _ => (⟨sib * s + r.val, hbound r⟩ : Fin 64))
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    rw [Nat.mul_comm sib s, Nat.mul_add_div hsPos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  · intro r1 _ r2 _ heq
    have hv := congrArg Fin.val heq; simp only at hv
    exact Fin.ext (by omega)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at ha
    refine ⟨⟨a.val % s, Nat.mod_lt _ hsPos⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [← ha, Nat.mul_comm (a.val / s) s, Nat.div_add_mod]


theorem sharesPrefix_symm (j : ℕ) (a b : Fin 64) : sharesPrefix j a b ↔ sharesPrefix j b a := by
  unfold sharesPrefix; exact eq_comm

theorem divergesAt_symm (j : Fin 6) (a b : Fin 64) : divergesAt j a b ↔ divergesAt j b a := by
  unfold divergesAt; rw [sharesPrefix_symm, sharesPrefix_symm (j.val + 1)]

theorem not_divergesAt_self (j : Fin 6) (a : Fin 64) : ¬ divergesAt j a a := fun h => h.2 rfl

/-- Partition of ordered distinct leaf pairs by LCA depth: `64 · 2^(5-d)` pairs at depth `d`. -/
theorem off_sum_le (F : Fin 64 → Fin 64 → ℚ) (G : Fin 6 → ℚ)
    (hF : ∀ (ℓ1 ℓ2 : Fin 64) (d : Fin 6), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) :
    ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2) ≤
      64 * ∑ d : Fin 6, (2 : ℚ) ^ (5 - d.val) * G d := by
  have key : ∀ ℓ1 : Fin 64, (∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2)) =
      ∑ d : Fin 6, ∑ ℓ2 : Fin 64, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0) := by
    intro ℓ1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ2 _
    by_cases h : ℓ1 = ℓ2
    · subst h; rw [if_pos rfl]
      symm; apply Finset.sum_eq_zero; intro d _
      rw [if_neg (not_divergesAt_self d ℓ1)]
    · rw [if_neg h]
      obtain ⟨d0, hd0, huniq⟩ := exists_unique_divergesAt ℓ1 ℓ2 (Ne.symm h)
      rw [Finset.sum_eq_single d0]
      · rw [if_pos hd0]
      · intro d _ hd; rw [if_neg (fun h' => hd (huniq d h'))]
      · intro h'; exact absurd (Finset.mem_univ d0) h'
  have hcard : ∀ (ℓ1 : Fin 64) (d : Fin 6),
      (∑ ℓ2 : Fin 64, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0)) ≤ (2 : ℚ) ^ (5 - d.val) * G d := by
    intro ℓ1 d
    calc (∑ ℓ2 : Fin 64, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0))
        ≤ ∑ ℓ2 : Fin 64, (if divergesAt d ℓ2 ℓ1 then G d else 0) := by
          apply Finset.sum_le_sum; intro ℓ2 _
          split_ifs with h
          · exact hF ℓ1 ℓ2 d h
          · exact le_rfl
      _ = (2 : ℚ) ^ (5 - d.val) * G d := by
          rw [← Finset.sum_filter, Finset.sum_const, card_divergesAt, nsmul_eq_mul]
          push_cast; ring
  calc (∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2))
      = ∑ ℓ1 : Fin 64, ∑ d : Fin 6, ∑ ℓ2 : Fin 64, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0) :=
        Finset.sum_congr rfl (fun ℓ1 _ => key ℓ1)
    _ ≤ ∑ _ℓ1 : Fin 64, ∑ d : Fin 6, (2 : ℚ) ^ (5 - d.val) * G d :=
        Finset.sum_le_sum (fun ℓ1 _ => Finset.sum_le_sum (fun d _ => hcard ℓ1 d))
    _ = 64 * ∑ d : Fin 6, (2 : ℚ) ^ (5 - d.val) * G d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

end ShrincsGolfCandidate.RhoB2
