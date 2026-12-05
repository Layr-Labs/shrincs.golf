import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# RHO-B2 · `9L5` owner-tree predicates (`Fin 32`, `Fin 5` edges), LCA partition, and mod-4 Butterfly lemmas

Updates `PairTree` for `9L5`:
- `T = 32` leaves (`Fin 32`), `5` tree edges (`Fin 5`), `O_0 = 16` (`Fin 16`), `O_mid = 128` (`4 × 32`), `4` groups (`Fin 4`).
- Exact LCA partition (`off_sum_le`) and mod-4 counting / symmetry lemmas for clean and missed-insider Butterfly priors.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

/-- Leaves `a, b ∈ Fin 32` share their root-to-depth-`j` tree prefix (`j = 0..5`). -/
def sharesPrefix (j : ℕ) (a b : Fin 32) : Prop :=
  a.val / 2 ^ (5 - j) = b.val / 2 ^ (5 - j)

instance (j : ℕ) (a b : Fin 32) : Decidable (sharesPrefix j a b) := by
  unfold sharesPrefix; infer_instance

/-- Leaves `a, b ∈ Fin 32` diverge at depth `j ∈ Fin 5`. -/
def divergesAt (j : Fin 5) (a b : Fin 32) : Prop :=
  sharesPrefix j.val a b ∧ ¬ sharesPrefix (j.val + 1) a b

instance (j : Fin 5) (a b : Fin 32) : Decidable (divergesAt j a b) := by
  unfold divergesAt; infer_instance

theorem sharesPrefix_mono {k j : ℕ} {a b : Fin 32} (hk : k ≤ j) (hj : j ≤ 5) (h : sharesPrefix j a b) :
    sharesPrefix k a b := by
  unfold sharesPrefix at h ⊢
  have hsub : 5 - k = (5 - j) + (j - k) := by omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem sharesPrefix_symm (j : ℕ) (a b : Fin 32) : sharesPrefix j a b ↔ sharesPrefix j b a := by
  unfold sharesPrefix; exact eq_comm

theorem sharesPrefix_trans {j : ℕ} {a b c : Fin 32} (h1 : sharesPrefix j a b) (h2 : sharesPrefix j b c) :
    sharesPrefix j a c := by
  unfold sharesPrefix at *; rw [h1, h2]

theorem divergesAt_symm (j : Fin 5) (a b : Fin 32) : divergesAt j a b ↔ divergesAt j b a := by
  unfold divergesAt; rw [sharesPrefix_symm, sharesPrefix_symm (j.val + 1)]

theorem not_divergesAt_self (j : Fin 5) (a : Fin 32) : ¬ divergesAt j a a := fun h => h.2 rfl

theorem not_divergesAt_of_ne (a target : Fin 32) (j i : Fin 5)
    (hj : divergesAt j a target) (hne : i ≠ j) : ¬ divergesAt i a target := by
  intro hi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hi.2 (sharesPrefix_mono (by omega) (by omega) hj.1)
  · exact hj.2 (sharesPrefix_mono (by omega) (by omega) hi.1)

theorem exists_unique_divergesAt (target a : Fin 32) (hne : a ≠ target) :
    ∃! j : Fin 5, divergesAt j a target := by
  have h0 : sharesPrefix 0 a target := by
    unfold sharesPrefix; have := a.isLt; have := target.isLt; omega
  have h5 : ¬ sharesPrefix 5 a target := by
    unfold sharesPrefix; intro h; apply hne; exact Fin.ext (by simpa using h)
  have mkU : ∀ j : Fin 5, divergesAt j a target → ∃! j' : Fin 5, divergesAt j' a target :=
    fun j hj => ⟨j, hj, fun j' hj' => by_contra fun hne' => not_divergesAt_of_ne a target j j' hj hne' hj'⟩
  by_cases h1 : sharesPrefix 1 a target
  · by_cases h2 : sharesPrefix 2 a target
    · by_cases h3 : sharesPrefix 3 a target
      · by_cases h4 : sharesPrefix 4 a target
        · exact mkU ⟨4, by decide⟩ ⟨h4, h5⟩
        · exact mkU ⟨3, by decide⟩ ⟨h3, h4⟩
      · exact mkU ⟨2, by decide⟩ ⟨h2, h3⟩
    · exact mkU ⟨1, by decide⟩ ⟨h1, h2⟩
  · exact mkU ⟨0, by decide⟩ ⟨h0, h1⟩

theorem card_divergesAt (target : Fin 32) (j : Fin 5) :
    (Finset.univ.filter fun a : Fin 32 => divergesAt j a target).card = 2 ^ (4 - j.val) := by
  revert target j; decide

/-- Partition of ordered distinct leaf pairs in `Fin 32` by LCA depth: `32 · 2^(4-d)` pairs at depth `d`. -/
theorem off_sum_le (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ)
    (hF : ∀ (ℓ1 ℓ2 : Fin 32) (d : Fin 5), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2) ≤
      32 * ∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d := by
  have key : ∀ ℓ1 : Fin 32, (∑ ℓ2 : Fin 32, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2)) =
      ∑ d : Fin 5, ∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0) := by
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
  have hcard : ∀ (ℓ1 : Fin 32) (d : Fin 5),
      (∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0)) ≤ (2 : ℚ) ^ (4 - d.val) * G d := by
    intro ℓ1 d
    calc (∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0))
        ≤ ∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then G d else 0) := by
          apply Finset.sum_le_sum; intro ℓ2 _
          split_ifs with h
          · exact hF ℓ1 ℓ2 d h
          · exact le_rfl
      _ = (2 : ℚ) ^ (4 - d.val) * G d := by
          rw [← Finset.sum_filter, Finset.sum_const, card_divergesAt, nsmul_eq_mul]
          push_cast; ring
  calc (∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 = ℓ2 then 0 else F ℓ1 ℓ2))
      = ∑ ℓ1 : Fin 32, ∑ d : Fin 5, ∑ ℓ2 : Fin 32, (if divergesAt d ℓ2 ℓ1 then F ℓ1 ℓ2 else 0) :=
        Finset.sum_congr rfl (fun ℓ1 _ => key ℓ1)
    _ ≤ ∑ _ℓ1 : Fin 32, ∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d :=
        Finset.sum_le_sum (fun ℓ1 _ => Finset.sum_le_sum (fun d _ => hcard ℓ1 d))
    _ = 32 * ∑ d : Fin 5, (2 : ℚ) ^ (4 - d.val) * G d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-! ### Butterfly mod-4 tree/leaf geometry (`Fin 32`, `Fin 16`, `Fin 4`) -/

/-- Butterfly group of a leaf or owner index. -/
def grp (w : ℕ) : Fin 4 := ⟨w % 4, Nat.mod_lt _ (by decide)⟩

/-- Layer-`0` `Fin 16` indices embedded into `Fin 32` (`Fin 16` subset preserving `mod 4`). -/
def fin16Set : Finset (Fin 32) := Finset.univ.filter (·.val < 16)

theorem card_fin16Set : fin16Set.card = 16 := by decide

theorem card_mod4_univ (g : Fin 4) : (Finset.univ.filter fun x : Fin 32 => x.val % 4 = g.val).card = 8 := by
  revert g; decide

theorem card_mod4_erase1 (ℓ : Fin 32) (g : Fin 4) :
    ((Finset.univ.erase ℓ).filter fun x : Fin 32 => x.val % 4 = g.val).card =
      if ℓ.val % 4 = g.val then 7 else 8 := by
  revert ℓ g; decide

theorem card_mod4_erase2_same (ℓ1 ℓ2 : Fin 32) (hne : ℓ1 ≠ ℓ2) (hmod : ℓ1.val % 4 = ℓ2.val % 4) :
    (((Finset.univ.erase ℓ1).erase ℓ2).filter fun x : Fin 32 => x.val % 4 = ℓ1.val % 4).card = 6 := by
  revert ℓ1 ℓ2 hne hmod; decide

theorem card_mod4_erase2_diff (ℓ1 ℓ2 : Fin 32) (hmod : ℓ1.val % 4 ≠ ℓ2.val % 4) :
    (((Finset.univ.erase ℓ1).erase ℓ2).filter fun x : Fin 32 => x.val % 4 = ℓ1.val % 4).card = 7 := by
  revert ℓ1 ℓ2 hmod; decide

theorem card_mod4_fin16_erase1 (u1 : Fin 16) (g : Fin 4) :
    ((fin16Set.erase ⟨u1.val, by omega⟩).filter fun x : Fin 32 => x.val % 4 = g.val).card =
      if u1.val % 4 = g.val then 3 else 4 := by
  revert u1 g; decide

theorem card_mod4_fin16_erase2 (u1 u2 : Fin 16) (hne : u1 ≠ u2) (g : Fin 4) :
    (((fin16Set.erase ⟨u1.val, by omega⟩).erase ⟨u2.val, by omega⟩).filter fun x : Fin 32 =>
        x.val % 4 = g.val).card =
      4 - (if u1.val % 4 = g.val then 1 else 0) - (if u2.val % 4 = g.val then 1 else 0) := by
  revert u1 u2 hne g; decide

/-- If two leaves diverge at depth `d ≥ 3`, their mod-4 groups differ. -/
theorem mod4_ne_of_divergesAt_ge3 {d : Fin 5} (hd : 3 ≤ d.val) {a b : Fin 32} (h : divergesAt d a b) :
    a.val % 4 ≠ b.val % 4 := by
  revert d hd a b h; decide

/-- If `a.val % 4 = b.val % 4` and `a ≠ b`, they diverge at `d < 3` and do not share a depth-3 prefix. -/
theorem not_sharesPrefix3_of_mod4_eq {a b : Fin 32} (hne : a ≠ b) (hmod : a.val % 4 = b.val % 4) :
    ¬ sharesPrefix 3 a b := by
  revert a b hne hmod; decide

/-- Outside `ℓ`'s depth-3 block, flipping the low 2 bits (`x ^^^ k` for `k < 4`) preserves `sharesPrefix j`
and `divergesAt d` for all `j ≤ 5`, `d : Fin 5`. -/
theorem sharesPrefix_xor_low2 {x ℓ : Fin 32} (hn : ¬ sharesPrefix 3 x ℓ) (k : Fin 4) (j : ℕ) (hj : j ≤ 5) :
    sharesPrefix j ⟨x.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) x.isLt (by omega)⟩ ℓ ↔
      sharesPrefix j x ℓ := by
  revert x ℓ hn k j hj; decide

theorem divergesAt_xor_low2 {x ℓ : Fin 32} (hn : ¬ sharesPrefix 3 x ℓ) (k : Fin 4) (d : Fin 5) :
    divergesAt d ⟨x.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) x.isLt (by omega)⟩ ℓ ↔
      divergesAt d x ℓ := by
  unfold divergesAt
  rw [sharesPrefix_xor_low2 hn k d.val (by omega), sharesPrefix_xor_low2 hn k (d.val + 1) (by omega)]

end ShrincsGolfCandidate.RhoB2
