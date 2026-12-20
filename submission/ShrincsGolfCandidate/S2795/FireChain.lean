-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.FireD

/-! # Firewall: the whole chain (`FireChain.lean`)

XOR with the target moves it to path 0. Then the steps of `FireR0`, `FireR1s`, `FireYs` and `FireD` add up to two inequalities between
means over targets: `x0_le` (rounds 0 and 1) and `x2_le` (later rounds). -/

namespace ShrincsGolfCandidate.S2795.Fire

open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

/-! ### Translation -/

theorem zt_self (t : Choice) : Zt (act t t) := ⟨Fin.ext (Nat.xor_self _), fun r => Fin.ext (Nat.xor_self _)⟩

theorem range_act {q : Nat} (s : Choice) (H : Fin q → Choice) : (Set.range fun i => act s (H i)) = act s '' Set.range H := by
  rw [← Set.range_comp]; rfl

/-! ### Adding up the steps -/

/-- A sibling number that no level asks for. -/
theorem St.skip {U c e0 e1 : Nat} {H : ι → Choice} (hc : c % 16 = 0 ∨ (32 ≤ c ∧ 8 ≤ c % 16)) (h : St U t c e0 e1 H) : St U t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    have h0 := not_blk_zero hb
    have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
    have e : pr c r x ↔ pr (c + 1) r x := by unfold pr; omega
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos (e.mp hp)]; exact h3
    · rw [if_neg hp] at h3; rw [if_neg fun x => hp (e.mpr x)]; exact h3

theorem add_up {A : Nat → ℚ} {c : ℚ} : ∀ n, (∀ i < n, A i ≤ A (i + 1) + c) → A 0 ≤ A n + n * c
  | 0, _ => by simp
  | n + 1, h => by
      have h1 := add_up n fun i hi => h i (by omega)
      have h2 := h n (by omega)
      push_cast; linarith

/-- Bounds on the products of prices at load `q`. -/
structure Pr (q : Nat) (b0 b1 b2 b : ℚ) : Prop where
  h0 : ∀ n : Fin 12 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 32 8 (n y) ≤ b0
  h1 : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 64 8 (n y) ≤ b1
  h2 : ∀ y0, ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price (decide (y ≠ y0)) true 64 8 (n y) ≤ b2
  h : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true true 64 8 (n y) ≤ b

def c0 (j q : Nat) (b0 b1 : ℚ) : ℚ := 15 * (455 * b0 * 512) + priceT j q 8 + priceT j q 4 + 14 * (b1 * 512) + q.descFactorial 7 / 512 ^ 7 * 1024
def c2 (q : Nat) (b : ℚ) : ℚ := 77 * (b * 512) + 11 * (q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (47 * 47))))

theorem Pr.pos {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b :=
  ⟨(prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h1 (fun _ => 0) (by simp)),
    (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h2 0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h (fun _ => 0) (by simp))⟩

/-- **Rounds 2 to 13.** -/
theorem late_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (ht : Zt t) (P : Pr q b0 b1 b2 b) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 1 H) ≤ pb (fun H : Fin q → Choice => SD (2 ^ j) t 13 H) +
      c2 q b * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) + 77 * f4b q := by
  have p := P.pos.2.2.2
  set B := pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) with hB
  have le : ∀ c, 32 ≤ c → pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t c 2 1 H) ≤ B := fun c hc => pb_mono fun H h => St.prev hc le_rfl le_rfl h
  have s1 := add_up (A := fun i => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i)) 2 1 H)) (c := 7 * (f4b q + b * 512 * B)) 11 fun i hi => by
    have a : pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i)) 2 1 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i) + 1) 2 1 H) :=
      pb_mono fun H h => h.skip (by omega)
    have m := add_up (A := fun k => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i) + 1 + k) 2 1 H)) (c := f4b q + b * 512 * B) 7 fun k hk => by
      have := stepY (j := j) (q := q) (m := 2 + i) (B := 1 + k) ht (by omega) (by omega) (by omega) P.h
      have h := mul_le_mul_of_nonneg_left (le (16 * (2 + i) + (1 + k) + 1) (by omega)) (by positivity : 0 ≤ b * 512)
      simp only [← Nat.add_assoc] at this h ⊢; linarith
    have z := add_up (A := fun k => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i) + 8 + k) 2 1 H)) (c := 0) 8 fun k hk => by
      rw [add_zero]; exact pb_mono fun H h => St.skip (c := 16 * (2 + i) + 8 + k) (by omega) h
    simp only [Nat.add_zero, Nat.cast_ofNat] at m z
    rw [show 16 * (2 + i) + 1 + 7 = 16 * (2 + i) + 8 by omega] at m
    rw [show 16 * (2 + i) + 8 + 8 = 16 * (2 + (i + 1)) by omega] at z
    linarith
  have s2 : pb (fun H : Fin q → Choice => St (2 ^ j) t 208 2 1 H) ≤ pb (fun H : Fin q → Choice => SD (2 ^ j) t 2 H) := pb_mono fun H h => ⟨h, fun r a b => by omega⟩
  have s3 := add_up (A := fun i => pb (fun H : Fin q → Choice => SD (2 ^ j) t (2 + i) H)) (c := q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (47 * 47))) * B) 11 fun i hi => by
    have := stepD (q := q) (m := 2 + i) hj ht (by omega) (by omega)
    have h : pb (fun H : Fin (q + 1) → Choice => SD (2 ^ j) t (2 + i + 1) H) ≤ B := (pb_mono fun H h => h.1).trans (le 208 (by omega))
    have h := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (47 * 47))))
    simp only [← Nat.add_assoc]; linarith
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, Nat.cast_ofNat] at s1 s3
  unfold c2
  linarith

/-! ### Means over targets -/

/-- Share of targets covered, but not directly. -/
noncomputable def gap (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t ∧ ¬ coveredD U S t then 1 else 0

theorem pb_eq {q : Nat} (P : (Fin q → Choice) → Prop) : pb P = umean (Fin q → Choice) fun H => if P H then 1 else 0 := by
  unfold pb cnt umean
  rw [sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) : (umean A fun a => umean B (f a)) = umean B fun b => umean A fun a => f a b := by
  unfold umean
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

end ShrincsGolfCandidate.S2795.Fire
