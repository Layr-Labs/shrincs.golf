import ShrincsGolfCandidate.S2795.FireD
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
variable {ι : Type*} {j : Nat} {t : Choice}
structure Pr (q : Nat) (b0 b1 b2 b : ℚ) : Prop where
  h0 : ∀ n : Fin 12 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 32 8 (n y) ≤ b0
  h1 : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 64 8 (n y) ≤ b1
  h2 : ∀ y0, ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price (decide (y ≠ y0)) true 64 8 (n y) ≤ b2
  h : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true true 64 8 (n y) ≤ b
def c0 (j q : Nat) (b0 b1 : ℚ) : ℚ := 15 * (455 * b0 * 512) + priceT j q 8 + priceT j q 4 + 14 * (b1 * 512) + q.descFactorial 7 / 512 ^ 7 * 1024
def cB (b2 : ℚ) : ℚ := 14 * (8 * b2 * (512 * 16 * 167))
def c2 (q : Nat) (b : ℚ) : ℚ := 77 * (b * 512) + 11 * (q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (47 * 47))))
theorem Pr.pos {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b :=
  ⟨(prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h1 (fun _ => 0) (by simp)),
    (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h2 0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h (fun _ => 0) (by simp))⟩
noncomputable def X0 (j q : Nat) : ℚ := umean Choice fun t => pb (fun H : Fin q → Choice => St (2 ^ j) (act t t) 0 0 0 H)
noncomputable def X2 (j q : Nat) : ℚ := umean Choice fun t => pb (fun H : Fin q → Choice => St (2 ^ j) (act t t) 32 2 1 H)
noncomputable def gap (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t ∧ ¬ coveredD U S t then 1 else 0
end ShrincsGolfCandidate.S2795.Fire
