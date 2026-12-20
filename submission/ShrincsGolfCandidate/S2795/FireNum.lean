-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.FireChain
import ShrincsGolfCandidate.S2795.FireTab
import ShrincsGolfCandidate.S2795.Targets
import Mathlib.Tactic.FinCases

/-! # Firewall: numbers (`FireNum.lean`)

The two inequalities of `FireChain` are solved from load 104 (where 1 is the bound) down to 0. -/

namespace ShrincsGolfCandidate.S2795.Fire

open ShrincsGolfCandidate.S2795
open Finset

set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

def rt (q i : Nat) : Nat := Sheet.at2 rowT q i
def rho (r : Nat) : ℚ := (r : ℚ) / 1024
def alp (a : Nat) : ℚ := (a : ℚ) / 2 ^ 60

def b0 (q : Nat) : ℚ := alp (rt q 1) ^ 12 * rho (rt q 0) ^ q
def b1 (q : Nat) : ℚ := alp (rt q 3) ^ 8 * rho (rt q 2) ^ q
def b (q : Nat) : ℚ := alp (rt q 5) ^ 8 * rho (rt q 4) ^ q
def b2 (q : Nat) : ℚ := alp (rt q 8) * alp (rt q 7) ^ 7 * rho (rt q 6) ^ q

/-- `x / y ≤ a * rho^n` in natural numbers. -/
def tanN (x y a r n : Nat) : Bool := Nat.ble (x * (2 ^ 60 * 1024 ^ n)) (a * r ^ n * y)
def c5 (n : Nat) : Nat := n.descFactorial 5 / 120
def okP (q : Nat) : Bool := (Nat.ble 1024 (rt q 0) && Nat.ble 1024 (rt q 2) && Nat.ble 1024 (rt q 4) && Nat.ble 1024 (rt q 6)) && (List.range (q + 1)).all fun n =>
  tanN n 32 (rt q 1) (rt q 0) n && tanN n 64 (rt q 3) (rt q 2) n && tanN (n * 32768 + 64 * c5 n) 2097152 (rt q 5) (rt q 4) n &&
    tanN (n * 32768 + 64 * c5 n) 2097152 (rt q 7) (rt q 6) n && tanN (c5 n) 32768 (rt q 8) (rt q 6) n

theorem okP_all : (List.range 104).all okP = true := by decide +kernel

theorem tanN_le {x y a r n : Nat} (hy : 0 < y) (h : tanN x y a r n = true) : (x : ℚ) / y ≤ alp a * rho r ^ n := by
  have h1 : ((x * (2 ^ 60 * 1024 ^ n) : Nat) : ℚ) ≤ (a * r ^ n * y : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  unfold alp rho
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hy' (by positivity)]
  push_cast at h1; exact h1

theorem c5_eq (n : Nat) : n.choose 5 = c5 n := Nat.choose_eq_descFactorial_div_factorial n 5
theorem price_tt (n : Nat) : price true true 64 8 n = ((n * 32768 + 64 * c5 n : Nat) : ℚ) / (2097152 : Nat) := by
  unfold price; rw [c5_eq]; push_cast; simp only [if_true]; ring
theorem price_ft (n : Nat) : price false true 64 8 n = (c5 n : ℚ) / (32768 : Nat) := by
  unfold price; rw [c5_eq]; simp; norm_num
theorem price_tf (d n : Nat) : price true false d 8 n = (n : ℚ) / d := by unfold price; simp

theorem prOk {q : Nat} (hq : q < 104) : Pr q (b0 q) (b1 q) (b2 q) (b q) := by
  have h := List.all_eq_true.mp okP_all q (List.mem_range.mpr hq)
  unfold okP at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, h⟩ := h
  have rr : ∀ r, Nat.ble 1024 r = true → 1 ≤ rho r := fun r h => by
    unfold rho; rw [le_div_iff₀ (by norm_num), one_mul]; exact_mod_cast Nat.le_of_ble_eq_true h
  have al : ∀ a, 0 ≤ alp a := fun a => by unfold alp; positivity
  have pn := price_nonneg
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun y0 n hn => ?_, fun n hn => ?_⟩
  · refine (tan_le (fun _ => price true false 32 8) (fun _ => alp (rt q 1)) (rho (rt q 0)) (rr _ r0) (fun _ => al _) (fun _ => pn _ _ _ _) (fun _ m hm => ?_) n hn).trans (le_of_eq ?_)
    · rw [price_tf]; exact tanN_le (by decide) (h m (by omega)).1.1.1.1
    · rw [prod_const, card_univ, Fintype.card_fin]; rfl
  · refine (tan_le (fun _ => price true false 64 8) (fun _ => alp (rt q 3)) (rho (rt q 2)) (rr _ r1) (fun _ => al _) (fun _ => pn _ _ _ _) (fun _ m hm => ?_) n hn).trans (le_of_eq ?_)
    · rw [price_tf]; exact tanN_le (by decide) (h m (by omega)).1.1.1.2
    · rw [prod_const, card_univ, Fintype.card_fin]; rfl
  · refine (tan_le (fun y => price (decide (y ≠ y0)) true 64 8) (fun y => if y = y0 then alp (rt q 8) else alp (rt q 7)) (rho (rt q 6)) (rr _ r3)
      (fun y => by split_ifs <;> exact al _) (fun _ => pn _ _ _ _) (fun y m hm => ?_) n hn).trans (le_of_eq ?_)
    · by_cases hy : y = y0
      · rw [if_pos hy, decide_eq_false (not_not.mpr hy), price_ft]; exact tanN_le (by decide) (h m (by omega)).2
      · rw [if_neg hy, decide_eq_true hy, price_tt]; exact tanN_le (by decide) (h m (by omega)).1.2
    · unfold b2; congr 1
      rw [← mul_prod_erase univ _ (mem_univ y0), if_pos rfl, prod_congr rfl fun y hy => if_neg (ne_of_mem_erase hy), prod_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
  · refine (tan_le (fun _ => price true true 64 8) (fun _ => alp (rt q 5)) (rho (rt q 4)) (rr _ r2) (fun _ => al _) (fun _ => pn _ _ _ _) (fun _ m hm => ?_) n hn).trans (le_of_eq ?_)
    · rw [price_tt]; exact tanN_le (by decide) (h m (by omega)).1.1.2
    · rw [prod_const, card_univ, Fintype.card_fin]; rfl

/-! ### The recursion -/

/-- Mean bound per load, over `2^200`. -/
def mN (k i : Nat) : Nat := if i ≤ 64 then Sheet.at2 Sheet.Mt k i else if i ≤ 80 then Sheet.at2 Sheet.Mf k 0 else if i ≤ 96 then Sheet.at2 Sheet.Mf k 1 else Sheet.at2 Sheet.Mf k 2
def tN (k q : Nat) : ℚ := (Sheet.at2 tabN k q : ℚ) / 2 ^ 300
def t0 (k q : Nat) : ℚ := min 1 ((mN k q : ℚ) / 2 ^ 200 + tN k q)

/-- **Gap per load.** -/
def gB (k q : Nat) : ℚ := if q < 104 then tN k q else 1

end ShrincsGolfCandidate.S2795.Fire
