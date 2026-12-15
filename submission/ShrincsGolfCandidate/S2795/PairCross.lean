-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.S2795.PairOld
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
namespace P512X
open Finset

/-- Number of signatures at leaf `l`. -/
def hits {α : Type*} [DecidableEq α] {n : ℕ} (r : Fin n → α) (l : α) : ℕ := ∑ i, if r i = l then 1 else 0

theorem hits_cons {α : Type*} [DecidableEq α] {n : ℕ} (a : α) (r : Fin n → α) (l : α) :
    hits (Fin.cons a r : Fin (n + 1) → α) l = hits r l + if a = l then 1 else 0 := by
  unfold hits; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; exact add_comm _ _

theorem sumCons {α : Type*} [Fintype α] {n : ℕ} (φ : (Fin (n + 1) → α) → ℚ) :
    ∑ r, φ r = ∑ a, ∑ r : Fin n → α, φ (Fin.cons a r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp, Fintype.sum_prod_type]; rfl

theorem sum_two {α : Type*} [Fintype α] [DecidableEq α] {l m : α} (h : l ≠ m) (f : α → ℚ) (c : ℚ)
    (hc : ∀ a, a ≠ l → a ≠ m → f a = c) : ∑ a, f a = f l + f m + ((Fintype.card α : ℚ) - 2) * c := by
  have hm : m ∈ univ.erase l := by simp [h.symm]
  rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ hm,
    sum_congr rfl (fun a ha => hc a (by simp at ha; tauto) (by simp at ha; tauto)), sum_const, nsmul_eq_mul,
    card_erase_of_mem hm, card_erase_of_mem (mem_univ l), card_univ]
  have : 2 ≤ Fintype.card α := by
    have := Finset.card_le_univ ({l, m} : Finset α); rwa [card_pair h] at this
  rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring

/-- Hit counts at two different leaves are negatively associated. -/
theorem hits_neg {α : Type*} [Fintype α] [DecidableEq α] {l m : α} (h : l ≠ m) (n : ℕ) :
    ∀ F G : ℕ → ℚ, Monotone F → Monotone G →
      (Fintype.card α : ℚ) ^ n * ∑ r : Fin n → α, F (hits r l) * G (hits r m) ≤
        (∑ r : Fin n → α, F (hits r l)) * ∑ r : Fin n → α, G (hits r m) := by
  induction n with
  | zero => intro F G _ _; simp [hits]
  | succ n ih =>
    intro F G hF hG
    set k : ℚ := (Fintype.card α : ℚ) with hk
    have hF1 : Monotone fun x => F (x + 1) := fun a b hab => hF (by omega)
    have hG1 : Monotone fun x => G (x + 1) := fun a b hab => hG (by omega)
    have i0 := ih F G hF hG
    have i1 := ih _ G hF1 hG
    have i2 := ih F _ hF hG1
    have k0 : 0 ≤ k := by positivity
    have k2 : 0 ≤ k - 2 := by
      have := Finset.card_le_univ ({l, m} : Finset α); rw [card_pair h] at this
      have : (2 : ℚ) ≤ k := by rw [hk]; exact_mod_cast this
      linarith
    have f1 : ∑ r : Fin n → α, F (hits r l) ≤ ∑ r : Fin n → α, F (hits r l + 1) :=
      sum_le_sum fun r _ => hF (by omega)
    have g1 : ∑ r : Fin n → α, G (hits r m) ≤ ∑ r : Fin n → α, G (hits r m + 1) :=
      sum_le_sum fun r _ => hG (by omega)
    have e0 : ∑ r : Fin (n + 1) → α, F (hits r l) * G (hits r m) =
        ∑ r : Fin n → α, F (hits r l + 1) * G (hits r m) + ∑ r : Fin n → α, F (hits r l) * G (hits r m + 1) +
          (k - 2) * ∑ r : Fin n → α, F (hits r l) * G (hits r m) := by
      rw [sumCons, sum_two h _ (∑ r : Fin n → α, F (hits r l) * G (hits r m))]
      · simp [hits_cons, h, h.symm, hk]
      · intro a h1 h2; simp [hits_cons, h1, h2]
    have e1 : ∑ r : Fin (n + 1) → α, F (hits r l) =
        ∑ r : Fin n → α, F (hits r l + 1) + (k - 1) * ∑ r : Fin n → α, F (hits r l) := by
      rw [sumCons, sum_two h _ (∑ r : Fin n → α, F (hits r l))]
      · simp [hits_cons, h.symm]; ring
      · intro a h1 h2; simp [hits_cons, h1]
    have e2 : ∑ r : Fin (n + 1) → α, G (hits r m) =
        ∑ r : Fin n → α, G (hits r m + 1) + (k - 1) * ∑ r : Fin n → α, G (hits r m) := by
      rw [sumCons, sum_two h _ (∑ r : Fin n → α, G (hits r m))]
      · simp [hits_cons, h]; ring
      · intro a h1 h2; simp [hits_cons, h2]
    rw [e0, e1, e2, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left i0 (mul_nonneg k0 k2), mul_le_mul_of_nonneg_left i1 k0,
      mul_le_mul_of_nonneg_left i2 k0, mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 g1)]

/-- One round, two targets in disjoint groups at different leaves `l`, `m`. `I`, `J` index the signatures in the classes of the first
and second target, `n` signatures are in neither. A signature of one target's classes that hits the other target's leaf costs `κ`. -/
theorem cross_step {α I J : Type*} [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {l m : α} (h : l ≠ m) (n : ℕ) (κ : ℚ) (hκ : 0 ≤ κ)
    (hI : (I → α) → ℕ) (hJ : (J → α) → ℕ) (P : (I → α) → ℚ) (Q : (J → α) → ℚ)
    (f : (I → α) → ℕ → ℚ) (g : (J → α) → ℕ → ℚ) (hP : ∀ r, 0 ≤ P r) (hQ : ∀ r, 0 ≤ Q r)
    (f0 : ∀ r k, 0 ≤ f r k) (g0 : ∀ r k, 0 ≤ g r k) (hf : ∀ r, Monotone (f r)) (hg : ∀ r, Monotone (g r))
    (f1 : ∀ r k, f r (k + 1) ≤ κ * f r k) (g1 : ∀ r k, g r (k + 1) ≤ κ * g r k) :
    (Fintype.card α : ℚ) ^ n * ∑ r : I → α, ∑ s : J → α, ∑ c : Fin n → α,
        P r * f r (hits c l + hJ s) * (Q s * g s (hits c m + hI r)) ≤
      (∑ r : I → α, P r * κ ^ hI r * ∑ c : Fin n → α, f r (hits c l)) *
        ∑ s : J → α, Q s * κ ^ hJ s * ∑ c : Fin n → α, g s (hits c m) := by
  have pw {u : ℕ → ℚ} (hu : ∀ k, u (k + 1) ≤ κ * u k) (a b : ℕ) : u (a + b) ≤ κ ^ b * u a := by
    induction b with
    | zero => simp
    | succ b ih => calc u (a + (b + 1)) ≤ κ * u (a + b) := hu _
        _ ≤ κ * (κ ^ b * u a) := mul_le_mul_of_nonneg_left ih hκ
        _ = κ ^ (b + 1) * u a := by ring
  rw [sum_mul_sum, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hw : 0 ≤ P r * κ ^ hI r * (Q s * κ ^ hJ s) := by have := hP r; have := hQ s; positivity
  calc _ ≤ (Fintype.card α : ℚ) ^ n * ∑ c : Fin n → α,
        P r * κ ^ hI r * (Q s * κ ^ hJ s) * (f r (hits c l) * g s (hits c m)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (by positivity)
        have a1 := pw (f1 r) (hits c l) (hJ s)
        have a2 := pw (g1 s) (hits c m) (hI r)
        have a3 := mul_le_mul a1 a2 (g0 _ _) (mul_nonneg (by positivity) (f0 _ _))
        calc _ = P r * Q s * (f r (hits c l + hJ s) * g s (hits c m + hI r)) := by ring
          _ ≤ P r * Q s * (κ ^ hJ s * f r (hits c l) * (κ ^ hI r * g s (hits c m))) :=
            mul_le_mul_of_nonneg_left a3 (mul_nonneg (hP r) (hQ s))
          _ = _ := by ring
    _ = P r * κ ^ hI r * (Q s * κ ^ hJ s) *
        ((Fintype.card α : ℚ) ^ n * ∑ c : Fin n → α, f r (hits c l) * g s (hits c m)) := by rw [← mul_sum]; ring
    _ ≤ P r * κ ^ hI r * (Q s * κ ^ hJ s) *
        ((∑ c : Fin n → α, f r (hits c l)) * ∑ c : Fin n → α, g s (hits c m)) :=
        mul_le_mul_of_nonneg_left (hits_neg h n _ _ (hf r) (hg s)) hw
    _ = _ := by ring
end P512X
