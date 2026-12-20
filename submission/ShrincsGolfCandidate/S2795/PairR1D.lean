-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PairR1H
/-! Round 1, relation D (other `x mod 4`). -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem sub8 : ∀ l m : L16, m ≠ l → m ≠ l + 8 → ({m, m + 8} : Finset L16) ⊆ {l, l + 8}ᶜ := by decide

/-- Two targets with disjoint classes `S`, `S'` and common rest `C`: negative association in `C` only. -/
theorem neg5 {q : ℕ} {Y : Tab} (hY : YOk q Y) {S S' C : Finset I} (d1 : Disjoint S S') (d2 : Disjoint (S ∪ S') C) {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8)
    {κ : ℚ} (k0 : 0 ≤ κ) {x z : ℕ} (hx : x + S.card + C.card ≤ q) (hz : z + S'.card + C.card ≤ q) :
    umean (I → L16) (fun r => κ ^ hs S {m, m + 8} r * Zt Y S C l x r * (κ ^ hs S' {l, l + 8} r * Zt Y S' C m z r)) ≤
      umean (I → L16) (fun r => κ ^ hs S {m, m + 8} r * Zt Y S C l x r) * umean (I → L16) (fun r => κ ^ hs S' {l, l + 8} r * Zt Y S' C m z r) := by
  -- the counts of one class, and the mean over `C`
  let ct : Finset I → L16 → L16 → (I → L16) → ℕ × ℕ × ℕ := fun S l m r => (hs S {m, m + 8} r, hs S {l} r, hs S {l + 8} r)
  let ps : ℕ → ℕ × ℕ × ℕ → ℕ → ℚ := fun x a k => κ ^ a.1 * Y x a.2.1 (a.2.2 + k)
  let av : ℕ → L16 → ℕ × ℕ × ℕ → ℚ := fun x l a => umean (I → L16) fun r' => ps x a (hs C {l, l + 8} r')
  have cD : ∀ S l m, Dep S (ct S l m) := fun S l m r r' h => by simp only [ct, hs_dep S _ r r' h]
  have dS : Disjoint S C := disjoint_of_subset_left subset_union_left d2
  have dS' : Disjoint S' C := disjoint_of_subset_left subset_union_right d2
  have e1 : umean (I → L16) (fun r => κ ^ hs S {m, m + 8} r * Zt Y S C l x r) = umean (I → L16) fun r => av x l (ct S l m r) :=
    indep2 (cD S l m) (hs_dep C {l, l + 8}) dS (ps x)
  have e2 : umean (I → L16) (fun r => κ ^ hs S' {l, l + 8} r * Zt Y S' C m z r) = umean (I → L16) fun r => av z m (ct S' m l r) :=
    indep2 (cD S' m l) (hs_dep C {m, m + 8}) dS' (ps z)
  have e3 := indep2 (f := fun r => (ct S l m r, ct S' m l r)) (g := fun r => (hs C {l, l + 8} r, hs C {m, m + 8} r)) (S := S ∪ S') (T := C)
    (fun r r' h => by
      simp only [cD S l m r r' fun i hi => h i (mem_union_left _ hi), cD S' m l r r' fun i hi => h i (mem_union_right _ hi)])
    (fun r r' h => by simp only [hs_dep C _ r r' h]) d2 fun a k => ps x a.1 k.1 * ps z a.2 k.2
  rw [e1, e2, ← indep (S := S) (T := S') ((cD S l m).comp (av x l)) ((cD S' m l).comp (av z m)) d1]
  refine (le_of_eq e3).trans (umean_mono fun r => ?_)
  have up : ∀ (S : Finset I) (x : ℕ) (l m : L16) (P : Finset L16), x + S.card + C.card ≤ q → {l, l + 8} ⊆ P →
      Up P fun r' : I → L16 => ps x (ct S l m r) (hs C {l, l + 8} r') := fun S x l m P hq hP r' i a b hb => by
    have b1 := hs_le S {l, l + 8} r
    have b2 := hs_le C {l, l + 8} (update r' i a)
    rw [hs_pair] at b1
    exact mul_le_mul_of_nonneg_left (y_mono hY x le_rfl (Nat.add_le_add_left (hs_up C _ r' i a b fun h => hb (hP h)) _) (by simp only [ct]; omega)) (by positivity)
  exact na {l, l + 8} C ((hs_dep C _).comp _) ((hs_dep C _).comp _) (up S x l m _ hx subset_rfl) (up S' z m l _ hz (sub8 l m h1 h2))

end P512S
