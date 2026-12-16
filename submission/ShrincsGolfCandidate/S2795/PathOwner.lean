-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathLawC
/-! # Rounds 0 and 1 in terms of owners, and the start (`PathOwner.lean`) -/
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_congr)

section
variable {I : Type} [Fintype I] [DecidableEq I]
/-- Signatures whose owner agrees with `t` modulo `k`. -/
def cm (k : ℕ) (p : I → ℕ) (t : ℕ) : Finset I := univ.filter fun i => p i % k = t % k
/-- Owner of the next round. -/
def nx (o : ℕ) (x : L16) : ℕ := (o * 16 + x.val) % 512

theorem hs_split {G L : Finset I} (h : G ⊆ L) (P : Finset L16) (r : I → L16) : hs L P r = hs G P r + hs (L \ G) P r := by
  unfold hs
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union, union_sdiff_of_subset h]

/-- **Next state**: sizes of the next owner, group and low-bit class; `g`, `c`: group and class now; `g'`, `c'`: next. -/
theorem state_next {mo g c g' c' : ℕ} (hgc : c ∣ g) (n : ∀ (o t : ℕ) (x l : L16), (nx o x % 512 = nx t l % 512 ↔ o % g = t % g ∧ x = l) ∧
    (nx o x % g' = nx t l % g' ↔ o % c = t % c ∧ x = l) ∧ (nx o x % c' = nx t l % c' ↔ x ∈ ({l} ∪ Ex mo l : Finset L16)))
    (p : I → ℕ) (t : ℕ) (r : I → L16) (l : L16) :
    (cm 512 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm g p t) {l} r ∧
    (cm g' (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm g p t) {l} r + hs (cm c p t \ cm g p t) {l} r ∧
    (cm c' (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm g p t) {l} r + hs (cm c p t \ cm g p t) {l} r +
      (hs (cm g p t) (Ex mo l) r + hs (cm c p t \ cm g p t) (Ex mo l) r + hs (cm c p t)ᶜ ({l} ∪ Ex mo l) r) := by
  have sub : cm g p t ⊆ cm c p t := fun i hi => by
    simp only [cm, mem_filter, mem_univ, true_and] at hi ⊢
    rw [← Nat.mod_mod_of_dvd (p i) hgc, hi, Nat.mod_mod_of_dvd t hgc]
  refine ⟨?_, ?_, ?_⟩
  · unfold hs; congr 1; ext i; simp only [cm, mem_filter, mem_univ, true_and, mem_singleton]; exact (n (p i) t (r i) l).1
  · rw [← hs_split sub]; unfold hs; congr 1; ext i; simp only [cm, mem_filter, mem_univ, true_and, mem_singleton]; exact (n (p i) t (r i) l).2.1
  · have e : (cm c' (fun i => nx (p i) (r i)) (nx t l)).card = hs univ ({l} ∪ Ex mo l) r := by
      unfold hs; congr 1; ext i; simp only [cm, mem_filter, mem_univ, true_and]; exact (n (p i) t (r i) l).2.2
    rw [e, hs_split (subset_univ (cm c p t)), ← compl_eq_univ_sdiff, hs_split sub, hs_leaf (not_Ex mo l), hs_leaf (not_Ex mo l)]; ring

/-- Round 1 (group `% 32`, class `% 4`) to round 2 (`% 64`, `% 8`). -/
theorem state1 (p : I → ℕ) (t : ℕ) (r : I → L16) (l : L16) :
    (cm 512 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm 32 p t) {l} r ∧
    (cm 64 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm 32 p t) {l} r + hs (cm 4 p t \ cm 32 p t) {l} r ∧
    (cm 8 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm 32 p t) {l} r + hs (cm 4 p t \ cm 32 p t) {l} r +
      (hs (cm 32 p t) (Ex 8 l) r + hs (cm 4 p t \ cm 32 p t) (Ex 8 l) r + hs (cm 4 p t)ᶜ ({l} ∪ Ex 8 l) r) := state_next (mo := 8) (g := 32) (c := 4) (g' := 64) (c' := 8) (by norm_num)
  (fun o t x l => ⟨by rw [nx, nx, Nat.mod_mod, Nat.mod_mod]; exact (next1 o t x l).1, (next1 o t x l).2⟩) p t r l
/-- Round 0 (group `% 32`, class `% 2`) to round 1 (`% 32`, `% 4`). -/
theorem state0 (p : I → ℕ) (t : ℕ) (r : I → L16) (l : L16) :
    (cm 512 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm 32 p t) {l} r ∧
    (cm 32 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm 32 p t) {l} r + hs (cm 2 p t \ cm 32 p t) {l} r ∧
    (cm 4 (fun i => nx (p i) (r i)) (nx t l)).card = hs (cm 32 p t) {l} r + hs (cm 2 p t \ cm 32 p t) {l} r +
      (hs (cm 32 p t) (Ex 4 l) r + hs (cm 2 p t \ cm 32 p t) (Ex 4 l) r + hs (cm 2 p t)ᶜ ({l} ∪ Ex 4 l) r) := state_next (mo := 4) (g := 32) (c := 2) (g' := 32) (c' := 4) (by norm_num)
  (fun o t x l => ⟨by rw [nx, nx, Nat.mod_mod, Nat.mod_mod]; exact (next0 o t x l).1, (next0 o t x l).2⟩) p t r l

theorem start_gen {U : ℕ} [NeZero U] (a b : ℕ) (t : Fin U) (F : ℕ → ℕ → ℚ)
    (ha : (univ.filter fun o : Fin U => o.val % 32 = t.val % 32).card = a) (hb : (univ.filter fun o : Fin U => o.val % 2 = t.val % 2 ∧ o.val % 32 ≠ t.val % 32).card = b) :
    umean (I → Fin U) (fun p => F (cm 32 (fun i => (p i).val) t.val).card (cm 2 (fun i => (p i).val) t.val \ cm 32 (fun i => (p i).val) t.val).card) =
      ((TP ((a : ℚ) / U) (b / U) (((U : ℚ) - a - b) / U))^[Fintype.card I] F) 0 0 := by
  have := peel (I := I) (A := Fin U) (P := univ.filter fun o : Fin U => o.val % 32 = t.val % 32) (Q := univ.filter fun o : Fin U => o.val % 2 = t.val % 2 ∧ o.val % 32 ≠ t.val % 32)
    (by rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2) univ (fun _ => F) (fun _ _ _ _ => rfl)
  rw [ha, hb, Fintype.card_fin, card_univ, ShrincsGolfCandidate.M167_2832.OccFirewall.umean_const] at this
  rw [← this]
  refine umean_congr fun p => ?_
  congr 1
  · unfold hs cm; congr 1; ext i; simp
  · unfold hs cm; congr 1; ext i; simp
/-- **Start**: sizes of the target's group and of the rest of its parity class for 16, 32 and 64 first owners. -/
theorem start16 (t : Fin 16) (F : ℕ → ℕ → ℚ) :
    umean (I → Fin 16) (fun p => F (cm 32 (fun i => (p i).val) t.val).card (cm 2 (fun i => (p i).val) t.val \ cm 32 (fun i => (p i).val) t.val).card) =
      ((TP (((1 : ℕ) : ℚ) / (16 : ℕ)) ((7 : ℕ) / (16 : ℕ)) (((16 : ℕ) - (1 : ℕ) - (7 : ℕ)) / (16 : ℕ)))^[Fintype.card I] F) 0 0 := start_gen (I := I) 1 7 t F (by revert t; decide +kernel) (by revert t; decide +kernel)
theorem start32 (t : Fin 32) (F : ℕ → ℕ → ℚ) :
    umean (I → Fin 32) (fun p => F (cm 32 (fun i => (p i).val) t.val).card (cm 2 (fun i => (p i).val) t.val \ cm 32 (fun i => (p i).val) t.val).card) =
      ((TP (((1 : ℕ) : ℚ) / (32 : ℕ)) ((15 : ℕ) / (32 : ℕ)) (((32 : ℕ) - (1 : ℕ) - (15 : ℕ)) / (32 : ℕ)))^[Fintype.card I] F) 0 0 := start_gen (I := I) 1 15 t F (by revert t; decide +kernel) (by revert t; decide +kernel)
theorem start64 (t : Fin 64) (F : ℕ → ℕ → ℚ) :
    umean (I → Fin 64) (fun p => F (cm 32 (fun i => (p i).val) t.val).card (cm 2 (fun i => (p i).val) t.val \ cm 32 (fun i => (p i).val) t.val).card) =
      ((TP (((2 : ℕ) : ℚ) / (64 : ℕ)) ((30 : ℕ) / (64 : ℕ)) (((64 : ℕ) - (2 : ℕ) - (30 : ℕ)) / (64 : ℕ)))^[Fintype.card I] F) 0 0 := start_gen (I := I) 2 30 t F (by revert t; decide +kernel) (by revert t; decide +kernel)
end
end P512E
