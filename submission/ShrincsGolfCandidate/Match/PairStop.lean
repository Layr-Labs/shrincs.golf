import ShrincsGolfCandidate.Match.PairLaw

/-! Two lists grow in turn, the left one first, until they hold `T` equal pairs or `N` entries in total. The law
of the number of entries follows from the law of the number of pairs at fixed lengths. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Pair

section
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Equal pairs among the first `t` entries. -/
def cntP {n m : ℕ} (t : ℕ) (f : Fin n → R) (g : Fin m → R) : ℕ :=
  #{p : Fin n × Fin m | (p.1.1 < (t + 1) / 2 ∧ p.2.1 < t / 2) ∧ f p.1 = g p.2}

/-- Entries used: the number of lengths below `N` with fewer than `T` pairs. -/
def used (N T : ℕ) (p : (Fin ((N + 1) / 2) → R) × (Fin (N / 2) → R)) : ℕ :=
  #{t ∈ range N | cntP t p.1 p.2 < T}

omit [Fintype R] in
lemma cntP_mono {n m : ℕ} {s t : ℕ} (h : s ≤ t) (f : Fin n → R) (g : Fin m → R) : cntP s f g ≤ cntP t f g := by
  refine card_le_card fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

omit [Fintype R] in
/-- `used` is the stopping time: more than `t` entries are used iff the first `t` hold fewer than `T` pairs. -/
theorem lt_used {N T t : ℕ} (p : (Fin ((N + 1) / 2) → R) × (Fin (N / 2) → R)) :
    t < used N T p ↔ t < N ∧ cntP t p.1 p.2 < T := by
  set S : Finset ℕ := {t ∈ range N | cntP t p.1 p.2 < T} with hS
  have hm : ∀ t, t ∈ S ↔ t < N ∧ cntP t p.1 p.2 < T := fun t => by simp [hS]
  have down : ∀ s t, s ≤ t → t ∈ S → s ∈ S := fun s t h ht => by
    rw [hm] at ht ⊢
    exact ⟨by omega, (cntP_mono h _ _).trans_lt ht.2⟩
  rw [← hm]
  change t < #S ↔ _
  constructor
  · intro h
    by_contra ht
    have : S ⊆ range t := fun s hs => mem_range.2 (by
      by_contra h'
      exact ht (down t s (by omega) hs))
    have := card_le_card this
    rw [card_range] at this; omega
  · intro ht
    have : range (t + 1) ⊆ S := fun s hs => down s t (by rw [mem_range] at hs; omega) ht
    have := card_le_card this
    rw [card_range] at this; omega

omit [Fintype R] in
lemma cntP_eq {n m t : ℕ} (hn : (t + 1) / 2 ≤ n) (hm : t / 2 ≤ m) (f : Fin n → R) (g : Fin m → R) :
    cntP t f g = cnt (fun i => f (Fin.castLE hn i)) (fun j => g (Fin.castLE hm j)) := by
  unfold cntP cnt
  symm
  refine card_bij (fun p _ => (Fin.castLE hn p.1, Fin.castLE hm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨⟨p.1.2, p.2.2⟩, hp⟩
  · intro p _ q _ h
    simpa [Prod.ext_iff, Fin.ext_iff] using h
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact ⟨(⟨p.1.1, hp.1.1⟩, ⟨p.2.1, hp.1.2⟩), by simpa using hp.2, rfl⟩

lemma ex_pre [Nonempty R] {k n : ℕ} (h : k ≤ n) (F : (Fin k → R) → ℝ) :
    𝔼 f : Fin n → R, F (fun i => f (Fin.castLE h i)) = 𝔼 f, F f :=
  ex_pull (V := R) id (fun r => by simp [filter_eq']) _ (Fin.castLE_injective h) F

/-- The first `t` entries of longer lists follow the law at length `t`. -/
lemma pr_cntP [Nonempty R] {n m t T : ℕ} (hn : (t + 1) / 2 ≤ n) (hm : t / 2 ≤ m) :
    pr (fun p : (Fin n → R) × (Fin m → R) => cntP t p.1 p.2 < T) = pT R ((t + 1) / 2) (t / 2) T := by
  unfold pT pr
  rw [ex_prod, ex_prod]
  simp only [cntP_eq hn hm]
  rw [← ex_pre hn]
  refine expect_congr rfl fun f _ => ?_
  convert ex_pre hm fun g => if cnt (fun i => f (Fin.castLE hn i)) g < T then (1 : ℝ) else 0

/-- Tail of the number of entries. -/
theorem pr_used [Nonempty R] {N T t : ℕ} (ht : t < N) :
    pr (fun p => t < used (R := R) N T p) = pT R ((t + 1) / 2) (t / 2) T := by
  rw [← pr_cntP (n := (N + 1) / 2) (m := N / 2) (by omega) (by omega)]
  exact pr_congr fun p => by rw [lt_used]; simp [ht]

/-- Mean of any function of the number of entries, such as an exponential cost. -/
theorem ex_used [Nonempty R] (N T : ℕ) (G : ℕ → ℝ) :
    𝔼 p, G (used (R := R) N T p) = G 0 + ∑ t ∈ range N, (G (t + 1) - G t) * pT R ((t + 1) / 2) (t / 2) T := by
  classical
  have h : ∀ p, G (used (R := R) N T p)
      = G 0 + ∑ t ∈ range N, (G (t + 1) - G t) * if t < used N T p then (1 : ℝ) else 0 := by
    intro p
    have hu : used N T p ≤ N := (card_filter_le _ _).trans (by simp)
    have : ∑ t ∈ range N, (G (t + 1) - G t) * (if t < used N T p then (1 : ℝ) else 0)
        = ∑ t ∈ range (used N T p), (G (t + 1) - G t) := by
      rw [← sum_subset (range_subset_range.2 hu) fun t _ ht => by
        rw [if_neg (by simpa using ht), mul_zero]]
      exact sum_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht), mul_one]
    rw [this, sum_range_sub]; ring
  simp only [h]
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_expect, ← pr_used (mem_range.1 ht)]
  congr 1
  unfold pr
  exact expect_congr rfl fun p _ => by congr

/-- With upper bounds `q` for the pair law and a growing `G`. -/
theorem ex_used_le [Nonempty R] (N T : ℕ) (G q : ℕ → ℝ) (hG : Monotone G)
    (hq : ∀ t < N, pT R ((t + 1) / 2) (t / 2) T ≤ q t) :
    𝔼 p, G (used (R := R) N T p) ≤ G 0 + ∑ t ∈ range N, (G (t + 1) - G t) * q t := by
  rw [ex_used]
  gcongr with t ht
  · exact sub_nonneg.2 (hG (Nat.le_succ t))
  · exact hq t (mem_range.1 ht)

lemma pT_congr {S : Type*} [Fintype S] [DecidableEq S] (h : Fintype.card R = Fintype.card S) (n m T : ℕ) :
    pT R n m T = pT S n m T := by
  have e := Fintype.equivOfCardEq h
  refine Eq.trans ?_ (pr_equiv ((Equiv.arrowCongr (Equiv.refl (Fin n)) e).prodCongr (Equiv.arrowCongr (Equiv.refl (Fin m)) e))
    (fun p : (Fin n → S) × (Fin m → S) => cnt p.1 p.2 < T))
  exact pr_congr fun p => by simp [cnt]

end
end ShrincsGolfCandidate.Match.Pair
