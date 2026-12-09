import ShrincsGolfCandidate.Match.SearchNode

/-! Exact law of the number of equal pairs of two uniform lists over `2 ^ b` residues: the generating function
at a natural number `q` satisfies a doubling recursion in `b`. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

/-- Generating function of the number of equal pairs, over all pairs of lists. -/
def pgf (q : ℕ) (R : Type*) [Fintype R] [DecidableEq R] (n m : ℕ) : ℕ :=
  ∑ f : Fin n → R, ∑ g : Fin m → R, q ^ cnt f g

/-- The same for `2 ^ b` residues, by recursion. -/
def zz (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, m => q ^ (n * m)
  | b + 1, n, m => ∑ a ∈ range (n + 1), ∑ i ∈ range (m + 1),
      n.choose a * m.choose i * (zz q b a i * zz q b (n - a) (m - i))

section
variable {R : Type*} [Fintype R] [DecidableEq R]

lemma pow_cnt (q : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) :
    q ^ cnt f g = ∏ i, ∏ j, if f i = g j then q else 1 := by
  unfold cnt
  rw [← Fintype.prod_prod_type' (f := fun i j => if f i = g j then q else 1), prod_ite]
  simp

/-- Sum over the first list. -/
lemma sum_left (q : ℕ) {n m : ℕ} (g : Fin m → R) :
    ∑ f : Fin n → R, q ^ cnt f g = (∑ r, ∏ j, if r = g j then q else 1) ^ n := by
  simp only [pow_cnt]
  rw [Fintype.sum_pow (fun r => ∏ j, if r = g j then q else 1) n]

/-- Sum over the second list. -/
lemma sum_right (q : ℕ) {n m : ℕ} (f : Fin n → R) :
    ∑ g : Fin m → R, q ^ cnt f g = (∑ r, ∏ i, if f i = r then q else 1) ^ m := by
  simp only [pow_cnt]
  rw [Fintype.sum_pow (fun r => ∏ i, if f i = r then q else 1) m]
  exact sum_congr rfl fun g _ => prod_comm

lemma pgf_congr (q : ℕ) {S : Type*} [Fintype S] [DecidableEq S] (e : R ≃ S) (n m : ℕ) :
    pgf q R n m = pgf q S n m := by
  unfold pgf
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun f => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun g => ?_
  simp [cnt]

theorem pgf_sum (q : ℕ) {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (n m : ℕ) :
    pgf q (A ⊕ B) n m = ∑ a ∈ range (n + 1), ∑ i ∈ range (m + 1),
      n.choose a * m.choose i * (pgf q A a i * pgf q B (n - a) (m - i)) := by
  have h1 : pgf q (A ⊕ B) n m = ∑ g : Fin m → A ⊕ B, ∑ a ∈ range (n + 1), n.choose a *
      ∑ u : Fin a → A, ∑ v : Fin (n - a) → B,
        ∏ j, ((∏ i, if Sum.inl (u i) = g j then q else 1) * ∏ i, if Sum.inr (v i) = g j then q else 1) := by
    unfold pgf
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_left, Fintype.sum_sum_type, add_pow]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_pow (fun r : A => ∏ j, if Sum.inl r = g j then q else 1) a,
      Fintype.sum_pow (fun r : B => ∏ j, if Sum.inr r = g j then q else 1) (n - a), sum_mul_sum, mul_comm]
    simp only [Nat.cast_id]
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib, prod_comm, prod_comm (s := (univ : Finset (Fin (n - a))))]
  rw [h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, sum_comm]
  have h2 : ∀ u : Fin a → A, ∑ g : Fin m → A ⊕ B, ∑ v : Fin (n - a) → B,
        ∏ j, ((∏ i, if Sum.inl (u i) = g j then q else 1) * ∏ i, if Sum.inr (v i) = g j then q else 1)
      = ∑ v : Fin (n - a) → B, ∑ i ∈ range (m + 1),
        m.choose i * ((∑ g : Fin i → A, q ^ cnt u g) * ∑ g : Fin (m - i) → B, q ^ cnt v g) := by
    intro u
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← Fintype.sum_pow (fun r : A ⊕ B =>
      (∏ i, if Sum.inl (u i) = r then q else 1) * ∏ i, if Sum.inr (v i) = r then q else 1) m,
      Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, prod_const_one, mul_one, one_mul]
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_right, sum_right, mul_comm]; rfl
  rw [sum_congr rfl fun u _ => h2 u]
  have h3 : ∀ u : Fin a → A, (∑ v : Fin (n - a) → B, ∑ i ∈ range (m + 1),
        m.choose i * ((∑ g : Fin i → A, q ^ cnt u g) * ∑ g : Fin (m - i) → B, q ^ cnt v g))
      = ∑ i ∈ range (m + 1), m.choose i * ((∑ g : Fin i → A, q ^ cnt u g) * pgf q B (n - a) (m - i)) := by
    intro u
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, ← mul_sum]; rfl
  rw [sum_congr rfl fun u _ => h3 u, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← sum_mul, mul_assoc]; rfl

/-- The recursion gives the generating function. -/
theorem pgf_eq (q : ℕ) : ∀ (b n m : ℕ), pgf q (Fin (2 ^ b)) n m = zz q b n m
  | 0, n, m => by
    have : ∀ (f : Fin n → Fin (2 ^ 0)) (g : Fin m → Fin (2 ^ 0)), cnt f g = n * m := by
      intro f g
      have : ∀ x y : Fin (2 ^ 0), x = y := fun x y => Subsingleton.elim (α := Fin 1) x y
      unfold cnt
      rw [filter_true_of_mem fun p _ => this _ _]; simp
    simp [pgf, this, zz]
  | b + 1, n, m => by
    have e : Fin (2 ^ (b + 1)) ≃ Fin (2 ^ b) ⊕ Fin (2 ^ b) :=
      (finCongr (by rw [pow_succ]; omega)).trans finSumFinEquiv.symm
    rw [pgf_congr q e, pgf_sum]
    simp only [pgf_eq q b, zz]

/-- Pairs of lists with exactly `k` equal pairs. -/
def num (R : Type*) [Fintype R] [DecidableEq R] (n m k : ℕ) : ℕ :=
  #{p : (Fin n → R) × (Fin m → R) | cnt p.1 p.2 = k}

lemma num_le (n m k : ℕ) : num R n m k ≤ Fintype.card R ^ (n + m) := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  simp [pow_add]

lemma cnt_lt {n m : ℕ} (f : Fin n → R) (g : Fin m → R) : cnt f g < n * m + 1 :=
  Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))

/-- Coefficients of the generating function. -/
lemma pgf_num (q n m : ℕ) : pgf q R n m = ∑ k ∈ range (n * m + 1), num R n m k * q ^ k := by
  unfold pgf num
  rw [← Fintype.sum_prod_type' (f := fun f g => q ^ cnt f g),
    ← sum_fiberwise_of_maps_to (t := range (n * m + 1)) (g := fun p : (Fin n → R) × (Fin m → R) => cnt p.1 p.2)
      fun p _ => mem_range.2 (cnt_lt _ _)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (g := fun _ => q ^ k) fun p hp => by rw [(mem_filter.1 hp).2], sum_const, smul_eq_mul]

/-- The chance of fewer than `T` pairs. -/
theorem pT_num (n m T : ℕ) :
    pT R n m T = (∑ k ∈ range T, num R n m k : ℕ) / (Fintype.card R : ℝ) ^ (n + m) := by
  unfold pT
  rw [pr_card]
  congr 1
  · norm_cast
    rw [card_eq_sum_card_fiberwise (f := fun p : (Fin n → R) × (Fin m → R) => cnt p.1 p.2) (t := range T)
      fun p hp => by simpa using hp]
    refine sum_congr rfl fun k hk => ?_
    unfold num
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [h]; exact mem_range.1 hk
  · simp [pow_add]

end
end ShrincsGolfCandidate.Match
