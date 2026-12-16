-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchNode

/-! Equal pairs of uniform lists. For `2 ^ b` residues the generating function
at a natural number `q` satisfies a doubling recursion in `b`. For arbitrary bucket counts,
`Pair.mass_signed` handles a finite per-bucket load limit and a general test on the degree. -/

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

namespace ShrincsGolfCandidate.Match.Pair

/-! Count labelled allocations with at most L labels of each kind per bucket.
The test function is arbitrary so the same recurrence computes the total,
a single coefficient, or the low digits of the packed polynomial. -/

abbrev Law := ℕ → ℕ → (ℕ → ℕ) → ℕ

def bucketStep (L : ℕ) (w : ℕ → ℕ → ℕ) (A : Law) : Law := fun n m f =>
  ∑ i ∈ range (L + 1), ∑ j ∈ range (L + 1),
    n.choose i * m.choose j * w i j * A (n-i) (m-j) (fun d => f (i*j + d))

def mass (L : ℕ) : ℕ → Law
  | 0 => fun n m f => if n + m = 0 then f 0 else 0
  | c + 1 => bucketStep L (fun _ _ => 1) (mass L c)

private lemma swap_choose (n i j : ℕ) :
    n.choose i * (n-i).choose j = n.choose j * (n-j).choose i := by
  have a := Nat.choose_mul (n := n) (show i ≤ i+j by omega)
  have b := Nat.choose_mul (n := n) (show j ≤ i+j by omega)
  rw [Nat.add_sub_cancel_left] at a
  rw [Nat.add_sub_cancel] at b
  rw [← a, ← b, ← Nat.choose_symm (show i ≤ i+j by omega), Nat.add_sub_cancel_left]

/-- Exchange two labelled buckets before processing the rest. -/
lemma step_swap (L : ℕ) (u v : ℕ → ℕ → ℕ) (A : Law) :
    bucketStep L u (bucketStep L v A) = bucketStep L v (bucketStep L u A) := by
  funext n m f
  simp only [bucketStep, mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.sub_right_comm n i a, Nat.sub_right_comm m j b,
    show (fun d => f (i*j + (a*b + d))) = (fun d => f (a*b + (i*j + d))) by
      funext d; rw [add_left_comm]]
  generalize A _ _ _ = x
  linear_combination
    m.choose j * (m-j).choose b * u i j * v a b * x * swap_choose n i a +
    n.choose a * (n-a).choose i * u i j * v a b * x * swap_choose m j b

def mark (A : Law) : Law := fun n m f => (n+m) * A n m f

lemma mark_step (L : ℕ) (A : Law) (n m : ℕ) (f : ℕ → ℕ) :
    mark (bucketStep L (fun _ _ => 1) A) n m f =
      bucketStep L Nat.add A n m f + bucketStep L (fun _ _ => 1) (mark A) n m f := by
  simp only [mark, bucketStep, mul_sum, ← sum_add_distrib, mul_one, Nat.add_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : n < i
  · simp [Nat.choose_eq_zero_of_lt hi]
  by_cases hj : m < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  have e : n + m = i + j + ((n-i)+(m-j)) := by omega
  conv_lhs => rw [e]
  ring1

lemma mass_succ (L c : ℕ) : mass L (c+1) = bucketStep L (fun _ _ => 1) (mass L c) := rfl

lemma mark_mass (L c : ℕ) (n m : ℕ) (f : ℕ → ℕ) :
    mark (mass L (c+1)) n m f = (c+1) * bucketStep L Nat.add (mass L c) n m f := by
  induction c generalizing n m f with
  | zero =>
    have e : mark (mass L 0) = fun _ _ _ => 0 := by
      funext n m f
      simp only [mark, mass]
      split <;> simp_all
    rw [mass_succ, mark_step, e]
    simp [bucketStep]
  | succ c ih =>
    rw [mass_succ L (c+1), mark_step]
    have h : bucketStep L (fun _ _ => 1) (mark (mass L (c+1))) n m f =
        (c+1) * bucketStep L (fun _ _ => 1) (bucketStep L Nat.add (mass L c)) n m f := by
      simp only [bucketStep, ih, mul_sum]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [h, step_swap, ← mass_succ]; ring1

/-- Euler recurrence with signed weights. The test is applied before the
multiplication, so even the last retained digit participates in exact division. -/
theorem mass_signed (L c n m : ℕ) (f : ℕ → ℕ) :
    ((n:ℤ)+m) * mass L c n m f =
      ∑ i ∈ range (L+1), ∑ j ∈ range (L+1),
        if i+j = 0 then (0:ℤ) else
          ((c+1:ℤ) * (i+j:ℕ) - (n+m:ℕ)) * n.choose i * m.choose j *
            mass L c (n-i) (m-j) (fun d => f (i*j + d)) := by
  let t (i j : ℕ) := n.choose i * m.choose j *
    mass L c (n-i) (m-j) (fun d => f (i*j+d))
  have h : ((n:ℤ)+m) * (∑ i ∈ range (L+1), ∑ j ∈ range (L+1), (t i j : ℤ)) =
      (c+1:ℤ) * ∑ i ∈ range (L+1), ∑ j ∈ range (L+1), (i+j:ℕ) * (t i j : ℤ) := by
    have e := congrArg (Nat.cast (R := ℤ)) (mark_mass L c n m f)
    rw [mark, mass_succ] at e
    simpa only [bucketStep, t, Nat.add_eq, mul_one, Nat.cast_add, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_one, mul_comm, mul_assoc, mul_left_comm] using e
  have hz : (∑ i ∈ range (L+1), ∑ j ∈ range (L+1),
      if i+j = 0 then ((n:ℤ)+m) * (t i j : ℤ) else 0) = ((n:ℤ)+m) * mass L c n m f := by
    simp [Nat.add_eq_zero_iff, ite_and, t]
  rw [← hz]
  refine (zero_add _).symm.trans ?_
  conv_lhs => lhs; rw [← sub_eq_zero.mpr h.symm]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with h0
  · rw [h0]; simp
  · simp only [t, Nat.cast_mul, Nat.cast_add]; ring1

lemma mass_pgf (L c n m q a : ℕ) (hn : n ≤ L) (hm : m ≤ L) :
    mass L c n m (fun d => q^(a+d)) = q^a * pgf q (Fin c) n m := by
  induction c generalizing n m a with
  | zero =>
    cases n <;> cases m <;> simp [mass, pgf, cnt]
  | succ c ih =>
    have e : Fin (c+1) ≃ Fin 1 ⊕ Fin c :=
      (finCongr (Nat.add_comm _ _)).trans finSumFinEquiv.symm
    rw [mass_succ, bucketStep, pgf_congr q e, pgf_sum, mul_sum]
    symm
    rw [sum_subset (range_subset_range.2 (Nat.succ_le_succ hn)) (by
      intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (show n < i by simp at hi; omega)])]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_subset (range_subset_range.2 (Nat.succ_le_succ hm)) (by
      intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (show m < j by simp at hj; omega)])]
    refine sum_congr rfl fun j _ => ?_
    have h : pgf q (Fin 1) i j = q^(i*j) := pgf_eq q 0 i j
    simp only [← add_assoc, h]
    rw [ih _ _ _ (by omega) (by omega), pow_add]
    ring1

lemma mass_mono {L U : ℕ} (h : L ≤ U) (c n m : ℕ) {f g : ℕ → ℕ} (hf : ∀ d, f d ≤ g d) :
    mass L c n m f ≤ mass U c n m g := by
  induction c generalizing n m f g with
  | zero => simp only [mass]; split <;> simp [hf]
  | succ c ih =>
    simp only [mass_succ, bucketStep]
    have hs := range_subset_range.mpr (Nat.succ_le_succ h)
    refine (sum_le_sum_of_subset hs).trans (sum_le_sum fun i _ => ?_)
    refine (sum_le_sum_of_subset hs).trans (sum_le_sum fun j _ => ?_)
    exact Nat.mul_le_mul_left _ (ih _ _ fun d => hf _)

lemma mass_total (L c n m : ℕ) (hn : n ≤ L) (hm : m ≤ L) :
    mass L c n m (fun _ => 1) = c^(n+m) := by
  simpa [pgf, pow_add] using mass_pgf L c n m 1 0 hn hm

lemma mass_le (L c n m : ℕ) {f : ℕ → ℕ} (h : ∀ d, f d ≤ 1) :
    mass L c n m f ≤ c^(n+m) :=
  (mass_mono (show L ≤ L+n+m by omega) c n m h).trans_eq
    (mass_total _ _ _ _ (by omega) (by omega))

lemma mass_add (L c n m : ℕ) (f g : ℕ → ℕ) :
    mass L c n m (fun d => f d + g d) = mass L c n m f + mass L c n m g := by
  induction c generalizing n m f g with
  | zero => simp only [mass]; split <;> simp
  | succ c ih =>
    simp only [mass_succ, bucketStep, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← ih]

lemma mass_linear (L c n m K : ℕ) (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ) :
    mass L c n m (fun d => ∑ k ∈ range K, f k d * w k) =
      ∑ k ∈ range K, mass L c n m (f k) * w k := by
  induction c generalizing n m f with
  | zero => simp only [mass]; split <;> simp
  | succ c ih =>
    simp only [mass_succ, bucketStep, sum_mul]
    rw [sum_comm (s := range K)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := range K)]
    refine sum_congr rfl fun j _ => ?_
    rw [ih _ _ (fun k d => f k (i*j+d)), mul_sum]
    simp only [mul_assoc]

lemma mass_mod {M : ℕ} (L c n m : ℕ) {f g : ℕ → ℕ} (h : ∀ d, f d ≡ g d [MOD M]) :
    mass L c n m f ≡ mass L c n m g [MOD M] := by
  induction c generalizing n m f g with
  | zero =>
    simp only [mass]
    split
    · exact h _
    · exact Nat.ModEq.refl _
  | succ c ih =>
    simp only [mass_succ, bucketStep]
    have aux {a b : ℕ → ℕ} (u : ∀ i, a i ≡ b i [MOD M]) :
        (∑ i ∈ range (L+1), a i) ≡ ∑ i ∈ range (L+1), b i [MOD M] := by
      generalize L+1 = l
      induction l with
      | zero => simp [Nat.ModEq]
      | succ l ii => rw [sum_range_succ, sum_range_succ]; exact ii.add (u _)
    exact aux fun i => aux fun j =>
      Nat.ModEq.mul_left _ (ih _ _ fun d => h _)

def countAt (L c n m k : ℕ) : ℕ := mass L c n m (fun d => if d = k then 1 else 0)

lemma mass_cut (L c n m K : ℕ) (w : ℕ → ℕ) :
    mass L c n m (fun d => if d < K then w d else 0) =
      ∑ k ∈ range K, countAt L c n m k * w k := by
  unfold countAt
  rw [← mass_linear L c n m K (fun k d => if d = k then 1 else 0)]
  simp

lemma mass_swap (L c n m : ℕ) (f : ℕ → ℕ) :
    mass L c n m f = mass L c m n f := by
  induction c generalizing n m f with
  | zero => simp [mass, add_comm]
  | succ c ih =>
    simp only [mass_succ, bucketStep]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (n.choose i), mul_comm i j, ih]

lemma mass_origin (L c : ℕ) (f : ℕ → ℕ) : mass L c 0 0 f = f 0 := by
  induction c with
  | zero => simp [mass]
  | succ c ih =>
    rw [mass_succ, bucketStep]
    rw [sum_eq_single 0 _ (by simp)]
    · rw [sum_eq_single 0 _ (by simp)]
      · simpa using ih
      · intro j _ hj
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]

/-- Count a single list when no bucket has more than L entries. -/
def side (L c n : ℕ) := mass L c n 0 (fun _ => 1)

lemma side_succ (L c n : ℕ) :
    side L (c+1) n = ∑ i ∈ range (L+1), n.choose i * side L c (n-i) := by
  unfold side
  rw [mass_succ, bucketStep]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single 0 _ (by simp)]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]

/-- Check the omitted mass with two one-dimensional counts. -/
theorem mass_factor (L c n m : ℕ) :
    mass L c n m (fun _ => 1) = side L c n * side L c m := by
  induction c generalizing n m with
  | zero => by_cases hn : n = 0 <;> simp [side, mass, hn]
  | succ c ih =>
    rw [mass_succ, bucketStep, side_succ, side_succ, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ih]; ring

theorem side_signed (L c n : ℕ) :
    (n:ℤ) * side L c n =
      ∑ i ∈ range (L+1), if i = 0 then (0:ℤ) else
        ((c+1:ℤ) * i - n) * n.choose i * side L c (n-i) := by
  unfold side
  have h := mass_signed L c n 0 (fun _ => 1)
  simp only [Nat.cast_zero, add_zero] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single 0 _ (by simp)]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]

end ShrincsGolfCandidate.Match.Pair
