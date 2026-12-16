-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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
section
variable (R : Type*) [Fintype R] [DecidableEq R]

/-- Number of left lists with exactly k entries beyond first occurrences. -/
def repeats (n k : ℕ) : ℕ :=
  ∑ f : Fin n → R, if n - #(univ.image f) = k then 1 else 0

lemma repeats_zero (k : ℕ) : repeats R 0 k = if k = 0 then 1 else 0 := by
  simp [repeats, eq_comm]

private lemma insert_sum (s : Finset R) (g : ℕ → ℕ) :
    (∑ x : R, g #(insert x s)) =
      #s * g #s + (Fintype.card R - #s) * g (#s + 1) := by
  rw [← sum_add_sum_compl s]
  congr 1
  · rw [sum_congr rfl fun x hx => by rw [insert_eq_of_mem hx]]
    simp
  · rw [sum_congr rfl fun x hx => by rw [card_insert_of_notMem (mem_compl.mp hx)]]
    simp [card_compl]

/-- Exact triangular update. New residues preserve the repeat count, while
a hit on one of the previously occupied residues increments it. -/
theorem repeats_succ (n k : ℕ) :
    repeats R (n+1) k = repeats R n k * (Fintype.card R - (n-k)) +
      (if k = 0 then 0 else repeats R n (k-1) * (n+1-k)) := by
  unfold repeats
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => R)), Fintype.sum_prod_type, sum_comm]
  have ins (x : R) (f : Fin n → R) :
      univ.image (Fin.consEquiv (fun _ : Fin (n+1) => R) (x,f)) = insert x (univ.image f) := by
    ext y
    simp [Fin.exists_fin_succ, Fin.consEquiv_apply, eq_comm]
  simp only [ins, insert_sum R _ (fun d => if n+1-d = k then 1 else 0), sum_mul]
  have e (a : (Fin n → R) → ℕ) :
      (if k = 0 then 0 else ∑ f, a f) = ∑ f, if k = 0 then 0 else a f := by
    split <;> simp_all
  rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  have h : #(univ.image f) ≤ n := card_image_le.trans (by simp)
  split_ifs <;> simp only [mul_zero, zero_mul, mul_one, one_mul] <;> omega

/-- Collapse a sum over lists to the repeat histogram. -/
lemma sum_repeats (n : ℕ) (g : ℕ → ℕ) :
    (∑ k ∈ range (n+1), repeats R n k * g (n-k)) =
      ∑ f : Fin n → R, g #(univ.image f) := by
  simp only [repeats, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  have h : #(univ.image f) ≤ n := card_image_le.trans (by simp)
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), Nat.sub_sub_self h]

lemma repeats_total (n : ℕ) :
    (∑ k ∈ range (n+1), repeats R n k) = Fintype.card R ^ n := by
  simpa using sum_repeats R n (fun _ => 1)

/-- At zero, a right draw can use precisely the unoccupied residues. -/
lemma pgf_zero_repeats (n m : ℕ) :
    pgf 0 R n m = ∑ k ∈ range (n+1), repeats R n k * (Fintype.card R - (n-k))^m := by
  rw [sum_repeats R n (fun d => (Fintype.card R - d)^m), pgf]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_right]
  congr 1
  have e (x : R) : (∏ i, if f i = x then (0:ℕ) else 1) =
      if x ∈ (univ.image f)ᶜ then 1 else 0 := by
    by_cases h : x ∈ univ.image f
    · rw [if_neg (by simp [h])]
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact prod_eq_zero hi (if_pos rfl)
    · rw [if_pos (mem_compl.mpr h)]
      exact prod_eq_one fun i hi => if_neg fun he => h (mem_image.mpr ⟨i,hi,he⟩)
  simp_rw [e]
  rw [sum_ite_mem]
  simp [card_compl]

theorem pT_one_repeats (n m : ℕ) :
    pT R n m 1 = (↑(∑ k ∈ range (n+1),
      repeats R n k * (Fintype.card R - (n-k))^m) : ℝ) / (Fintype.card R : ℝ)^(n+m) := by
  rw [pT_num, ← pgf_zero_repeats, pgf_num, sum_range_succ' _ (n*m)]
  simp [pow_succ]

/-- A lower histogram needs no information above its cutoff, since the
number of repeats can only increase. Each update may round down. -/
theorem repeats_floor (S K : ℕ) (w : ℕ → ℕ → ℕ)
    (base : ∀ k < K, w 0 k ≤ if k = 0 then S else 0)
    (next : ∀ n k, k < K → w (n+1) k * Fintype.card R ≤
      w n k * (Fintype.card R - (n-k)) +
      (if k = 0 then 0 else w n (k-1) * (n+1-k))) :
    ∀ n k, k < K → w n k * Fintype.card R^n ≤ repeats R n k * S := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simpa [repeats_zero, ite_mul] using base k hk
  | succ n ih =>
    intro k hk
    rw [pow_succ', ← mul_assoc, repeats_succ, add_mul]
    refine (Nat.mul_le_mul_right _ (next n k hk)).trans ?_
    rw [add_mul]
    apply Nat.add_le_add
    · rw [mul_right_comm, mul_right_comm (repeats R n k)]
      exact Nat.mul_le_mul_right _ (ih _ hk)
    · split
      · simp
      · rw [mul_right_comm, mul_right_comm (repeats R n (k-1))]
        exact Nat.mul_le_mul_right _ (ih _ (by omega))

private lemma repeat_credit {c n m S r w u x : ℕ}
    (hw : w * c^n ≤ r*S) (hu : x * S ≤ u * c^m) (hx : x ≤ c^m) :
    w*(S-u)*c^(n+m) + r*x*S^2 ≤ r*c^m*S^2 := by
  have h : (S-u)*c^m + x*S ≤ S*c^m := by
    by_cases h : u ≤ S
    · rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right (c^m) h
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, zero_add, mul_comm x]
      exact Nat.mul_le_mul_left _ hx
  calc
    _ = (w*c^n)*((S-u)*c^m) + r*S*(x*S) := by rw [pow_add]; ring
    _ ≤ r*S*((S-u)*c^m) + r*S*(x*S) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _
    _ ≤ r*S*(S*c^m) := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Subtract only certified non-survival. All unrepresented probability,
including rounding losses, is charged at survival one. -/
theorem pT_one_floor [Nonempty R] (n m S U K : ℕ) (w u : ℕ → ℕ)
    (hs : 0 < S) (hk : K ≤ n+1)
    (hw : ∀ k < K, w k * Fintype.card R^n ≤ repeats R n k * S)
    (hu : ∀ k < K, (Fintype.card R - (n-k))^m * S ≤ u k * Fintype.card R^m)
    (bill : S^2 ≤ U*S + ∑ k ∈ range K, w k * (S-u k)) :
    pT R n m 1 ≤ (U:ℝ) / S := by
  let c := Fintype.card R
  let t (k : ℕ) := repeats R n k * (c-(n-k))^m
  let a (k : ℕ) := if k < K then w k * (S-u k) else 0
  have h (k : ℕ) : a k * c^(n+m) + t k * S^2 ≤ repeats R n k * c^m * S^2 := by
    have hx : (c-(n-k))^m ≤ c^m := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    unfold a t
    split
    · exact repeat_credit (hw _ ‹_›) (hu _ ‹_›) hx
    · rw [zero_mul, zero_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
  have he : (∑ k ∈ range (n+1), a k) = ∑ k ∈ range K, w k * (S-u k) := by
    rw [← sum_subset (range_subset_range.mpr hk)
      (fun i _ hi => if_neg (show ¬i < K by simpa using hi))]
    exact sum_congr rfl fun _ hi => if_pos (mem_range.mp hi)
  have total := sum_le_sum (s := range (n+1)) fun k _ => h k
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, repeats_total,
    he, ← pow_add] at total
  have est : (∑ k ∈ range (n+1), t k) * S ≤ U * c^(n+m) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    have hb := Nat.mul_le_mul_right (c^(n+m)) bill
    rw [add_mul, mul_comm (S^2)] at hb
    rw [mul_assoc, ← sq, mul_right_comm U]
    rw [add_comm (U*S*c^(n+m))] at hb
    exact Nat.le_of_add_le_add_left (total.trans hb)
  rw [pT_one_repeats, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast est

/-! An alternative upper bound when a full repeat histogram would be costly.
A new label repeats with probability at most i/c after i draws. Pairing
opposite factors replaces i by its mean without decreasing their product. -/

lemma repeats_product {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    (∑ f : Fin n → R, t^(n - #(univ.image f))) ≤
      ∏ i ∈ range n, ((Fintype.card R : ℝ) + i * (t-1)) := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => R)),
      Fintype.sum_prod_type, sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr ht))))
    rw [sum_mul]
    refine sum_le_sum fun f _ => ?_
    let D := univ.image f
    have hd : #D ≤ n := card_image_le.trans (by simp)
    have ins (x : R) :
        univ.image (Fin.consEquiv (fun _ : Fin (n+1) => R) (x,f)) = insert x D := by
      ext y
      simp [D, Fin.exists_fin_succ, Fin.consEquiv_apply, eq_comm]
    simp only [ins]
    rw [← sum_add_sum_compl D, sum_congr rfl fun x hx => by rw [insert_eq_of_mem hx]]
    conv_lhs =>
      rhs
      rw [sum_congr rfl fun x hx => by rw [card_insert_of_notMem (mem_compl.mp hx)]]
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_compl,
      Nat.cast_sub (card_le_univ D), show n+1-#D = n-#D+1 by omega,
      Nat.add_sub_add_right, pow_succ]
    change _ ≤ t^(n-#D) * _
    calc
      _ = t^(n-#D) * (Fintype.card R + (#D:ℝ)*(t-1)) := by ring
      _ ≤ _ := by gcongr

lemma reflected_product (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (∏ i ∈ range n, (x + i*y)) ≤ (x + ((n-1 : ℕ):ℝ)*y/2)^n := by
  let f (i : ℕ) := x + i*y
  let b := x + ((n-1 : ℕ):ℝ)*y/2
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  change (∏ i ∈ range n, f i) ≤ b^n
  apply (sq_le_sq₀ (prod_nonneg fun i _ => hf i) (pow_nonneg hb n)).mp
  rw [sq, ← prod_range_reflect f n]
  conv_lhs => rhs; rw [prod_range_reflect]
  rw [← prod_mul_distrib, ← pow_mul, mul_comm n 2, pow_mul]
  have h (i : ℕ) (hi : i ∈ range n) : f (n-1-i) * f i ≤ b^2 := by
    have he : f (n-1-i) + f i = 2*b := by
      have h := mem_range.mp hi
      unfold f b
      rw [Nat.cast_sub (by omega : i ≤ n-1)]
      ring
    nlinarith [sq_nonneg (f (n-1-i) - f i), congrArg (fun z : ℝ => z^2) he]
  simpa only [prod_const, card_range] using
    (prod_le_prod (fun i _ => mul_nonneg (hf (n-1-i)) (hf i)) h)

/-- For k repeats, bound (c-n+k)^m by the zero-repeat term times t^k.
This needs only three scalar powers per length, even for long lists. -/
theorem pT_one_geom (n m : ℕ) (hn : n < Fintype.card R) {t : ℝ}
    (ht : (1 + 1 / ((Fintype.card R:ℝ) - n)) ^ m ≤ t) :
    pT R n m 1 ≤ (1 - (n:ℝ) / Fintype.card R)^m *
      (1 + ((n-1:ℕ):ℝ) * (t-1) / (2 * Fintype.card R))^n := by
  let c : ℝ := Fintype.card R
  have hn' : (n:ℝ) < c := by unfold c; exact_mod_cast hn
  have hc : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg _) hn'
  have hd : 0 < c - n := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ (by
    change 1 ≤ 1 + 1/(c-n)
    exact le_add_of_nonneg_right (by positivity)) (n := m)).trans ht
  have major (f : Fin n → R) :
      ((Fintype.card R - #(univ.image f) : ℕ):ℝ)^m ≤
        (c-n)^m * t^(n - #(univ.image f)) := by
    let a := #(univ.image f)
    have ha : a ≤ n := card_image_le.trans (by simp)
    have h : c - a ≤ (c-n) * (1 + 1/(c-n))^(n-a) := by
      calc
        _ = (c-n) * (1 + ((n-a:ℕ):ℝ) * (1/(c-n))) := by
          rw [Nat.cast_sub ha]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by
          have : 0 ≤ 1/(c-n) := by positivity
          linarith) _) hd.le
    rw [Nat.cast_sub (card_le_univ _)]
    have ha' : 0 ≤ c-a := sub_nonneg.mpr (le_trans (Nat.cast_le.mpr ha) hn'.le)
    refine (pow_le_pow_left₀ ha' h m).trans ?_
    rw [mul_pow, ← pow_mul, mul_comm (n-a), pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)
  rw [pT_one_repeats, sum_repeats R n (fun d => (Fintype.card R-d)^m),
    Nat.cast_sum]
  simp only [Nat.cast_pow]
  have prod := (repeats_product R ht1 n).trans
    (reflected_product c (t-1) hc.le (sub_nonneg.mpr ht1) n)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun f _ => major f) (by positivity)).trans ?_
  rw [← mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  change (c-n)^m * (c + ((n-1:ℕ):ℝ) * (t-1)/2)^n / c^(n+m) =
    (1 - (n:ℝ)/c)^m * (1 + ((n-1:ℕ):ℝ) * (t-1)/(2*c))^n
  rw [add_comm n m, pow_add, mul_div_mul_comm, ← div_pow, ← div_pow]
  congr 2
  · rw [sub_div, div_self hc.ne']
  · rw [add_div, div_self hc.ne']
    ring

/-- Outward-rounded version. Use the existing upward power routine at
scale S and choose the output scale W independently. -/
def geomUpper (pw : ℕ → ℕ → ℕ) (S W c n m : ℕ) :=
  let u := pw (S + (S/(c-n)+1)) m
  let a := pw ((c-n)*S/c+1) m
  let b := pw (S + ((n-1)*(u-S)/(2*c)+1)) n
  a*b*W/(S*S)+1

private lemma round_up (x y : ℕ) (hy : 0 < y) : (x:ℝ) / y ≤ ((x/y+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ x hy).le

theorem geomUpper_sound {pw : ℕ → ℕ → ℕ} {S W N n m : ℕ}
    (hs : 0 < S) (hw : 0 < W) (hn : n < Fintype.card R)
    (hn' : n < N) (hm : m < N)
    (hp : ∀ {x : ℝ} {a : ℕ}, 0 ≤ x → x*S ≤ a → ∀ k < N, x^k*S ≤ pw a k) :
    pT R n m 1 ≤ (geomUpper pw S W (Fintype.card R) n m : ℝ) / W := by
  let c := Fintype.card R
  let u := pw (S + (S/(c-n)+1)) m
  let a := pw ((c-n)*S/c+1) m
  let b := pw (S + ((n-1)*(u-S)/(2*c)+1)) n
  have hc : 0 < c := Nat.zero_lt_of_lt hn
  have hc' : (0:ℝ) < c := by positivity
  have hnR : (n:ℝ) < c := Nat.cast_lt.mpr hn
  have hd : 0 < (c:ℝ) - n := by linarith
  have ht : (1 + 1/((c:ℝ)-n))^m ≤ (u:ℝ)/S := by
    rw [le_div_iff₀ (by positivity)]
    apply hp (by positivity) _ m hm
    rw [Nat.cast_add, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    refine add_le_add le_rfl ?_
    simpa only [Nat.cast_sub (show n ≤ c from hn.le)] using round_up S (c-n) (Nat.sub_pos_of_lt hn)
  have st : S ≤ u := by
    have e : (1:ℝ) ≤ (u:ℝ)/S := (one_le_pow₀ (by
      exact le_add_of_nonneg_right (by positivity)) (n := m)).trans ht
    rw [one_le_div (by positivity)] at e
    exact_mod_cast e
  have ha0 : 0 ≤ 1 - (n:ℝ)/c := sub_nonneg.mpr ((div_le_one hc').mpr hnR.le)
  have ha : (1 - (n:ℝ)/c)^m*S ≤ a := by
    apply hp ha0 _ m hm
    refine le_trans (le_of_eq ?_) (round_up ((c-n)*S) c hc)
    rw [Nat.cast_mul, Nat.cast_sub hn.le, ← div_mul_eq_mul_div, sub_div, div_self hc'.ne']
  have hb0 : 0 ≤ 1 + ((n-1:ℕ):ℝ) * ((u:ℝ)/S-1) / (2*c) := by
    have hx : 0 ≤ (u:ℝ)/S-1 :=
      sub_nonneg.mpr ((one_le_div (by positivity)).mpr (Nat.cast_le.mpr st))
    positivity
  have hb : (1 + ((n-1:ℕ):ℝ) * ((u:ℝ)/S-1) / (2*c))^n*S ≤ b := by
    apply hp hb0 _ n hn'
    rw [Nat.cast_add, add_mul, one_mul]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_)
      (round_up ((n-1)*(u-S)) (2*c) (by positivity)))
    rw [Nat.cast_mul, Nat.cast_sub st, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  refine (pT_one_geom R n m hn ht).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (round_up (a*b*W) (S*S) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  simp only [Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul ha hb
    (mul_nonneg (pow_nonneg hb0 _) (by positivity)) (Nat.cast_nonneg _)) (Nat.cast_nonneg W)
  refine le_trans (le_of_eq ?_) h
  change (1 - (n:ℝ)/c)^m * (1 + ((n-1:ℕ):ℝ) * ((u:ℝ)/S-1) / (2*c))^n *
    W * (S*S:ℝ) = _
  ring

end

private lemma small_power {a b k d e : ℕ} (hb : 0 < b) (he : 0 < e)
    (h : a^k * e ≤ d * b^k) : ((a:ℝ)/b)^k ≤ (d:ℝ)/e := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- At the top cap even losing two draws on each side still leaves
a zero-match probability below the allowance for one join. -/
theorem top_no_pair {n m : ℕ} (hn : 7258 ≤ n) (hm : 7258 ≤ m) :
    pT (Fin 524288) n m 1 ≤ 1 / 2^144 := by
  refine (pT_anti hn hm 1).trans ?_
  have h1 : ((517031:ℝ)/517030)^100 ≤ 5001/5000 :=
    small_power (k:=100) (a:=517031) (b:=517030) (d:=5001) (e:=5000)
      (by decide) (by decide) (by decide +kernel)
  have h2 : ((5001:ℝ)/5000)^73 ≤ 203/200 :=
    small_power (k:=73) (a:=5001) (b:=5000) (d:=203) (e:=200)
      (by decide) (by decide) (by decide +kernel)
  have h3 : ((9863:ℝ)/10000)^201 ≤ 1/16 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using small_power (k:=201) (a:=9863) (b:=10000) (d:=1) (e:=16)
      (by decide) (by decide) (by decide +kernel)
  have ht : (1 + 1 / ((Fintype.card (Fin 524288):ℝ) - 7258))^7258 ≤ 203/200 := by
    rw [Fintype.card_fin, show 1 + 1 / ((524288:ℕ) - (7258:ℝ)) = 517031/517030 by norm_num]
    refine (pow_le_pow_right₀ (by norm_num) (by decide : 7258 ≤ 100*73)).trans ?_
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h1 73).trans h2
  refine (pT_one_geom (Fin 524288) 7258 7258 (by simp) ht).trans ?_
  rw [Fintype.card_fin, ← mul_pow]
  refine (pow_le_pow_left₀ (by norm_num) (show _ ≤ (9863:ℝ)/10000 by norm_num) 7258).trans ?_
  refine (pow_le_pow_of_le_one (by positivity) (by norm_num)
    (by decide : 201*36 ≤ 7258)).trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h3 36).trans (by norm_num)

/-- The three single-twin tails and the two-collision term, in the order
used by the full-list failure bound. -/
theorem top_twins {κ : ℝ} (h0 : 0 ≤ κ) (hk : κ ≤ 1/2^126) :
    pT (Fin 524288) 7260 7260 1 +
      ((4*7260:ℕ):ℝ)^2 * (κ *
        max (pT (Fin 524288) 7258 7260 1)
          (max (pT (Fin 524288) 7259 7259 1) (pT (Fin 524288) 7260 7258 1))) +
      ((4*7260:ℕ):ℝ)^4 * κ^2 ≤ 1/2^143 := by
  have ha := top_no_pair (n:=7260) (m:=7260) (by decide) (by decide)
  have hb := max_le (top_no_pair (n:=7258) (m:=7260) (by decide) (by decide))
    (max_le (top_no_pair (n:=7259) (m:=7259) (by decide) (by decide))
      (top_no_pair (n:=7260) (m:=7258) (by decide) (by decide)))
  have ht := (mul_le_mul_of_nonneg_left hb h0).trans
    (mul_le_mul_of_nonneg_right hk (by positivity))
  refine (add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left ht (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hk 2) (by positivity))).trans ?_
  norm_num

end ShrincsGolfCandidate.Match.Pair
