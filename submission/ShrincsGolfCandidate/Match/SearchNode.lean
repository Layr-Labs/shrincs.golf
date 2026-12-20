-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.SearchChernoff
import ShrincsGolfCandidate.Match.SearchProb

/-! One node of the search: two lists of fresh values give `T` matched pairs without twins. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

section
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Number of equal pairs of two lists. -/
def cnt {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) : ℕ :=
  #{p : ι × κ | f p.1 = g p.2}

lemma wt_eq (z : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) :
    wt z f g = z ^ cnt f g := by
  unfold wt cnt
  rw [← Fintype.prod_prod_type' (f := fun i j => if f i = g j then z else 1), prod_ite]
  simp

/-- Chance that lists of `n` and `m` uniform residues have fewer than `T` equal pairs. -/
noncomputable def pT (R : Type*) [Fintype R] [DecidableEq R] (n m T : ℕ) : ℝ :=
  pr fun p : (Fin n → R) × (Fin m → R) => cnt p.1 p.2 < T

theorem pT_le [Nonempty R] (z μ : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hμ : 0 ≤ μ) (n m T : ℕ) :
    pT R n m (T + 1) * z ^ T * (ex n (Fintype.card R * μ) * ex m (Fintype.card R * μ))
      ≤ phi z μ n m ^ Fintype.card R := by
  refine le_trans ?_ (Zs_le (R := R) z μ hz.le hz1 hμ n m)
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (ex_nonneg _ (by positivity)) (ex_nonneg _ (by positivity)))
  have : Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
      = 𝔼 p : (Fin n → R) × (Fin m → R), wt z p.1 p.2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, sum_comm]
    simp [Zs, pow_add]
  rw [this, pT, pr, expect_mul]
  refine ex_le_ex fun p => ?_
  rw [wt_eq]
  split_ifs with h
  · rw [one_mul]; exact pow_le_pow_of_le_one hz.le hz1 (Nat.lt_succ_iff.1 h)
  · rw [zero_mul]; positivity

/-- No equal pair at all (`T = 1`), for many residues. -/
theorem pT_one_le [Nonempty R] (n m : ℕ) (hn : n ≤ Fintype.card R) (t : ℝ) (ht1 : t ≤ 1)
    (ht : (1 - 1 / (Fintype.card R : ℝ)) ^ m ≤ t) :
    pT R n m 1 ≤ (t + (1 - t) * (n / Fintype.card R)) ^ n := by
  classical
  set c : ℝ := (Fintype.card R : ℝ) with hc
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hc0 : 0 < c := by linarith
  have hic : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have ht0 : 0 ≤ t := (pow_nonneg (by linarith) _).trans ht
  -- given `f`, the other list avoids its image
  have h1 : ∀ f : Fin n → R, pr (fun g : Fin m → R => cnt f g < 1) ≤ t ^ #(univ.image f) := by
    intro f
    set D := univ.image f
    have e : ∀ g : Fin m → R, cnt f g < 1 ↔ g ∈ Fintype.piFinset fun _ : Fin m => Dᶜ := by
      intro g
      simp only [cnt, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff,
        Prod.forall, Fintype.mem_piFinset, mem_compl, D, mem_image, not_exists, true_and]
      exact ⟨fun H j i => H i j, fun H i j => H j i⟩
    have hD : (#D : ℝ) ≤ c := by rw [hc]; exact_mod_cast card_le_univ D
    calc pr (fun g : Fin m → R => cnt f g < 1) = (1 - #D / c) ^ m := by
          rw [pr_congr e, pr_card]
          simp only [filter_univ_mem, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
            Fintype.card_pi, card_compl, Nat.cast_pow]
          rw [← div_pow, Nat.cast_sub (card_le_univ D), ← hc, sub_div, div_self hc0.ne']
      _ ≤ ((1 - 1 / c) ^ #D) ^ m := by
          refine pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hc0]; exact hD) ?_ m
          have := one_add_mul_le_pow (a := -(1 / c)) (by linarith) #D
          calc 1 - #D / c = 1 + #D * -(1 / c) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = ((1 - 1 / c) ^ m) ^ #D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ t ^ #D := pow_le_pow_left₀ (pow_nonneg (by linarith) _) ht _
  -- every new entry is new with chance at least `1 - n / c`
  have h2 : ∀ k ≤ n, 𝔼 f : Fin k → R, t ^ #(univ.image f) ≤ (t + (1 - t) * (n / c)) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hB : 0 ≤ t + (1 - t) * (n / c) := by
        have : 0 ≤ (1 - t) * (n / c) := mul_nonneg (by linarith) (by positivity)
        linarith
      calc 𝔼 f : Fin (k + 1) → R, t ^ #(univ.image f)
          = 𝔼 p : R × (Fin k → R), t ^ #(insert p.1 (univ.image p.2)) := by
            rw [← ex_equiv (Fin.consEquiv fun _ : Fin (k + 1) => R)]
            refine expect_congr rfl fun p _ => ?_
            congr 2
            ext r
            simp [Fin.consEquiv, Fin.exists_fin_succ, eq_comm]
        _ = 𝔼 f : Fin k → R, 𝔼 r : R, t ^ #(insert r (univ.image f)) := by
            rw [ex_prod, expect_comm]
        _ ≤ 𝔼 f : Fin k → R, t ^ #(univ.image f) * (t + (1 - t) * (n / c)) := by
            refine ex_le_ex fun f => ?_
            set D := univ.image f
            have hDk : (#D : ℝ) ≤ n := by
              have : #D ≤ k := card_image_le.trans (by simp)
              exact_mod_cast this.trans (by omega)
            have : ∀ r, t ^ #(insert r D) = t ^ #D * (t + (1 - t) * if r ∈ D then 1 else 0) := by
              intro r
              by_cases hr : r ∈ D
              · simp [hr]
              · rw [card_insert_of_notMem hr, pow_succ]; simp [hr]
            simp_rw [this]
            rw [← mul_expect, expect_add_distrib, ← mul_expect]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
            have e2 : 𝔼 r : R, (if r ∈ D then (1 : ℝ) else 0) = #D / c := by
              rw [Fintype.expect_eq_sum_div_card]; simp [← hc]
            rw [e2]
            simp only [Fintype.expect_const]
            have : (#D : ℝ) / c ≤ n / c := by gcongr
            nlinarith
        _ = (𝔼 f : Fin k → R, t ^ #(univ.image f)) * (t + (1 - t) * (n / c)) := by rw [expect_mul]
        _ ≤ _ := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_right (ih (by omega)) hB
  calc pT R n m 1 = 𝔼 f : Fin n → R, pr (fun g : Fin m → R => cnt f g < 1) := by
        rw [pT, pr, ex_prod]; rfl
    _ ≤ 𝔼 f : Fin n → R, t ^ #(univ.image f) := ex_le_ex h1
    _ ≤ _ := h2 n le_rfl

end

/-- No other examined input has the same value. -/
def Uniq {V γ : Type*} (U : Finset γ) (h : γ → V) (x : γ) : Prop := ∀ y ∈ U, y ≠ x → h y ≠ h x

instance {V γ : Type*} [DecidableEq V] [DecidableEq γ] (U : Finset γ) (h : γ → V) :
    DecidablePred (Uniq U h) := fun x => inferInstanceAs (Decidable (∀ y ∈ U, y ≠ x → h y ≠ h x))

section node
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]

/-- Matched pairs between the values at two sets of inputs. -/
def cntS (res : V → R) (I J : Finset γ) (h : γ → V) : ℕ := #{p ∈ I ×ˢ J | res (h p.1) = res (h p.2)}

omit [DecidableEq V] in
/-- The selected sublists use only n + m distinct inputs, regardless of the
size of the surrounding table. A conditional density bound suffices. -/
lemma pr_cntS_of_pull (res : V → R) (I J : Finset γ) (hd : Disjoint I J)
    {n m T : ℕ} (hn : n ≤ #I) (hm : m ≤ #J) (a : ℝ)
    (hp : ∀ (e : Fin n ⊕ Fin m → γ), Function.Injective e →
      ∀ F : (Fin n ⊕ Fin m → R) → ℝ, (∀ f, 0 ≤ F f) →
        𝔼 h : γ → V, F (fun i => res (h (e i))) ≤ a * 𝔼 f, F f) :
    pr (fun h => cntS res I J h < T) ≤ a * pT R n m T := by
  classical
  obtain ⟨I', hI, cI⟩ := exists_subset_card_eq hn
  obtain ⟨J', hJ, cJ⟩ := exists_subset_card_eq hm
  set e1 : Fin n → γ := fun i => ((I'.equivFinOfCardEq cI).symm i : γ)
  set e2 : Fin m → γ := fun i => ((J'.equivFinOfCardEq cJ).symm i : γ)
  have m1 : ∀ i, e1 i ∈ I := fun i => hI ((I'.equivFinOfCardEq cI).symm i).2
  have m2 : ∀ i, e2 i ∈ J := fun i => hJ ((J'.equivFinOfCardEq cJ).symm i).2
  have i1 : Function.Injective e1 := Subtype.val_injective.comp (Equiv.injective _)
  have i2 : Function.Injective e2 := Subtype.val_injective.comp (Equiv.injective _)
  have he : Function.Injective (Sum.elim e1 e2) :=
    i1.sumElim i2 fun a b hab => disjoint_left.1 hd (m1 a) (hab ▸ m2 b)
  have key := hp (Sum.elim e1 e2) he
    (fun f => if cnt (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) < T then (1 : ℝ) else 0) (fun _ => by split <;> simp)
  have e3 : pT R n m T = 𝔼 f : Fin n ⊕ Fin m → R,
      if cnt (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) < T then (1 : ℝ) else 0 := by
    rw [pT, ← pr_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R), pr]
    refine expect_congr rfl fun f _ => ?_
    simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
    congr
  rw [e3]
  refine le_trans (ex_le_ex ?_) key
  intro h
  have hle : cnt (fun i => res (h (e1 i))) (fun j => res (h (e2 j))) ≤ cntS res I J h := by
    refine card_le_card_of_injOn (fun p => (e1 p.1, e2 p.2)) ?_ ?_
    · intro p hp
      have := (mem_filter.1 hp).2
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product]
      exact ⟨⟨m1 _, m2 _⟩, this⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hab
      simp only [Prod.mk.injEq] at hab
      rw [i1 hab.1, i2 hab.2]
  exact ind_le fun H => hle.trans_lt H

lemma pr_cntS_le [Nonempty V] (res : V → R) (hb : Bal res) (I J : Finset γ) (hd : Disjoint I J)
    {n m T : ℕ} (hn : n ≤ #I) (hm : m ≤ #J) : pr (fun h => cntS res I J h < T) ≤ pT R n m T := by
  rw [← one_mul (pT R n m T)]
  refine pr_cntS_of_pull res I J hd hn hm 1 fun e he F _ => ?_
  rw [one_mul, ex_pull res hb e he F]

/-- Matched pairs without twins. -/
def cntU (res : V → R) (U I J : Finset γ) (h : γ → V) : ℕ :=
  #{p ∈ I ×ˢ J | Uniq U h p.1 ∧ Uniq U h p.2 ∧ res (h p.1) = res (h p.2)}

/-- Longer lists fail less often. -/
lemma pT_anti {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {n n' m m' : ℕ} (hn : n' ≤ n)
    (hm : m' ≤ m) (T : ℕ) : pT R n m T ≤ pT R n' m' T := by
  have hb : Bal (id : R → R) := fun r => by simp [filter_eq']
  set I : Finset (Fin n ⊕ Fin m) := univ.map .inl
  set J : Finset (Fin n ⊕ Fin m) := univ.map .inr
  have hd : Disjoint I J := by rw [disjoint_left]; simp [I, J]
  refine le_trans (le_of_eq ?_) (pr_cntS_le (γ := Fin n ⊕ Fin m) (id : R → R) hb I J hd
    (by simpa [I] using hn) (by simpa [J] using hm))
  rw [pT, ← pr_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R)]
  refine pr_congr fun f => ?_
  have : cnt (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) = cntS id I J f := by
    refine card_bij (fun p _ => (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
    · intro p hp; simpa [I, J] using (mem_filter.1 hp).2
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simpa using h
    · rintro ⟨u, v⟩ hq
      simp only [I, J, mem_filter, mem_product, mem_map, mem_univ, true_and] at hq
      obtain ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, e⟩ := hq
      exact ⟨(a, b), by simpa using e, rfl⟩
  rw [← this]; rfl

end node

end ShrincsGolfCandidate.Match
