import ShrincsGolfCandidate.Match.CostSound

/-! One level of the cost recursion: a passed check `lev` gives the table of a node from the tables of its children. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-- Chance of fewer than `T` pairs after `s` entries. -/
noncomputable def pr2 (b T s : ℕ) : ℝ := pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T

lemma pr2_anti (b T : ℕ) : ∀ s t, s ≤ t → pr2 b T t ≤ pr2 b T s := fun _ _ h => Pair.pT_anti h T
lemma pr2_le (b T s : ℕ) : pr2 b T s ≤ 1 := pr_le_one _
lemma pr2_nonneg (b T s : ℕ) : 0 ≤ pr2 b T s := pr_nonneg _
lemma pr2_mono (b s : ℕ) {T T' : ℕ} (h : T ≤ T') : pr2 b T s ≤ pr2 b T' s := pr_mono fun _ hp => lt_of_lt_of_le hp h

lemma Kmul_lt (s : ℕ) (h : 2 ≤ s) : Ky Nat.mul s < Ky Nat.mul (s + 1) := by
  unfold Ky
  have e : (s + 1) / 2 = (s + 1 + 1) / 2 ∧ s / 2 < (s + 1) / 2 ∨ (s + 1) / 2 < (s + 1 + 1) / 2 ∧ s / 2 = (s + 1) / 2 := by omega
  have h1 : 0 < s / 2 := by omega
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a]; exact Nat.mul_lt_mul_of_pos_left b (by omega)
  · exact Nat.mul_lt_mul_of_lt_of_le a b.le (by omega)

lemma Kmul_le (s t : ℕ) (h : Ky Nat.mul s < Ky Nat.mul t) : s ≤ t := by
  by_contra hc
  exact absurd (Nat.mul_le_mul (show (t + 1) / 2 ≤ (s + 1) / 2 by omega) (show t / 2 ≤ s / 2 by omega)) (not_le.2 h)

lemma cheb_ok (b T s : ℕ) (hT : 1 ≤ T) :
    pr2 b T s ≤ (cheb ((T - 1) * 2 ^ b) (2 ^ b - 1) (Ky Nat.mul s) : ℕ) / W := by
  set p := Ky Nat.mul s with hp
  set X := (T - 1) * 2 ^ b with hX
  have e : cheb X (2 ^ b - 1) p = cond (Nat.ble p X) W (p * (2 ^ b - 1) * W / (p * (2 ^ b - 1) + (p - X) * (p - X)) + 1) := rfl
  have w := W_pos
  rw [e]
  cases hb : Nat.ble p X
  · have hlt : X < p := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_lt.1 h)] at hb; cases hb
    have c0 : (0 : ℝ) < 2 ^ b := by positivity
    have pc : (p : ℝ) = ((s + 1) / 2 : ℕ) * (s / 2 : ℕ) := by rw [hp, Ky]; exact Nat.cast_mul _ _
    have Xc : (X : ℝ) = (T - 1) * 2 ^ b := by rw [hX]; push_cast [Nat.cast_sub hT]; ring
    have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
    have hc := cantelli (R := Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T (p / 2 ^ b) (p / 2 ^ b * (1 - 1 / 2 ^ b))
      (by rw [pc]; simp) (by simp) (by rw [lt_div_iff₀ c0, ← Xc]; exact hlt')
    set v : ℕ := p * (2 ^ b - 1) with hv
    set d : ℕ := p - X with hd
    have vc : (v : ℝ) = p * (2 ^ b - 1) := by
      rw [hv]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := b))]; ring
    have dc : (d : ℝ) = p - X := by rw [hd, Nat.cast_sub hlt.le]
    have d0 : 0 < d * d := Nat.mul_pos (by omega) (by omega)
    have d0' : (0 : ℝ) < v + d * d := by exact_mod_cast Nat.add_pos_right v d0
    have e1 : (p : ℝ) / 2 ^ b * (1 - 1 / 2 ^ b) / (p / 2 ^ b * (1 - 1 / 2 ^ b) + (p / 2 ^ b - T + 1) ^ 2) = v / (v + d * d) := by
      have : (p : ℝ) / 2 ^ b - T + 1 = d / 2 ^ b := by rw [dc, Xc]; field_simp; ring
      have h2 : (p : ℝ) / 2 ^ b * (1 - 1 / 2 ^ b) = v / (2 ^ b) ^ 2 := by rw [vc]; field_simp
      rw [this, h2, div_pow, ← add_div, div_div_div_cancel_right₀ (by positivity), pow_two (d : ℝ)]
    rw [e1] at hc
    refine hc.trans ?_
    have h3 : v * W < (v + d * d) * (v * W / (v + d * d) + 1) := Nat.lt_mul_div_succ _ (Nat.add_pos_right v d0)
    rw [div_le_div_iff₀ d0' w]
    simp only [cond_false]
    have : ((v * W : ℕ) : ℝ) ≤ ((v + d * d) * (v * W / (v + d * d) + 1) : ℕ) := by exact_mod_cast h3.le
    push_cast at this ⊢
    linarith
  · simp only [cond_true]
    rw [div_self w.ne']
    exact pr2_le b T s

/-- The rows of the pair table. -/
lemma prow_ok (b T : ℕ) (hT : T < 80) : Rw (pr2 b (T + 1)) T 2 (prow b) := by
  have key : ∀ (rs : List ℕ) (t : ℕ), (∀ i, ∀ h : i < rs.length, ∃ h' : t + i < (tab b).length, rs[i] = (tab b)[t + i]) →
      Rw (pr2 b (T + 1)) T t rs := by
    intro rs
    induction rs with
    | nil => intro t _; trivial
    | cons r rs ih =>
      intro t h
      obtain ⟨h1, h2⟩ := h 0 (by simp)
      refine ⟨?_, ih (t + 1) fun i hi => ?_⟩
      · have := pair_law (R := Fin (2 ^ b)) (b := b) (by simp) h1 hT
        simp only [List.getElem_cons_zero, add_zero] at h2 this
        rw [h2]
        refine this.trans (le_of_eq ?_)
        rw [W]; push_cast
        rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring
      · obtain ⟨h3, h4⟩ := h (i + 1) (by simpa using hi)
        have e : t + (i + 1) = t + 1 + i := by ring
        refine ⟨by omega, ?_⟩
        rw [List.getElem_cons_succ] at h4
        rw [h4]; congr 1
  refine key _ 2 fun i hi => ?_
  have e : prow b = (tab b).drop 2 := by rw [prow, ← List.drop_one, ← List.drop_one, List.drop_drop]
  have hi' : i < ((tab b).drop 2).length := by rw [← e]; exact hi
  have hl : 2 + i < (tab b).length := by rw [List.length_drop] at hi'; omega
  refine ⟨hl, ?_⟩
  simp only [e, List.getElem_drop]

/-- Growing table. -/
def Mon (A : List ℕ) : Prop := ∀ i, i + 1 < A.length → A.getD i 0 ≤ A.getD (i + 1) 0

/-- Right side of the recursion. -/
noncomputable def rhs (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : ℝ := G 0 + ∑ t ∈ range E, pr2 b T t * (G (t + 1) - G t)

lemma rhs_eq (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : rhs E b G T = G 0 + Dd E G (pr2 b T) 0 := by
  rw [rhs, Dd, range_eq_Ico]

lemma rhs_mono {E b : ℕ} {G : ℕ → ℝ} (hG : ∀ t < E, G t ≤ G (t + 1)) {T T' : ℕ} (h : T ≤ T') : rhs E b G T ≤ rhs E b G T' :=
  add_le_add_right (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (pr2_mono b t h)
    (sub_nonneg.2 (hG t (mem_range.1 ht)))) _

/-- A passed mean bounds the recursion. -/
lemma rhs_of_inv {E b T R v : ℕ} {G : ℕ → ℝ} (h : Inv E G (pr2 b T) R 0 W 0) (hv : R ≤ v * W) : rhs E b G T ≤ v / S := by
  have w := W_pos
  have s := S_pos
  unfold Inv at h
  have hv' : (R : ℝ) ≤ v * W := by exact_mod_cast hv
  rw [rhs_eq, le_div_iff₀ s]
  rw [div_self w.ne', one_mul, Nat.cast_zero, zero_add] at h
  have : W * ((G 0 + Dd E G (pr2 b T) 0) * S) ≤ W * (v : ℝ) := by nlinarith
  exact le_of_mul_le_mul_left this w

/-- Length of the next cell. -/
def stp2 (D T : ℕ) : ℕ := if T < D then 1 else T / D

lemma cells_ok {E b gE M D : ℕ} {G : ℕ → ℝ} {Gl : Pl} (hG : ∀ t < E, G t ≤ G (t + 1)) (hGl : Sq Nat.mul E G 2 Gl) (hE : G E * S ≤ gE) :
    ∀ (vs : List ℕ) (T pv : ℕ) (l cs : Pl) (k : ℕ), cells (2 ^ b) gE D M (prow b) Gl vs T pv l cs = true → 1 ≤ T → k ≤ T →
      Okp Nat.mul E G 0 l → Okp Nat.mul E G 0 cs → ∀ i < (expd D vs T k).length,
        rhs E b G (T - k + 1 + i) ≤ ((expd D vs T k).getD i 0 : ℝ) / S ∧ pv ≤ (expd D vs T k).getD i 0 ∧
        (i + 1 < (expd D vs T k).length → (expd D vs T k).getD i 0 ≤ (expd D vs T k).getD (i + 1) 0)
  | [], _, _, _, _, _, _, _, _, _, _, i, hi => by simp [expd] at hi
  | v :: vs, T, pv, l, cs, k, h, hT, hk, hl, hc, i, hi => by
    set X := (T - 1) * 2 ^ b with hX
    set thr := X + (X / 8 + (16 * 2 ^ b + M)) with hthr
    have hstep : T + cond (Nat.blt T D) 1 (T / D) = T + stp2 D T := by
      unfold stp2
      by_cases h : T < D
      · rw [if_pos h, show Nat.blt T D = true from Nat.ble_eq_true_of_le h]; rfl
      · rw [if_neg h, show Nat.blt T D = false from Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
    have h' : cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T 80) (run0 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0))
          (v * W)) (cells (2 ^ b) gE D M (prow b) Gl vs (T + cond (Nat.blt T D) 1 (T / D)) v (dropP X l) (dropP thr cs)) false) false = true := h
    rw [hstep] at h'
    obtain ⟨h1, h2, h3⟩ : Nat.ble pv v = true ∧ Nat.ble
          (cond (Nat.ble T 80) (run0 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0)) (v * W) = true ∧
          cells (2 ^ b) gE D M (prow b) Gl vs (T + stp2 D T) v (dropP X l) (dropP thr cs) = true := by
      revert h'
      generalize Nat.ble pv v = a
      generalize Nat.ble _ (v * W) = c
      cases a <;> cases c <;> simp
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    have hl' := dropP_ok X hl
    have hc' := dropP_ok thr hc
    have w := W_pos
    have q0 : pr2 b T 0 ≤ (W : ℕ) / W := by rw [div_self w.ne']; exact pr2_le _ _ _
    have hv : rhs E b G T ≤ v / S := by
      refine rhs_of_inv (R := _) ?_ h2
      cases h80 : Nat.ble T 80
      · exact run1_ok hG (pr2_anti b T) (fun s _ => cheb_ok b T s hT) hE Kmul_le _ _ 0 0 W 0 hl' hc' (by simp [Ky]) (Nat.zero_le _) q0
      · have h80 := Nat.le_of_ble_eq_true h80
        refine run0_ok hG (pr2_anti b T) (fun s _ => cheb_ok b T s hT) hE Kmul_le Kmul_lt (T - 1) _ _ _ 2 0 0 W 0 ?_ le_rfl hGl
          (by decide) hc' (by simp [Ky]) (Nat.zero_le _) q0
        have := prow_ok b (T - 1) (by omega)
        rwa [Nat.sub_add_cancel hT] at this
    have hs : stp2 D T ≤ T + stp2 D T := Nat.le_add_left _ _
    have ih := cells_ok (M := M) (D := D) hG hGl hE vs (T + stp2 D T) v (dropP X l) (dropP thr cs) (stp2 D T) h3 (by omega) hs hl' hc'
    have e : expd D (v :: vs) T k = List.replicate k v ++ expd D vs (T + stp2 D T) (stp2 D T) := rfl
    rw [e] at hi ⊢
    set L := expd D vs (T + stp2 D T) (stp2 D T)
    have left : ∀ i < k, (List.replicate k v ++ L).getD i 0 = v := fun i hi => by
      rw [List.getD_append _ _ _ _ (by simpa using hi)]; simp [List.getD_eq_getElem?_getD, hi]
    have right : ∀ i, k ≤ i → (List.replicate k v ++ L).getD i 0 = L.getD (i - k) 0 := fun i hi => by
      rw [List.getD_append_right _ _ _ _ (by simpa using hi)]; simp
    rw [List.length_append, List.length_replicate] at hi ⊢
    by_cases hik : i < k
    · rw [left i hik]
      refine ⟨(rhs_mono hG (by omega)).trans hv, h1, fun hi1 => ?_⟩
      by_cases h4 : i + 1 < k
      · rw [left _ h4]
      · rw [right _ (by omega)]; exact (ih (i + 1 - k) (by omega)).2.1
    · rw [right i (by omega)]
      obtain ⟨a1, a2, a3⟩ := ih (i - k) (by omega)
      refine ⟨?_, h1.trans a2, fun hi1 => ?_⟩
      · rwa [show T + stp2 D T - stp2 D T + 1 + (i - k) = T - k + 1 + i by omega] at a1
      · rw [right _ (by omega), show i + 1 - k = i - k + 1 by omega]
        exact a3 (by omega)

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (z : ℝ)

/-- `A` bounds the moments below the node. -/
def Bd (s : Shp) (A : List ℕ) : Prop := ∀ j ≤ s.cap, Mo π res z s j ≤ (A.getD j 0 : ℝ) / S

variable {π res z}

lemma cost_mono (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ} (hA : C < A.length) (hB : C < B.length) :
    ∀ t < 2 * C, cost z A B t ≤ cost z A B (t + 1) := by
  intro t ht
  have s := S_pos
  unfold cost
  have h1 : A.getD ((t + 1) / 2) 0 ≤ A.getD ((t + 1 + 1) / 2) 0 := by
    rcases (by omega : (t + 1 + 1) / 2 = (t + 1) / 2 ∨ (t + 1 + 1) / 2 = (t + 1) / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mA _ (by omega)
  have h2 : B.getD (t / 2) 0 ≤ B.getD ((t + 1) / 2) 0 := by
    rcases (by omega : (t + 1) / 2 = t / 2 ∨ (t + 1) / 2 = t / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mB _ (by omega)
  have h1' : (A.getD ((t + 1) / 2) 0 : ℝ) ≤ A.getD ((t + 1 + 1) / 2) 0 := by exact_mod_cast h1
  have h2' : (B.getD (t / 2) 0 : ℝ) ≤ B.getD ((t + 1) / 2) 0 := by exact_mod_cast h2
  have h3 : z ^ t ≤ z ^ (t + 1) := pow_le_pow_right₀ hz (by omega)
  gcongr

/-- The recursion with the tables of the children. -/
lemma join_rhs [Nonempty V] (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ}
    (hA : C < A.length) (hB : C < B.length) (b n T : ℕ) (l r : Shp) (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ C)
    (hl : Bd π res z l A) (hr : Bd π res z r B) : Mo π res z (join b n l r) T ≤ rhs (2 * C) b (cost z A B) T := by
  have hm := cost_mono hz mA mB hA hB
  have h := Mo_join π res z hz b n T l r hb hc (fun j => (A.getD j 0 : ℝ) / S) (fun j => (B.getD j 0 : ℝ) / S) hl
    (fun j hj => hr j (by omega)) (pr2 b T) (fun s _ => le_rfl) (fun s hs => hm s (by omega))
  refine h.trans ?_
  unfold rhs
  refine add_le_add (le_of_eq (by simp [cost])) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t ht _ =>
    mul_nonneg (pr2_nonneg _ _ _) (sub_nonneg.2 (hm t (mem_range.1 ht)))

lemma full_ok {zn b C : ℕ} {A B vs : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (mA : Mon A) (mB : Mon B)
    (a0 : A.getD 0 0 = S) (b0 : B.getD 0 0 = S) (h : lev zn b C A B vs = true) :
    (C < A.length ∧ C < B.length) ∧ Mon (full 200 vs) ∧ (full 200 vs).getD 0 0 = S ∧
      ∀ T < (full 200 vs).length, rhs (2 * C) b (cost z A B) T ≤ ((full 200 vs).getD T 0 : ℝ) / S := by
  simp only [lev, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have z0 : 0 ≤ z := by linarith
  have s := S_pos
  have hg := grid_ok Nat.mul z0 hzn h3 h1 h2
  have hm := cost_mono hz mA mB h1 h2
  rw [fn_eq] at h4
  have k := cells_ok hm hg (lastG_ok 0 hg (Or.inr (by omega))) vs 1 S _ _ 1 h4 le_rfl le_rfl
    (hg.okp Kmul_lt le_rfl (by decide)) (thin_ok Kmul_lt 48 2 le_rfl (by decide) hg)
  refine ⟨⟨h1, h2⟩, fun i hi => ?_, rfl, fun T hT => ?_⟩
  · simp only [full, List.length_cons] at hi ⊢
    cases i with
    | zero => exact (k 0 (by omega)).2.1
    | succ i => exact (k i (by omega)).2.2 (by omega)
  · simp only [full, List.length_cons] at hT ⊢
    cases T with
    | zero =>
      have : ∀ t, pr2 b 0 t = 0 := fun t => by simp [pr2, pT, pr]
      simp only [rhs, this, zero_mul, sum_const_zero, add_zero]
      rw [cost, show (0 + 1) / 2 = 0 from rfl, a0, b0, pow_zero, List.getD_cons_zero, div_self s.ne']
      norm_num
    | succ T =>
      have := (k T (by omega)).1
      rw [show 1 - 1 + 1 + T = T + 1 by omega] at this
      rwa [List.getD_cons_succ]

end

end ShrincsGolfCandidate.Match.Cost
