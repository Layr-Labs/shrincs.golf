import ShrincsGolfCandidate.Match.CostEval

/-! Soundness of the cost evaluation. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

lemma S_pos : (0 : ℝ) < S := by norm_num [S]
lemma W_pos : (0 : ℝ) < W := by norm_num [W]

lemma up_ge {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x * S ≤ a) (hb : y * S ≤ b) : x * y * S ≤ up a b := by
  have h1 : (a * b : ℝ) ≤ S * (up a b : ℕ) := by
    have : a * b < S * (a * b / S + 1) := Nat.lt_mul_div_succ _ (by decide)
    exact_mod_cast this.le
  have h2 : x * S * (y * S) ≤ a * b := mul_le_mul ha hb (mul_nonneg hy S_pos.le) (Nat.cast_nonneg _)
  have : S * (x * y * S) ≤ (S : ℝ) * (up a b : ℕ) := by nlinarith
  exact le_of_mul_le_mul_left this S_pos

/-! ### Means over sparse points -/

section pts
variable (key : ℕ → ℕ → ℕ) (E : ℕ) (G P : ℕ → ℝ)

/-- Key of a length. -/
def Ky (s : ℕ) : ℕ := key ((s + 1) / 2) (s / 2)

/-- Points with growing keys, each with a bound for the cost. -/
def Okp : ℕ → Pl → Prop
  | _, .nil => True
  | p0, .cons p g t => (∃ s ≤ E, p = Ky key s ∧ G s * S ≤ g) ∧ p0 < p ∧ Okp p t

/-- All points `t, t + 1, ..., E`. -/
def Sq : ℕ → Pl → Prop
  | t, .nil => t = E + 1
  | t, .cons p g l => t ≤ E ∧ p = Ky key t ∧ G t * S ≤ g ∧ Sq (t + 1) l

/-- What is left of the sum. -/
noncomputable def Dd (s : ℕ) : ℝ := ∑ t ∈ Ico s E, P t * (G (t + 1) - G t)

def Inv (R s q acc : ℕ) : Prop := (acc : ℝ) + W * S * (Dd E G P s + q / W * G s) ≤ R

variable {key E G P}

lemma Okp.mono {p0 p1 : ℕ} (h : p0 ≤ p1) : ∀ {l}, Okp key E G p1 l → Okp key E G p0 l
  | .nil, _ => trivial
  | .cons _ _ _, ⟨a, b, c⟩ => ⟨a, h.trans_lt b, c⟩

lemma ok_head {p0 p : ℕ} : ∀ {l}, Okp key E G p0 l → p < headP l → Okp key E G p l
  | .nil, _, _ => trivial
  | .cons _ _ _, ⟨a, _, c⟩, h => ⟨a, h, c⟩

lemma dropP_ok (X : ℕ) : ∀ {l p0}, Okp key E G p0 l → Okp key E G p0 (dropP X l)
  | .nil, _, _ => trivial
  | .cons p g t, p0, h => by
    change Okp key E G p0 (cond (Nat.ble p X) (dropP X t) (.cons p g t))
    cases Nat.ble p X
    · exact h
    · exact dropP_ok X (h.2.2.mono h.2.1.le)

lemma Sq.okp (hK : ∀ s, 2 ≤ s → Ky key s < Ky key (s + 1)) : ∀ {l t p0}, 2 ≤ t → p0 < Ky key t → Sq key E G t l → Okp key E G p0 l
  | .nil, _, _, _, _, _ => trivial
  | .cons _ _ _, t, _, ht, hp, ⟨a, b, c, d⟩ => ⟨⟨t, a, b, c⟩, b ▸ hp, Sq.okp hK (by omega) (b ▸ hK t ht) d⟩

lemma thin_ok (hK : ∀ s, 2 ≤ s → Ky key s < Ky key (s + 1)) (D : ℕ) : ∀ {l t p0} (n : ℕ), 2 ≤ t → p0 < Ky key t →
    Sq key E G t l → Okp key E G p0 (thin D l t n)
  | .nil, _, _, _, _, _, _ => trivial
  | .cons p g l, t, p0, n, ht, hp, ⟨a, b, c, d⟩ => by
    change Okp key E G p0 (cond (Nat.beq t n) (.cons p g (thin D l (t + 1) (t + 1 + t / D))) (thin D l (t + 1) n))
    cases Nat.beq t n
    · exact thin_ok hK D n (by omega) (hp.trans (hK t ht)) d
    · exact ⟨⟨t, a, b, c⟩, b ▸ hp, thin_ok hK D _ (by omega) (b ▸ hK t ht) d⟩

lemma lastG_ok : ∀ {l t} (d : ℕ), Sq key E G t l → (G E * S ≤ d ∧ t = E + 1 ∨ t ≤ E) → G E * S ≤ lastG l d
  | .nil, t, d, h, h' => by
    have : t = E + 1 := h
    rcases h' with h' | h'
    · exact h'.1
    · omega
  | .cons p g l, t, d, ⟨a, _, c, e⟩, _ => by
    refine lastG_ok (l := l) g e ?_
    by_cases ht : t = E
    · subst ht; exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (by omega)

variable (hG : ∀ t < E, G t ≤ G (t + 1)) (hP : ∀ s t, s ≤ t → P t ≤ P s)

include hG in
lemma G_mono {s t : ℕ} (h : s ≤ t) (ht : t ≤ E) : G s ≤ G t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih => exact (ih (by omega)).trans (hG t (by omega))

include hG hP in
lemma Dd_step {s s' : ℕ} (h : s ≤ s') (hs' : s' ≤ E) {c : ℝ} (hc : P s ≤ c) :
    Dd E G P s ≤ c * (G s' - G s) + Dd E G P s' := by
  unfold Dd
  rw [← sum_Ico_consecutive _ h hs']
  refine add_le_add_left ?_ _
  rw [← sum_Ico_sub G h, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mem_Ico] at ht
  exact mul_le_mul_of_nonneg_right ((hP s t ht.1).trans hc) (sub_nonneg.2 (hG t (by omega)))

include hG hP in
lemma one_ok {s s' v g q acc : ℕ} {k : ℕ → ℕ → ℕ} (h : s ≤ s') (hs' : s' ≤ E) (hq : P s ≤ q / W) (hv : P s' ≤ v / W)
    (hg : G s' * S ≤ g) (hk : ∀ s'' q' acc' : ℕ, s'' ≤ s' → P s'' ≤ q' / W → Inv E G P (k q' acc') s'' q' acc') :
    Inv E G P (one v g q acc k) s q acc := by
  have e : one v g q acc k = cond (Nat.blt v q) (k v (acc + g * (q - v))) (k q acc) := rfl
  rw [e]
  cases hb : Nat.blt v q
  · exact hk s q acc h hq
  · have hvq : v < q := Nat.le_of_ble_eq_true hb
    have h1 := hk s' v (acc + g * (q - v)) le_rfl hv
    have h2 := Dd_step hG hP h hs' hq
    unfold Inv at h1 ⊢
    refine le_trans ?_ h1
    have w := W_pos
    have h3 : W * S * Dd E G P s ≤ W * S * (q / W * (G s' - G s) + Dd E G P s') :=
      mul_le_mul_of_nonneg_left h2 (by have := S_pos; positivity)
    have h4 : (W : ℝ) * S * (q / W * (G s' - G s) + Dd E G P s') = q * (G s' * S) - q * (G s * S) + W * S * Dd E G P s' := by
      field_simp
    have h5 : (W : ℝ) * S * (q / W * G s) = q * (G s * S) := by field_simp
    have h6 : (W : ℝ) * S * (v / W * G s') = v * (G s' * S) := by field_simp
    have h7 : ((q : ℝ) - v) * (G s' * S) ≤ (q - v) * g :=
      mul_le_mul_of_nonneg_left hg (sub_nonneg.2 (by exact_mod_cast hvq.le))
    rw [mul_add, mul_add, h5, h6]
    push_cast [Nat.cast_sub hvq.le]
    nlinarith

variable {u : ℕ → ℕ} {gE : ℕ} (hu : ∀ s ≤ E, P s ≤ u (Ky key s) / W) (hE : G E * S ≤ gE)
  (hK' : ∀ s t, Ky key s < Ky key t → s ≤ t)

include hG hP hu hE hK' in
lemma run_ok : ∀ (l : Pl) (p0 s q acc : ℕ), Okp key E G p0 l → Ky key s ≤ p0 → s ≤ E → P s ≤ q / W →
    Inv E G P (run u gE l q acc) s q acc
  | .nil, p0, s, q, acc, _, _, hs, hq => by
    have h := Dd_step hG hP hs le_rfl hq
    have e : run u gE .nil q acc = acc + q * gE := rfl
    have e2 : Dd E G P E = 0 := by simp [Dd]
    have w := W_pos
    rw [e2, add_zero] at h
    unfold Inv
    rw [e]; push_cast
    have h3 : (W : ℝ) * S * (Dd E G P s + q / W * G s) ≤ W * S * (q / W * G E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := S_pos; positivity)
    have h4 : (W : ℝ) * S * (q / W * G E) = q * (G E * S) := by field_simp
    have h5 : (q : ℝ) * (G E * S) ≤ q * gE := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
    linarith
  | .cons p g t, p0, s, q, acc, ⟨⟨s', a, b, c⟩, d, e⟩, hp, hs, hq => by
    have hss : s ≤ s' := hK' s s' (by rw [← b]; omega)
    refine one_ok hG hP (s' := s') hss a hq (by rw [b]; exact hu s' a) c fun s'' q' acc' h1 h2 => ?_
    by_cases h3 : Ky key s'' ≤ p
    · exact run_ok t p s'' q' acc' e h3 (by omega) h2
    · exact absurd (hK' s' s'' (by rw [← b]; omega)) (by
        intro h4
        have : s'' = s' := by omega
        exact h3 (by rw [this, b]))

include hG hP hu hE hK' in
lemma run1_ok (cs : Pl) : ∀ (l : Pl) (p0 s q acc : ℕ), Okp key E G p0 l → Okp key E G p0 cs → Ky key s ≤ p0 → s ≤ E →
    P s ≤ q / W → Inv E G P (run1 u gE (headP cs) cs l q acc) s q acc
  | .nil, p0, s, q, acc, _, hc, hp, hs, hq => run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
  | .cons p g t, p0, s, q, acc, ⟨⟨s', a, b, c⟩, d, e⟩, hc, hp, hs, hq => by
    change Inv E G P (cond (Nat.blt p (headP cs)) (one (u p) g q acc (run1 u gE (headP cs) cs t)) (run u gE cs q acc)) s q acc
    cases hb : Nat.blt p (headP cs)
    · exact run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
    · have hc' := ok_head hc (Nat.le_of_ble_eq_true hb)
      have hss : s ≤ s' := hK' s s' (by rw [← b]; omega)
      refine one_ok hG hP (s' := s') hss a hq (by rw [b]; exact hu s' a) c fun s'' q' acc' h1 h2 => ?_
      by_cases h3 : Ky key s'' ≤ p
      · exact run1_ok cs t p s'' q' acc' e hc' h3 (by omega) h2
      · exact absurd (hK' s' s'' (by rw [← b]; omega)) (by
          intro h4
          have : s'' = s' := by omega
          exact h3 (by rw [this, b]))

/-- Rows for the lengths `t, t + 1, ...`. -/
def Rw (P : ℕ → ℝ) (T : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | t, r :: rs => P t ≤ (ent r T * 4096 : ℕ) / W ∧ Rw P T (t + 1) rs

include hG hP hu hE hK' in
lemma run0_ok (hK : ∀ s, 2 ≤ s → Ky key s < Ky key (s + 1)) (T : ℕ) (cs : Pl) : ∀ (rs : List ℕ) (l : Pl) (t p0 s q acc : ℕ), Rw P T t rs →
    2 ≤ t → Sq key E G t l → p0 < Ky key t → Okp key E G p0 cs → Ky key s ≤ p0 → s ≤ E →
    P s ≤ q / W → Inv E G P (run0 u gE (headP cs) T cs rs l q acc) s q acc
  | [], l, t, p0, s, q, acc, _, ht, hl, hpt, hc, hp, hs, hq =>
    run1_ok hG hP hu hE hK' cs l p0 s q acc (hl.okp hK ht hpt) hc hp hs hq
  | r :: rs, .nil, t, p0, s, q, acc, _, ht, hl, hpt, hc, hp, hs, hq => run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
  | r :: rs, .cons p g l, t, p0, s, q, acc, hr, ht, ⟨a, b, c, e⟩, hpt, hc, hp, hs, hq => by
    change Inv E G P (cond (Nat.blt p (headP cs)) (one (u p) g q acc fun q acc => one (ent r T * 4096) g q acc
      (run0 u gE (headP cs) T cs rs l)) (run u gE cs q acc)) s q acc
    cases hb : Nat.blt p (headP cs)
    · exact run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
    · have hc' := ok_head hc (Nat.le_of_ble_eq_true hb)
      have hss : s ≤ t := hK' s t (by omega)
      refine one_ok hG hP (s' := t) hss a hq (by rw [b]; exact hu t a) c fun s1 q1 acc1 h1 h2 => ?_
      refine one_ok hG hP (s' := t) h1 a h2 hr.1 c fun s2 q2 acc2 h3 h4 => ?_
      have h5 : Ky key s2 ≤ p := by
        by_contra h
        have h6 := hK' t s2 (by omega)
        have : s2 = t := by omega
        exact h (by rw [this, b])
      exact run0_ok hK T cs rs l (t + 1) p s2 q2 acc2 hr.2 (by omega) e (b ▸ hK t ht) hc' h5 (by omega) h4

end pts

/-! ### The grid -/

/-- Cost of `s` entries, from the tables of the children. -/
noncomputable def cost (z : ℝ) (A B : List ℕ) (s : ℕ) : ℝ :=
  z ^ s * ((A.getD ((s + 1) / 2) 0 : ℝ) / S * ((B.getD (s / 2) 0 : ℝ) / S))

lemma cost_ge {z : ℝ} (hz : 0 ≤ z) {A B : List ℕ} {s x : ℕ} (hx : z ^ s * S ≤ x) :
    cost z A B s * S ≤ up (up x (A.getD ((s + 1) / 2) 0)) (B.getD (s / 2) 0) := by
  have := S_pos
  unfold cost
  rw [← mul_assoc]
  refine up_ge (by positivity) (by positivity) (up_ge (by positivity) (by positivity) hx ?_) ?_
  · rw [div_mul_cancel₀ _ this.ne']
  · rw [div_mul_cancel₀ _ this.ne']

lemma pts_ok (key : ℕ → ℕ → ℕ) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn) (A B : List ℕ) (C : ℕ) :
    ∀ (Bs : List ℕ) (j x : ℕ) (As : List ℕ), z ^ (2 * j) * S ≤ x → Bs.length + j = C + 1 → As.length + (j + 1) = C + 1 →
      (∀ i < Bs.length, Bs.getD i 0 = B.getD (j + i) 0) → (∀ i < As.length, As.getD i 0 = A.getD (j + 1 + i) 0) →
      Sq key (2 * C) (cost z A B) (2 * j) (pts key zn Bs j x (A.getD j 0) As)
  | [], j, x, As, _, h1, h2, _, _ => by simp at h1; omega
  | b :: Bs, j, x, As, hx, h1, h2, hB, hA => by
    have hb : b = B.getD j 0 := by simpa using hB 0 (by simp)
    have g1 := cost_ge (A := A) (B := B) hz hx
    rw [show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega, ← hb] at g1
    simp only [List.length_cons] at h1
    refine ⟨by omega, by rw [Ky, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega], g1, ?_⟩
    cases As with
    | nil =>
      simp only [List.length_nil] at h2
      change 2 * j + 1 = 2 * C + 1
      omega
    | cons a As =>
      simp only [List.length_cons] at h2
      have ha : a = A.getD (j + 1) 0 := by simpa using hA 0 (by simp)
      have hx1 : z ^ (2 * j + 1) * S ≤ up x zn := by
        rw [pow_succ]; exact up_ge (by positivity) hz hx hzn
      have hx2 : z ^ (2 * (j + 1)) * S ≤ up (up x zn) zn := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]; exact up_ge (by positivity) hz hx1 hzn
      have g2 := cost_ge (A := A) (B := B) hz hx1
      rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega, ← hb, ← ha] at g2
      refine ⟨by omega, by rw [Ky, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega], g2, ?_⟩
      have := pts_ok key hz hzn A B C Bs (j + 1) _ As hx2 (by omega) (by omega)
        (fun i hi => by
          have := hB (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; ring)
        (fun i hi => by
          have := hA (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; ring)
      rw [← ha] at this
      exact this

lemma grid_ok (key : ℕ → ℕ → ℕ) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn) {A B : List ℕ} {C : ℕ}
    (hC : 0 < C) (hA : C < A.length) (hB : C < B.length) :
    Sq key (2 * C) (cost z A B) 2 (grid key zn C A B) := by
  have t : ∀ (L : List ℕ) (k n i : ℕ), i < n → ((L.drop k).take n).getD i 0 = L.getD (k + i) 0 := by
    intro L k n i hi
    simp [List.getD_eq_getElem?_getD, hi]
  refine pts_ok key hz hzn A B C _ 1 _ _ ?_ ?_ ?_ ?_ ?_
  · rw [mul_one, pow_two]; exact up_ge hz hz hzn hzn
  · simp; omega
  · simp; omega
  · intro i hi
    rw [← List.drop_one]
    exact t B 1 C i (by simp at hi; omega)
  · intro i hi
    rw [← List.drop_one, ← List.drop_one, List.drop_drop]
    exact t A 2 (C - 1) i (by simp at hi; omega)

end ShrincsGolfCandidate.Match.Cost
