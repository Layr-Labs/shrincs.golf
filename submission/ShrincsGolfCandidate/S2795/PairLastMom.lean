import ShrincsGolfCandidate.S2795.PairLastLaw
/-! First and second moment of the last-round value for `a` signatures of one owner (`LMom.lean`). -/
set_option linter.unusedSectionVars false
namespace P512L
open P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum umean_nonneg)
open Finset

/-- `nQ`, cut off outside the box of the maxima. -/
def tN (a b c : ℕ) : ℕ := if a ≤ 10 ∧ b ≤ 15 ∧ c ≤ 20 then nQ a b c else 0
/-- Sum over a box of the maxima. -/
def bx (n1 n2 n3 : ℕ) (f : ℕ → ℕ → ℕ → ℚ) (c : ℕ → ℕ → ℕ → ℕ) (a : ℕ) : ℚ := ∑ i ∈ range (n1 + 1), ∑ j ∈ range (n2 + 1), ∑ k ∈ range (n3 + 1), D3 f i j k * (c i j k : ℚ) ^ a
def S1 : ℕ → ℚ := bx 10 15 20 (fun a b c => tN a b c) cA
def S2 : ℕ → ℚ := bx 10 15 20 (fun a b c => (tN a b c : ℚ) ^ 2) cA
def SS : ℕ → ℚ := bx 10 20 20 (fun a c d => (tN a 15 c : ℚ) * tN a 15 d) cS
def SH (a : ℕ) : ℚ := ∑ j ∈ range 16, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * (cH j k : ℚ) ^ a
def HH (a : ℕ) : ℚ := ∑ m ∈ range (a + 1), SH m * SH (a - m) * (a.choose m : ℚ)

variable {I : Type} [Fintype I] [DecidableEq I] (M : Finset I)
theorem U0_le (h l) : U0 M h l ≤ 10 := Finset.sup_le fun _ _ => u0_le _ _
theorem U1_le (h l) : U1 M h l ≤ 15 := Finset.sup_le fun _ _ => u1_le _ _
theorem U2_le (h l) : U2 M h l ≤ 20 := Finset.sup_le fun _ _ => u2_le _ _
theorem tN_U (h l) : tN (U0 M h l) (U1 M h l) (U2 M h l) = nU M h l := if_pos ⟨U0_le M h l, U1_le M h l, U2_le M h l⟩

/-- A function of three maxima. -/
theorem ex3 (f : ℕ → ℕ → ℕ → ℚ) {n1 n2 n3 : ℕ} {v0 v1 v2 : SigL → ℕ} (b0 : ∀ y, v0 y ≤ n1) (b1 : ∀ y, v1 y ≤ n2) (b2 : ∀ y, v2 y ≤ n3) (h1 : ∀ y z, f (n1 + 1) y z = 0)
    (h2 : ∀ x z, f x (n2 + 1) z = 0) (h3 : ∀ x y, f x y (n3 + 1) = 0) (h : I → SigL) :
    f (M.sup fun i => v0 (h i)) (M.sup fun i => v1 (h i)) (M.sup fun i => v2 (h i)) =
      ∑ i ∈ range (n1 + 1), ∑ j ∈ range (n2 + 1), ∑ k ∈ range (n3 + 1), D3 f i j k * if ∀ x ∈ M, v0 (h x) ≤ i ∧ v1 (h x) ≤ j ∧ v2 (h x) ≤ k then 1 else 0 := by
  rw [tel3 f (Finset.sup_le fun _ _ => b0 _) (Finset.sup_le fun _ _ => b1 _) (Finset.sup_le fun _ _ => b2 _) h1 h2 h3]
  simp only [Finset.sup_le_iff, ← forall_and]
theorem mean3 (f : ℕ → ℕ → ℕ → ℚ) {n1 n2 n3 : ℕ} {v0 v1 v2 : SigL → ℕ} (b0 : ∀ y, v0 y ≤ n1) (b1 : ∀ y, v1 y ≤ n2) (b2 : ∀ y, v2 y ≤ n3) (h1 : ∀ y z, f (n1 + 1) y z = 0)
    (h2 : ∀ x z, f x (n2 + 1) z = 0) (h3 : ∀ x y, f x y (n3 + 1) = 0) {c : ℕ → ℕ → ℕ → ℕ} (hc : ∀ i j k, cnt (fun y => v0 y ≤ i ∧ v1 y ≤ j ∧ v2 y ≤ k) = c i j k) :
    umean (I → SigL) (fun h => f (M.sup fun i => v0 (h i)) (M.sup fun i => v1 (h i)) (M.sup fun i => v2 (h i))) = bx n1 n2 n3 f c M.card / 572 ^ M.card := by
  simp only [ex3 M f b0 b1 b2 h1 h2 h3, umean_sum, umean_mul_left]
  unfold bx
  simp only [sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mean_all M fun y => v0 y ≤ i ∧ v1 y ≤ j ∧ v2 y ≤ k, hc, div_pow, mul_div_assoc]

theorem t1 (y z : ℕ) : tN 11 y z = 0 := if_neg (by omega)
theorem t2 (x z : ℕ) : tN x 16 z = 0 := if_neg (by omega)
theorem t3 (x y : ℕ) : tN x y 21 = 0 := if_neg (by omega)

theorem mean_n (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ)) = S1 M.card / 572 ^ M.card := by
  simp only [← tN_U]
  exact mean3 M (fun a b c => (tN a b c : ℚ)) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) (cnt_A l)
theorem mean_sq (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h l) = S2 M.card / 572 ^ M.card := by
  simp only [← tN_U, ← sq]
  exact mean3 M (fun a b c => (tN a b c : ℚ) ^ 2) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) (cnt_A l)

theorem nU_z {h : I → SigL} {l : Fin 4} (e : U2 M h l = 0) : nU M h l = 0 := by unfold nU; rw [e, nQ_c0]
theorem itA (A B : Prop) [Decidable A] [Decidable B] (x y : ℚ) : (x * if A then 1 else 0) * (y * if B then 1 else 0) = x * y * if A ∧ B then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]
theorem sbb : ∀ l, sb (sb l) = l := by decide
theorem u_sib (l y) : u0 (sb l) y = u0 l y ∧ (u2 (sb l) y = 0 ∨ u1 l y = 15) := by
  obtain ⟨m, k⟩ := y
  have := dg_spec k
  have e := sb2 l
  have ne : ∀ l m : Fin 4, sb l = m → l ≠ m := by decide
  have ne := ne l m
  unfold u0 u1 u2
  simp only [e, true_and]
  by_cases a : sb l = m
  · have b := ne a
    have : l.val / 2 = m.val / 2 := by rw [← e, a]
    simp [a, b, this]
  · by_cases b : l = m
    · subst b; simp [a]; omega
    · by_cases c : l.val / 2 = m.val / 2
      · simp [a, b, c]
      · simp [a, b, c]
/-- Two sibling leaves are both covered only if both have signatures below their level-1 node. -/
theorem nU_sib (h : I → SigL) (l : Fin 4) : (nU M h l : ℚ) * nU M h (sb l) = (tN (U0 M h l) 15 (U2 M h l) : ℚ) * tN (U0 M h l) 15 (U2 M h (sb l)) := by
  have e0 : ∀ l, U0 M h (sb l) = U0 M h l := fun l => by unfold U0; simp only [(u_sib l _).1]
  have e1 : ∀ l, U2 M h (sb l) ≠ 0 → U1 M h l = 15 := fun l hz => by
    obtain ⟨i, hi, hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U1_le M h l) ?_
    rw [← ((u_sib l (h i)).2.resolve_left (by omega))]
    exact Finset.le_sup (f := fun i => u1 l (h i)) hi
  have tz : ∀ a, tN a 15 0 = 0 := fun a => by unfold tN; rw [nQ_c0, ite_self]
  by_cases a : U2 M h l = 0
  · rw [nU_z M a, a, tz, Nat.cast_zero, zero_mul, zero_mul]
  by_cases b : U2 M h (sb l) = 0
  · rw [nU_z M b, b, tz, Nat.cast_zero, mul_zero, mul_zero]
  have ss : sb (sb l) = l := sbb l
  have x1 := e1 l b
  have x2 := e1 (sb l) (by rw [ss]; exact a)
  rw [← tN_U, ← tN_U, e0, x1, x2]
theorem mean_sib (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h (sb l)) = SS M.card / 572 ^ M.card := by
  simp only [nU_sib]
  exact mean3 M (fun a c d => (tN a 15 c : ℚ) * tN a 15 d) (u0_le l) (u2_le l) (u2_le (sb l)) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t3]) (fun _ _ => by simp [t3]) (cnt_S l)

/-- Leaves in different halves are both covered only if both halves have signatures. -/
theorem nU_far (h : I → SigL) {l m : Fin 4} (hl : l.val / 2 ≠ m.val / 2) : (nU M h l : ℚ) * nU M h m = (tN 10 (U1 M h l) (U2 M h l) : ℚ) * tN 10 (U1 M h m) (U2 M h m) := by
  have e1 : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → U2 M h m ≠ 0 → U0 M h l = 10 := fun l m hl hz => by
    obtain ⟨i, hi, hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U0_le M h l) ?_
    have : u0 l (h i) = 10 := by
      unfold u2 at hp
      unfold u0
      rw [if_neg]
      intro e
      rw [← e] at hp
      split_ifs at hp with a b
      · exact hl (by rw [e, a])
      · exact hl b.1.symm
      · omega
    rw [← this]
    exact Finset.le_sup (f := fun i => u0 l (h i)) hi
  have tz : ∀ b, tN 10 b 0 = 0 := fun a => by unfold tN; rw [nQ_c0, ite_self]
  by_cases a : U2 M h l = 0
  · rw [nU_z M a, a, tz, Nat.cast_zero, zero_mul, zero_mul]
  by_cases b : U2 M h m = 0
  · rw [nU_z M b, b, tz, Nat.cast_zero, mul_zero, mul_zero]
  rw [← tN_U, ← tN_U, e1 l m hl b, e1 m l hl.symm a]
theorem mean_far {l m : Fin 4} (hl : l.val / 2 ≠ m.val / 2) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h m) = HH M.card / 572 ^ M.card := by
  have ex : ∀ h l, (tN 10 (U1 M h l) (U2 M h l) : ℚ) = ∑ j ∈ range 16, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * if ∀ x ∈ M, u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k then 1 else 0 :=
    fun h l => by
      rw [tel2 (fun b c => (tN 10 b c : ℚ)) (U1_le M h l) (U2_le M h l) (fun _ => by simp [t2]) (fun _ => by simp [t3])]
      unfold U1 U2
      simp only [Finset.sup_le_iff, ← forall_and]
  have e : ∀ h, (nU M h l : ℚ) * nU M h m = ∑ j ∈ range 16, ∑ k ∈ range 21, ∑ j' ∈ range 16, ∑ k' ∈ range 21,
      D2 (fun b c => (tN 10 b c : ℚ)) j k * D2 (fun b c => (tN 10 b c : ℚ)) j' k' *
        if ∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' then 1 else 0 := fun h => by
    rw [nU_far M h hl, ex h l, ex h m, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    have i : (∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k') ↔ (∀ x ∈ M, u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ ∀ x ∈ M, u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' :=
      ⟨fun c => ⟨fun x hx => (c x hx).1, fun x hx => (c x hx).2⟩, fun c x hx => ⟨c.1 x hx, c.2 x hx⟩⟩
    simp only [i]
    exact itA _ _ _ _
  simp only [e, umean_sum, umean_mul_left]
  have e2 : ∀ j k j' k', umean (I → SigL) (fun h => if ∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' then 1 else 0) =
      (∑ s ∈ range (M.card + 1), (cH j k : ℚ) ^ s * (cH j' k' : ℚ) ^ (M.card - s) * (M.card.choose s : ℚ)) / 572 ^ M.card := fun j k j' k' => by
    rw [mean_all M fun y => (u1 l y ≤ j ∧ u2 l y ≤ k) ∧ u1 m y ≤ j' ∧ u2 m y ≤ k', cnt_H l m hl, div_pow, ← add_pow]; push_cast; rfl
  simp only [e2]
  unfold HH SH
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  generalize D2 (fun b c => (tN 10 b c : ℚ)) = D
  -- both sides are sums over `s`, `j`, `k`, `j'`, `k'`
  have r : ∀ s, (∑ j ∈ range 16, ∑ k ∈ range 21, D j k * (cH j k : ℚ) ^ s) * (∑ j ∈ range 16, ∑ k ∈ range 21, D j k * (cH j k : ℚ) ^ (M.card - s)) * (M.card.choose s : ℚ) =
      ∑ j ∈ range 16, ∑ k ∈ range 21, ∑ j' ∈ range 16, ∑ k' ∈ range 21, D j k * D j' k' * ((cH j k : ℚ) ^ s * (cH j' k' : ℚ) ^ (M.card - s) * (M.card.choose s : ℚ)) := fun s => by
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k' _ => by ring
  symm
  rw [sum_congr rfl fun s _ => r s]
  simp only [mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j' _ => ?_
  rw [sum_comm]

/-- Mean covered share for `a` signatures, and its second moment. -/
def r1 (a : ℕ) : ℚ := S1 a / (143 * 572 ^ a)
def r2 (a : ℕ) : ℚ := (S2 a + SS a + 2 * HH a) / (143 * 572 * 572 ^ a)

/-- **Same owner.** -/
theorem lastP_same (p : I → Owner) (t : Owner) : lastP p t t = r2 (sA p t) := by
  unfold lastP sA
  have e : ∀ h, cL p t h * cL p t h = (∑ l, ∑ m, (nU (clA p t) h l : ℚ) * nU (clA p t) h m) * (1 / 572 ^ 2) := fun h => by
    rw [cL_eq, ← Finset.sum_mul_sum]; ring
  simp only [e, umean_mul_right, umean_sum]
  have q : ∀ l, ∑ m, umean (I → SigL) (fun h => (nU (clA p t) h l : ℚ) * nU (clA p t) h m) = (S2 (clA p t).card + SS (clA p t).card + 2 * HH (clA p t).card) / 572 ^ (clA p t).card := fun l => by
    rw [Fin.sum_univ_four]
    have s := mean_sib (clA p t) l
    have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl
    · change umean (I → SigL) (fun h => (nU (clA p t) h 0 : ℚ) * nU (clA p t) h 1) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (I → SigL) (fun h => (nU (clA p t) h 1 : ℚ) * nU (clA p t) h 0) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (I → SigL) (fun h => (nU (clA p t) h 2 : ℚ) * nU (clA p t) h 3) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (I → SigL) (fun h => (nU (clA p t) h 3 : ℚ) * nU (clA p t) h 2) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
  simp only [q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r2
  have n : (572 : ℚ) ^ (clA p t).card ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem dA (p : I → Owner) {t t' : Owner} (ht : t ≠ t') : Disjoint (clA p t) (clA p t') :=
  disjoint_left.mpr fun i hi hj => ht (by simp only [clA, mem_filter, mem_univ, true_and] at hi hj; rw [← hi, hj])
theorem r1_eq (p : I → Owner) (t : Owner) : r1 (sA p t) = umean (I → SigL) fun h => cL p t h := by
  simp only [cL_eq, div_eq_mul_inv (∑ _, _), umean_mul_right, umean_sum, mean_n, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r1 sA
  have n : (572 : ℚ) ^ (clA p t).card ≠ 0 := by positivity
  push_cast
  field_simp
  ring
theorem r1_nn (p : I → Owner) (t : Owner) : 0 ≤ r1 (sA p t) := by
  rw [r1_eq]; simp only [cL_eq]; exact umean_nonneg fun h => by positivity
/-- **Different owners** are independent. -/
theorem lastP_diff (p : I → Owner) {t t' : Owner} (ht : t ≠ t') : lastP p t t' = r1 (sA p t) * r1 (sA p t') := by
  have d := dA p ht
  have q : ∀ l m, umean (I → SigL) (fun h => (nU (clA p t) h l : ℚ) * nU (clA p t') h m) = S1 (sA p t) / 572 ^ sA p t * (S1 (sA p t') / 572 ^ sA p t') := fun l m => by
    have ex : ∀ (M : Finset I) h l, (nU M h l : ℚ) = ∑ i ∈ range 11, ∑ j ∈ range 16, ∑ k ∈ range 21, D3 (fun a b c => (tN a b c : ℚ)) i j k *
        if ∀ x ∈ M, u0 l (h x) ≤ i ∧ u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k then 1 else 0 := fun M h l => by
      rw [← tN_U]
      exact ex3 M (fun a b c => (tN a b c : ℚ)) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) h
    have sw : ∀ (A B : ℕ → ℕ → ℕ → ℚ), (∑ i ∈ range 11, ∑ j ∈ range 16, ∑ k ∈ range 21, A i j k) * (∑ i ∈ range 11, ∑ j ∈ range 16, ∑ k ∈ range 21, B i j k) =
        ∑ i ∈ range 11, ∑ j ∈ range 16, ∑ k ∈ range 21, ∑ i' ∈ range 11, ∑ j' ∈ range 16, ∑ k' ∈ range 21, A i j k * B i' j' k' := fun A B => by
      simp only [sum_mul]; simp only [mul_sum]
    simp only [ex, sw, umean_sum]
    unfold S1 bx
    simp only [sum_div, sw]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => sum_congr rfl fun k' _ => ?_
    generalize D3 (fun a b c => (tN a b c : ℚ)) i j k = x
    generalize D3 (fun a b c => (tN a b c : ℚ)) i' j' k' = y
    have e : ∀ h : I → SigL, x * (if ∀ z ∈ clA p t, u0 l (h z) ≤ i ∧ u1 l (h z) ≤ j ∧ u2 l (h z) ≤ k then (1 : ℚ) else 0) *
        (y * if ∀ z ∈ clA p t', u0 m (h z) ≤ i' ∧ u1 m (h z) ≤ j' ∧ u2 m (h z) ≤ k' then 1 else 0) = x * y *
        ((if ∀ z ∈ clA p t, u0 l (h z) ≤ i ∧ u1 l (h z) ≤ j ∧ u2 l (h z) ≤ k then (1 : ℚ) else 0) *
          if ∀ z ∈ clA p t', u0 m (h z) ≤ i' ∧ u1 m (h z) ≤ j' ∧ u2 m (h z) ≤ k' then 1 else 0) := fun h => by ring
    simp only [e, umean_mul_left]
    rw [mean_two d (fun y => u0 l y ≤ i ∧ u1 l y ≤ j ∧ u2 l y ≤ k) fun y => u0 m y ≤ i' ∧ u1 m y ≤ j' ∧ u2 m y ≤ k', cnt_A, cnt_A, div_pow, div_pow]
    unfold sA
    ring
  unfold lastP
  have e : ∀ h, cL p t h * cL p t' h = (∑ l, ∑ m, (nU (clA p t) h l : ℚ) * nU (clA p t') h m) * (1 / 572 ^ 2) := fun h => by
    rw [cL_eq, cL_eq, ← Finset.sum_mul_sum]; ring
  simp only [e, umean_mul_right, umean_sum, q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r1
  have n : (572 : ℚ) ^ sA p t ≠ 0 := by positivity
  have n' : (572 : ℚ) ^ sA p t' ≠ 0 := by positivity
  push_cast
  field_simp
  ring
end P512L
