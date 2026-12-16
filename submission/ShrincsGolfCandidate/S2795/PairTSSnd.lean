-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairTSCnt
import ShrincsGolfCandidate.S2795.PairTSProg

/-!
# The kernel program computes the two-leaf sum of one owner (`TSnd.lean`)
-/
namespace P512S
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset P512L P512T PD0
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab get_tab get_eq fo_eq sumR)

theorem ad_eq {α : Type} (f : α → ℕ) (l : List α) : ad f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a + ·) ih
theorem adR (f : ℕ → ℕ) (n : ℕ) : ad f (List.range n) = ∑ i ∈ range n, f i := by rw [ad_eq, sumR]

noncomputable def gq (t : ℕ × ℕ × ℕ) : ℕ := fc t.1 t.2.1 t.2.2
noncomputable def gr (t : ℕ × ℕ × ℕ) : List ℕ := gp t.1 t.2.1 t.2.2

theorem gl_sum (i S : ℕ) (f : List ℕ → ℕ) (hf : ∀ e, get 0 e i = 0 → f e = 0) :
    ((ad f (gl i S) : ℕ) : ℤ) = ∑ t ∈ Gd, if gq t = S then (f (gr t) : ℤ) else 0 := by
  have key : ∀ l : List ℕ, ((fo (fun k r => fn1 (gp (Nat.div k 80) (Nat.mod (Nat.div k 8) 10) (Nat.mod k 8)) fun e =>
      cond (Nat.beq (get 0 e 0) S) (cond (Nat.beq (get 0 e i) 0) r (e :: r)) r) [] l).map f).sum =
        (l.map fun k => if gq (k / 80, k / 8 % 10, k % 8) = S then f (gr (k / 80, k / 8 % 10, k % 8)) else 0).sum := fun l => by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      refine (congrArg (fun r => (List.map f r).sum) ((fn1_eq _ _).trans ((cond_beq _ _ _ _).trans (if_congr Iff.rfl (cond_beq _ _ _ _) rfl)))).trans ?_
      have e0 : get 0 (gp (Nat.div k 80) (Nat.mod (Nat.div k 8) 10) (Nat.mod k 8)) 0 = gq (k / 80, k / 8 % 10, k % 8) := rfl
      rw [e0]
      split_ifs with h1 h2
      · rw [show f (gr (k / 80, k / 8 % 10, k % 8)) = 0 from hf _ h2, zero_add]; rfl
      · rw [List.map_cons, List.sum_cons]; rfl
      · rw [zero_add]; rfl
  rw [ad_eq]
  unfold gl Gd
  rw [key, sumR, Nat.cast_sum, sum_product]
  simp only [sum_product]
  rw [← sum800 fun a b c => if gq (a, b, c) = S then (f (gr (a, b, c)) : ℤ) else 0]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

/-- Two lists. -/
theorem sp_eq (d Y V a : ℕ) {i j : ℕ} (S T : ℕ) : ((sp d Y V a i j (gl i S) (gl j T) : ℕ) : ℤ) = ∑ t ∈ Gd, ∑ u ∈ Gd, if gq t = S ∧ gq u = T then
    ((get 0 (gr t) i : ℕ) : ℤ) * ((get 0 (gr u) j : ℕ) : ℤ) * (ug d Y V (gr t) (gr u) (mi (ka d (gr t)) (ka d (gr u))) (mi (kb d (gr t)) (kb d (gr u))) : ℤ) ^ a else 0 := by
  have tr : ∀ e f, P512T.trm d Y V a i j e f = get 0 e i * get 0 f j * ug d Y V e f (mi (ka d e) (ka d f)) (mi (kb d e) (kb d f)) ^ a := fun e f => rfl
  unfold sp
  rw [gl_sum i S _ fun e he => by rw [ad_eq, List.map_congr_left fun f _ => (tr e f).trans (by rw [he, zero_mul, zero_mul])]; simp]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [gl_sum j T _ fun f hf => by rw [tr, hf]; simp]
    refine sum_congr rfl fun u _ => ?_
    simp only [h, true_and, tr]
    split_ifs <;> push_cast <;> rfl
  · exact (sum_eq_zero fun u _ => if_neg fun h' => h h'.1).symm

/-! ### Weight of one own signature -/
theorem mi_eq (a b : ℕ) : mi a b = min a b := by unfold mi; rw [cond_ble, Nat.min_def]

theorem LW_ex (a b c x y z p q : ℕ) : LW ![a, b, c] ![x, y, z] p q =
    if ((a ≤ 8 → 0 ≠ p) ∧ (b ≤ 8 → 1 ≠ p) ∧ (c ≤ 6 → 2 ≠ p)) ∧ (x ≤ 8 → 0 ≠ q) ∧ (y ≤ 8 → 1 ≠ q) ∧ (z ≤ 6 → 2 ≠ q) then
      Tc (min (if 0 < p then a else 9) (if 0 < q then x else 9)) (min (if 1 < p then b else 9) (if 1 < q then y else 9)) (min (if 2 < p then c else 7) (if 2 < q then z else 7)) else 0 := by
  unfold LW
  refine if_congr (and_congr ?_ ?_) rfl rfl <;> rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ] <;> simp [cp]
set_option maxHeartbeats 2000000 in
theorem ug_eq (Y V : ℕ) {d : ℕ} (hd : d < 3) {t u : ℕ × ℕ × ℕ} (ht : t ∈ Gd) (hu : u ∈ Gd) :
    (ug d Y V (gr t) (gr u) (mi (ka d (gr t)) (ka d (gr u))) (mi (kb d (gr t)) (kb d (gr u))) : ℤ) = UU d (vc t) (vc u) Y V := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨x, y, z⟩ := u
  simp only [Gd, mem_product, mem_range] at ht hu
  obtain ⟨ha, hb, hc⟩ := ht
  obtain ⟨hx, hy, hz⟩ := hu
  have t52 : Tc 9 9 7 = 47 := by decide +kernel
  have g : ∀ p q r, p < 10 → q < 10 → r < 8 → g3 TT p q r = Tc p q r := fun p q r h1 h2 h3 => TT_eq h1 h2 h3
  have ma : min a x < 10 := by omega
  have mb : min b y < 10 := by omega
  have s3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rw [mi_eq, mi_eq]
  have q0 : min a 9 = a := by omega
  have q1 : min b 9 = b := by omega
  have q2 : min c 7 = c := by omega
  have q3 : min 9 x = x := by omega
  have q4 : min 9 y = y := by omega
  have q5 : min 7 z = z := by omega
  have E : ∀ m n, ug d Y V (gr (a, b, c)) (gr (x, y, z)) m n = cw d m n + (get 0 [cond (Nat.ble x 8) 0 1, cond (Nat.ble y 8) 0 1, cond (Nat.ble z 6) 0 1] d * aw d Y a b c m n +
      get 0 [cond (Nat.ble a 8) 0 1, cond (Nat.ble b 8) 0 1, cond (Nat.ble c 6) 0 1] d * aw d V x y z m n) := fun m n => by
    rcases s3 with rfl | rfl | rfl <;> rfl
  rw [E]
  rcases s3 with rfl | rfl | rfl
  · change ((0 + (cond (Nat.ble x 8) 0 1 * (g3 TT a b c * Y + (cond (Nat.ble c 6) 0 (g3 TT a b 7) + cond (Nat.ble b 8) 0 (2 * g3 TT a 9 7))) +
      cond (Nat.ble a 8) 0 1 * (g3 TT x y z * V + (cond (Nat.ble z 6) 0 (g3 TT x y 7) + cond (Nat.ble y 8) 0 (2 * g3 TT x 9 7)))) : ℕ) : ℤ) = _
    simp only [cond_ble]
    simp only [UU, vc, PT, LW_ex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [q0, q1, q2, q3, q4, q5]
    rw [g a b c ha hb hc, g a b 7 ha hb (by omega), g a 9 7 ha (by omega) (by omega), g x y z hx hy hz, g x y 7 hx hy (by omega), g x 9 7 hx (by omega) (by omega)]
    by_cases h1 : a ≤ 8 <;> by_cases h2 : b ≤ 8 <;> by_cases h3 : c ≤ 6 <;> by_cases h4 : x ≤ 8 <;> by_cases h5 : y ≤ 8 <;> by_cases h6 : z ≤ 6 <;>
      simp only [← not_le, min_le_iff, h1, h2, h3, h4, h5, h6, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, or_self, and_self, if_true, if_false] <;> push_cast <;> ring
  · change (((cond (Nat.ble (min (1 * a) (1 * x)) 8) 0 188) + (cond (Nat.ble y 8) 0 1 * (g3 TT (min (1 * a) (1 * x)) b c * Y + cond (Nat.ble c 6) 0 (g3 TT (min (1 * a) (1 * x)) b 7)) +
      cond (Nat.ble b 8) 0 1 * (g3 TT (min (1 * a) (1 * x)) y z * V + cond (Nat.ble z 6) 0 (g3 TT (min (1 * a) (1 * x)) y 7))) : ℕ) : ℤ) = _
    simp only [cond_ble, one_mul]
    simp only [UU, vc, PT, LW_ex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [q1, q2, q4, q5, t52]
    rw [g _ b c ma hb hc, g _ b 7 ma hb (by omega), g _ y z ma hy hz, g _ y 7 ma hy (by omega)]
    by_cases h1 : a ≤ 8 <;> by_cases h2 : b ≤ 8 <;> by_cases h3 : c ≤ 6 <;> by_cases h4 : x ≤ 8 <;> by_cases h5 : y ≤ 8 <;> by_cases h6 : z ≤ 6 <;>
      simp only [← not_le, min_le_iff, h1, h2, h3, h4, h5, h6, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, or_self, and_self, if_true, if_false] <;> push_cast <;> ring
  · change (((cond (Nat.ble (min (1 * a) (1 * x)) 8) 0 188) + (cond (Nat.ble (min (1 * b) (1 * y)) 8) 0 (2 * g3 TT (min (1 * a) (1 * x)) 9 7)) +
      (cond (Nat.ble z 6) 0 1 * (g3 TT (min (1 * a) (1 * x)) (min (1 * b) (1 * y)) c * Y) + cond (Nat.ble c 6) 0 1 * (g3 TT (min (1 * a) (1 * x)) (min (1 * b) (1 * y)) z * V)) : ℕ) : ℤ) = _
    simp only [cond_ble, one_mul]
    simp only [UU, vc, PT, LW_ex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [q2, q5, t52]
    rw [g _ _ c ma mb hc, g _ _ z ma mb hz, g _ 9 7 ma (by omega) (by omega)]
    by_cases h1 : a ≤ 8 <;> by_cases h2 : b ≤ 8 <;> by_cases h3 : c ≤ 6 <;> by_cases h4 : x ≤ 8 <;> by_cases h5 : y ≤ 8 <;> by_cases h6 : z ≤ 6 <;>
      simp only [← not_le, min_le_iff, h1, h2, h3, h4, h5, h6, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, or_self, and_self, if_true, if_false] <;> push_cast <;> ring

end P512S
