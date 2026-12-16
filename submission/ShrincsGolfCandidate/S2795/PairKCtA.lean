-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKVb
import ShrincsGolfCandidate.S2795.PairKZa
import ShrincsGolfCandidate.S2795.PairKRc
import ShrincsGolfCandidate.S2795.PairKVc
import ShrincsGolfCandidate.S2795.PairKZf
import ShrincsGolfCandidate.S2795.PairLinkB

namespace P512V
open Finset P512S P512P P512K
open P512G (rd P64 t3 get tab get_tab al al_ok)
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
/-! ### Closed forms -/
theorem mgR_sy {q : ℕ} {K : Tb3} {E : ℕ → ℕ → ℚ} (sy : ∀ x y, x + y ≤ q → E x y = E y x) (a b a' b' : ℕ) : mgR q K E a b a' b' = mgR q K E a' b' a b := by
  unfold mgR
  rw [sum_comm' (s' := fun y => range (q - y + 1)) (t' := range (q + 1)) fun x y => by simp only [mem_range]; omega]
  refine sum_congr rfl fun y hy => sum_congr rfl fun y' hy' => ?_
  have hy := mem_range.mp hy; have hy' := mem_range.mp hy'
  rw [sy y y' (by omega)]
  by_cases h : y ≤ q - a' - b' ∧ y' ≤ q - a - b
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg fun h' => h h'.symm]
theorem mgR_c1 {q : ℕ} {κ : ℚ} {K : Tb3} {E : ℕ → ℕ → ℚ} (κ0 : 0 ≤ κ) (k0 : ∀ a b y, 0 ≤ K a b y) (e0 : ∀ x y, 0 ≤ E x y) (sy : ∀ x y, x + y ≤ q → E x y = E y x) (h0 : ∀ b y, b + 1 ≤ q → K 0 (b + 1) y ≤ κ * K 0 b y)
    (hz : ∀ a b y, 1 ≤ a → a + b ≤ q → a + b < y → K a b y = 0) (hc : ∀ a b z, a + b + z + 1 ≤ q → ∑ y ∈ range (q - z + 1), K a (b + 1) y * E z y ≤ κ * ∑ y ∈ range (q - z + 1), K a b y * E z y)
    {a b a' b' : ℕ} (h : a + b + a' + b' + 1 ≤ q) : mgR q K E a (b + 1) a' b' ≤ κ * mgR q K E a b a' b' := by
  unfold mgR
  rw [mul_sum]
  refine sum_le_sum fun z hz' => ?_
  have hz' := mem_range.mp hz'
  have p : ∀ b y, 0 ≤ K a b y * K a' b' z * E y z := fun b y => mul_nonneg (mul_nonneg (k0 _ _ _) (k0 _ _ _)) (e0 _ _)
  by_cases c : a + b + z + 1 ≤ q
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases d : y ≤ q - a' - b'
      · rw [if_pos ⟨d, by omega⟩, if_pos ⟨d, by omega⟩]
        calc _ ≤ κ * K 0 b y * K a' b' z * E y z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h0 b y (by omega)) (k0 _ _ _)) (e0 _ _)
          _ = _ := by ring
      · rw [if_neg fun h => d h.1, if_neg fun h => d h.1, mul_zero]
    · have e : ∀ b₁, b₁ ≤ b + 1 → (∑ y ∈ range (q - z + 1), if y ≤ q - a' - b' ∧ z ≤ q - a - b₁ then K a b₁ y * K a' b' z * E y z else 0) = K a' b' z * ∑ y ∈ range (q - z + 1), K a b₁ y * E z y := fun b₁ hb => by
        rw [mul_sum]
        refine sum_congr rfl fun y hy => ?_
        have hy := mem_range.mp hy
        rw [sy z y (by omega)]
        by_cases d : y ≤ q - a' - b'
        · rw [if_pos ⟨d, by omega⟩]; ring
        · rw [if_neg fun h => d h.1, hz a b₁ y ha (by omega) (by omega)]; ring
      rw [e (b + 1) le_rfl, e b (by omega)]
      calc _ ≤ K a' b' z * (κ * ∑ y ∈ range (q - z + 1), K a b y * E z y) := mul_le_mul_of_nonneg_left (hc a b z c) (k0 _ _ _)
        _ = _ := by ring
  · rw [sum_eq_zero fun y _ => if_neg fun h => by omega]
    exact mul_nonneg κ0 (sum_nonneg fun y _ => by split_ifs <;> [exact p b y; exact le_rfl])
theorem mgR_ge {q : ℕ} {K K' : Tb3} {E : ℕ → ℕ → ℚ} (hq : q ≤ 28) (k0 : ∀ a b y, 0 ≤ K' a b y) (e0 : ∀ x y, 0 ≤ E x y) (hK : ∀ a b y, a + b ≤ 28 → y ≤ a + b → 0 ≤ K a b y ∧ K a b y ≤ K' a b y)
    {a b a' b' : ℕ} (h : a + b + a' + b' ≤ q) : mg2 K E a b a' b' ≤ mgR q K' E a b a' b' := by
  have p : ∀ y y', 0 ≤ K' a b y * K' a' b' y' * E y y' := fun y y' => mul_nonneg (mul_nonneg (k0 _ _ _) (k0 _ _ _)) (e0 _ _)
  have n : ∀ y y', 0 ≤ if y ≤ q - a' - b' ∧ y' ≤ q - a - b then K' a b y * K' a' b' y' * E y y' else 0 := fun y y' => by split_ifs <;> [exact p y y'; exact le_rfl]
  unfold mg2 mgR
  rw [sum_comm]
  refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (show a' + b' + 1 ≤ q + 1 by omega)) fun z _ _ => sum_nonneg fun y _ => n y z)
  have hz := mem_range.mp hz
  refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (show a + b + 1 ≤ q - z + 1 by omega)) fun y _ _ => n y z)
  have hx := mem_range.mp hx
  rw [if_pos ⟨by omega, by omega⟩]
  obtain ⟨u, v⟩ := hK a b x (by omega) (by omega); obtain ⟨u', v'⟩ := hK a' b' z (by omega) (by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul v v' u' (k0 _ _ _)) (e0 _ _)

/-! ### The raised tables -/
theorem rHz_s (k : ℕ) (T : T2) (n : ℕ) : rHz k T (n + 1) = (tab 29 fun y => mx (cond (Nat.ble y (27 -. n)) (rd 8 P64 T 0 (27 -. n) y) 0) (cl (get 0 (get [] (rHz k T n) 0) y *. 1024) k)) :: rHz k T n := by
  change P512G.fL (get [] (rHz k T n) 0) _ = _; rw [P512G.fL_eq]; rfl
theorem rHz_ok {k : ℕ} (k0 : 0 < k) (T : T2) (n : ℕ) (hn : n ≤ 28) : ∀ i ≤ n, (∀ y ≤ 28 - n + i, rd 8 P64 T 0 (28 - n + i) y ≤ get 0 (get [] (rHz k T n) i) y) ∧
    (i + 1 ≤ n → ∀ y, get 0 (get [] (rHz k T n) (i + 1)) y * 1024 ≤ k * get 0 (get [] (rHz k T n) i) y) := by
  have big : ∀ (f : ℕ → ℕ) y, ¬ y < 29 → get 0 (tab 29 f) y = 0 := fun f y h => by rw [P512G.get_eq, List.getD_eq_default _ _ (by rw [tab_map, List.length_map, List.length_range]; omega)]
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨fun y hy => ?_, fun h => absurd h (by omega)⟩
    change _ ≤ get 0 (tab 29 fun y => rd 8 P64 T 0 28 y) y
    rw [get_tab _ _ (by omega)]
  | succ n ih =>
    have ih := ih (by omega)
    have len : ∀ y, ¬ y < 29 → get 0 (get [] (rHz k T n) 0) y = 0 := fun y h => by
      cases n with
      | zero => exact big _ y h
      | succ n => rw [rHz_s]; exact big _ y h
    intro i hi
    rw [rHz_s]
    cases i with
    | succ i => rw [show 28 - (n + 1) + (i + 1) = 28 - n + i by omega]; exact ⟨(ih i (by omega)).1, fun h => (ih i (by omega)).2 (by omega)⟩
    | zero =>
      refine ⟨fun y hy => ?_, fun _ y => ?_⟩
      · change _ ≤ get 0 (tab 29 _) y
        rw [get_tab _ _ (by omega), mx_eq, P512G.cond_ble, if_pos (show y ≤ 27 -. n by nrm; omega)]; nrm
        rw [show 28 - (n + 1) + 0 = 27 - n by omega]; exact le_max_left _ _
      · change get 0 (get [] (rHz k T n) 0) y * 1024 ≤ k * get 0 (tab 29 _) y
        by_cases h : y < 29
        · rw [get_tab _ _ h, mx_eq]
          refine le_trans ?_ (Nat.mul_le_mul_left k (le_max_right _ _))
          have c := cl_le (n := get 0 (get [] (rHz k T n) 0) y *. 1024) k0
          rw [div_le_iff₀ (by exact_mod_cast k0), mul_comm] at c
          exact_mod_cast c
        · rw [len y h]; simp
/-- What `rH` gives. -/
structure RH (k : ℕ) (T : T2) (K : P512K.T3) : Prop where
  ge : ∀ a b y, a + b ≤ 28 → y ≤ a + b → rd 8 P64 T a b y ≤ rd3 K a b y
  z : ∀ a b y, 1 ≤ a → a + b ≤ 28 → a + b < y → rd3 K a b y = 0
  c : ∀ b y, b + 1 ≤ 28 → rd3 K 0 (b + 1) y * 1024 ≤ k * rd3 K 0 b y
theorem rH_ok {k : ℕ} (k0 : 0 < k) {T : T2} {K : P512K.T3} (h : rH k T = K) : RH k T K := by
  subst h
  have r0 : ∀ b y, rd3 (rH k T) 0 b y = get 0 (get [] (rHz k T 28) b) y := fun b y => by
    rw [rd3_eq, rw3]; unfold rH; rw [Nat.zero_min, get_tab _ _ (by omega), Nat.zero_add, Nat.sub_zero]; rfl
  have r1 : ∀ a b y, 1 ≤ a → a + b ≤ 28 → rd3 (rH k T) a b y = if y ≤ a + b ∧ y < 29 then rd 8 P64 T a b y else 0 := fun a b y ha h => by
    rw [rd3_eq, rw3]; unfold rH
    rw [get_tab _ _ (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, min a 8 = c + 1 := ⟨min a 8 - 1, by omega⟩
    rw [← rd_mn P64 T a b y, hc]
    change get 0 (get [] (tab (28 -. c) fun b => tab 29 fun y => cond (Nat.ble y (c +. 1 +. b)) (rd 8 P64 T (c +. 1) b y) 0) _) y = _
    rw [get_tab _ _ (by nrm; omega)]
    by_cases hy : y < 29
    · rw [get_tab _ _ hy, P512G.cond_ble]; nrm
      rw [show c + 1 + (a + b - (c + 1)) = a + b by omega]
      by_cases h2 : y ≤ a + b
      · rw [if_pos h2, if_pos ⟨h2, hy⟩]
      · rw [if_neg h2, if_neg fun h => h2 h.1]
    · rw [if_neg fun h => hy h.2, P512G.get_eq, List.getD_eq_default _ _ (by rw [tab_map, List.length_map, List.length_range]; omega)]
  refine ⟨fun a b y h hy => ?_, fun a b y ha h hy => ?_, fun b y h => ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [r0]; have := (rHz_ok k0 T 28 le_rfl b (by omega)).1 y (by omega); rwa [show 28 - 28 + b = b by omega] at this
    · rw [r1 a b y ha h, if_pos ⟨hy, by omega⟩]
  · rw [r1 a b y ha h, if_neg fun h => by omega]
  · rw [r0, r0]; exact (rHz_ok k0 T 28 le_rfl b (by omega)).2 h y
/-! ### The checks -/
theorem a2 {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> [exact absurd h Bool.false_ne_true; exact ⟨rfl, h⟩]
theorem ckS_ok {q : ℕ} {E : T2} (h : ckS q E = true) (x y : ℕ) (hx : x + y ≤ q) : get 0 (get [] E x) y = get 0 (get [] E y) x :=
  Nat.eq_of_beq_eq_true (al_ok (al_ok h x (List.mem_range.mpr (by omega))) y (List.mem_range.mpr (by nrm; omega)))
theorem ckL_ok {q k : ℕ} {K : P512K.T3} {E : T2} (H : ckL q k K E = true) {a b z : ℕ} (h : a + b + z + 1 ≤ q) :
    (∑ y ∈ range (q - z + 1), rd3 K a (b + 1) y * get 0 (get [] E z) y) * 1024 ≤ k * ∑ y ∈ range (q - z + 1), rd3 K a b y * get 0 (get [] E z) y := by
  have H := al_ok H (min a 8) (List.mem_range.mpr (by rw [mn_eq]; omega))
  rw [ev_eq, P512G.fLL_eq] at H
  have H := al_ok H (a + b - min a 8) (List.mem_range.mpr (by nrm; omega))
  rw [ev_eq, ev_eq] at H
  have H := Nat.le_of_ble_eq_true (al_ok H z (List.mem_range.mpr (by nrm; omega)))
  rw [get_tab _ _ (by nrm; omega), get_tab _ _ (by nrm; omega), ev_eq, ev_eq, get_tab _ _ (by nrm; omega), get_tab _ _ (by nrm; omega), P512G.an_eq, P512G.an_eq, zero_add, zero_add, P512G.sumR, P512G.sumR] at H
  simp only [rd3_eq, rw3]
  rw [show a + (b + 1) - min a 8 = Nat.succ (a + b - min a 8) by omega]
  exact H
/-- One form from its checks. `e`: scale of the form. -/
theorem fm_ok {q k : ℕ} {κ e t v : ℚ} {K : P512K.T3} {T E : T2} (hq : q ≤ 28) (hκ : κ = k / 1024) (e0 : 0 ≤ e) (t0 : 0 ≤ t) (v0 : 0 ≤ v) (hK : RH k T K) (hS : ckS q E = true) (hL : ckL q k K E = true)
    {F : ℕ → ℕ → ℚ} (hF : ∀ x y, F x y = get 0 (get [] E x) y * e) {Q : Tb3} (hQ : Q = fun a b y => (rd3 K a b y : ℚ) / 2 ^ 40) : Fm0.Ok q ⟨mgR q Q F, κ, t, v⟩ := by
  obtain ⟨-, hz, hc⟩ := hK
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have F0 : ∀ x y, 0 ≤ F x y := fun x y => by rw [hF]; positivity
  have Q0 : ∀ a b y, 0 ≤ Q a b y := fun a b y => by rw [hQ]; positivity
  have sy : ∀ x y, x + y ≤ q → F x y = F y x := fun x y h => by rw [hF, hF, ckS_ok hS x y h]
  have c1 : ∀ a b a' b', a + b + a' + b' + 1 ≤ q → mgR q Q F a (b + 1) a' b' ≤ κ * mgR q Q F a b a' b' := fun a b a' b' h => by
    refine mgR_c1 κ0 Q0 F0 sy (fun b y h => ?_) (fun a b y ha h hy => ?_) (fun a b z h => ?_) h
    · have := hc b y (by omega)
      have : (rd3 K 0 (b + 1) y : ℚ) * 1024 ≤ k * rd3 K 0 b y := by exact_mod_cast this
      rw [hQ, hκ]; dsimp only
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [hQ]; dsimp only; rw [hz a b y ha (by omega) hy]; simp
    · have := ckL_ok hL h
      have this : (∑ y ∈ range (q - z + 1), (rd3 K a (b + 1) y : ℚ) * get 0 (get [] E z) y) * 1024 ≤ k * ∑ y ∈ range (q - z + 1), (rd3 K a b y : ℚ) * get 0 (get [] E z) y := by exact_mod_cast this
      have s : ∀ b, ∑ y ∈ range (q - z + 1), Q a b y * F z y = (∑ y ∈ range (q - z + 1), (rd3 K a b y : ℚ) * get 0 (get [] E z) y) * (e / 2 ^ 40) := fun b => by
        rw [sum_mul]; exact sum_congr rfl fun y _ => by rw [hQ, hF]; ring
      rw [s, s, hκ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨fun a b a' b' _ => ?_, κ0, t0, v0, c1, fun a b a' b' h => ?_⟩
  · change 0 ≤ mgR q Q F a b a' b'
    unfold mgR
    exact sum_nonneg fun y' _ => sum_nonneg fun y _ => by
      split_ifs <;> [exact mul_nonneg (mul_nonneg (Q0 _ _ _) (Q0 _ _ _)) (F0 _ _); exact le_rfl]
  · change mgR q Q F a b a' (b' + 1) ≤ κ * mgR q Q F a b a' b'
    rw [mgR_sy sy a b, mgR_sy sy a b]; exact c1 a' b' a b (by omega)

end P512V

namespace P512K
open P512S Finset P512P P512V ShrincsGolfCandidate.S2795
open P512G hiding cond_ble an_eq
set_option exponentiation.threshold 100000
theorem stP_b {q : ℕ} {K : List (ℕ × T2)} {b P : P512K.T3} (h : stP q K b P = true) : bd3 (2 ^ 69) P = true := by
  unfold stP at h; rw [fLL_eq, fL3_eq] at h
  exact (cnd (cnd (cnd (cnd h).2).2).2).2
theorem al_mk {α : Type} {f : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = true) : al f l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (f a) (al f l) false = true
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem bd3_up {m n : ℕ} (hm : m ≤ n) {P : P512K.T3} (h : bd3 m P = true) : bd3 n P = true :=
  al_mk fun R hR => al_mk fun r hr => al_mk fun a ha => Nat.ble_eq_true_of_le ((bd_ok (al_ok (al_ok h R hR) r hr) a ha).trans hm)
theorem ck12 {q : ℕ} {S : St} {A : Ls0} (h : ckV q S A = true) : ckS q S.n1.E = true ∧ ckS q S.n2.E = true := by
  unfold ckV at h
  exact ⟨(cnd (cnd h).2).1, (cnd (cnd (cnd h).2).2).1⟩
end P512K
