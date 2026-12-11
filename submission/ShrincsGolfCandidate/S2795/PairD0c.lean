import ShrincsGolfCandidate.S2795.PairD0b
/-! Closed tables and the next table. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

theorem shp_rep {q : ℕ} {V : List (List (List ℕ))} (h : shpC q V = true) : Rep q V (at3 V) := by
  intro c hc hcq
  obtain ⟨h1, h2⟩ := cond_tt (allL_ok h c (List.mem_range.mpr (by rw [cond_ble]; split_ifs <;> omega)))
  have l1 : (nth [] V c).length = q - c + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h1
  refine (list_rl [] _).trans (rl_congr l1 fun b hb => ?_)
  have h3 := allL_ok h2 b (List.mem_range.mpr (by rw [l1] at hb; exact hb))
  have l2 : (nth [] (nth [] V c) b).length = q - c - b + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h3
  exact (list_rl 0 _).trans (rl_congr l2 fun h _ => rfl)

/-- `tabQ` with `at3`. -/
noncomputable def tabN (V : List (List (List ℕ))) (e : ℕ) : Tab := fun a b h => ((at3 V (min a 8) (a + b - min a 8) h : ℕ) : ℚ) / 2 ^ e

theorem at3_rep {q : ℕ} {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) {c b h : ℕ} (hc : c ≤ 8) (hq : c + b + h ≤ q) :
    at3 V c b h = X c b h := by
  unfold at3
  rw [hV c hc (by omega), nth_map [] _ (by omega), nth_map 0 _ (by omega)]

theorem nth_mapd {α β : Type} (d : α) (d' : β) (f : α → β) (hd : f d = d') (l : List α) (i : ℕ) : nth d' (l.map f) i = f (nth d l i) := by
  rw [nth_eq, nth_eq, ← hd]; simp [List.getD]

theorem clo_tab {q K : ℕ} {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) {k : List (List (List ℕ)) → ℕ} (hk : clo3 K V k ≠ 0) :
    ∃ V' X', clo3 K V k = k V' ∧ Rep q V' X' ∧ ∀ e, TabOk q ((K : ℚ) / 2 ^ 16) (tabN V' e) ∧
      ∀ a b h, a + b + h ≤ q → tabN V e a b h ≤ tabN V' e a b h := by
  obtain ⟨h1, -⟩ := cond_ne hk
  have hK : 65536 ≤ K := Nat.le_of_ble_eq_true h1
  let X' : ℕ → ℕ → ℕ → ℕ := fun c b h => nth 0 (cloN K (rl (q - c - b + 1) (X c b)) 0) h
  let V' := V.map fun R => R.map fun r => cloN K r 0
  have e1 : clo3 K V k = k V' := by
    unfold clo3
    rw [cond_tr _ _ h1]
    exact mapF_eq _ (fun R => R.map fun r => cloN K r 0) _ (fun R _ k1 => mapF_eq _ (fun r => cloN K r 0) R (fun r _ k2 => clo_eq K r 0 k2) k1) k
  have hV' : Rep q V' X' := by
    intro c hc hcq
    change nth [] (V.map fun R => R.map fun r => cloN K r 0) c = _
    rw [nth_mapd [] [] _ rfl, hV c hc hcq, List.map_map]
    refine rl_congr rfl fun b hb => ?_
    refine (list_rl 0 _).trans (rl_congr ?_ fun h _ => rfl)
    simp [cloN_len]
  have ok := fun c b h (hq : c + b + h ≤ q) => cloN_ok hK (rl (q - c - b + 1) (X c b)) 0 h (by simp; omega)
  have hK' : (0 : ℚ) < 2 ^ 16 := by positivity
  refine ⟨V', X', e1, hV', fun e => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [le_div_iff₀ hK']; have : (65536 : ℚ) ≤ K := by exact_mod_cast hK
    linarith
  · intro a b h _; unfold tabN; positivity
  · intro a b h hq
    unfold tabN
    rw [at3_rep hV' (min_le_right a 8) (by omega), at3_rep hV' (min_le_right a 8) (by omega)]
    have := ((ok (min a 8) (a + b - min a 8) h (by omega)).2.2 (by simp; omega)).1
    gcongr
  · intro a b h hq
    unfold tabN
    rw [at3_rep hV' (min_le_right a 8) (by omega), at3_rep hV' (min_le_right a 8) (by omega)]
    have := ((ok (min a 8) (a + b - min a 8) h (by omega)).2.2 (by simp; omega)).2
    change X' _ _ (h + 1) * 65536 ≤ K * X' _ _ h at this
    generalize X' (min a 8) (a + b - min a 8) (h + 1) = u at *
    generalize X' (min a 8) (a + b - min a 8) h = v at *
    have t : (u : ℚ) * 65536 ≤ K * v := by exact_mod_cast this
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hK']
    linarith
  · intro a b h hq
    unfold tabN
    rw [at3_rep hV (min_le_right a 8) (by omega), at3_rep hV' (min_le_right a 8) (by omega)]
    have := (ok (min a 8) (a + b - min a 8) h (by omega)).2.1
    rw [nth_map 0 _ (by omega)] at this
    gcongr

/-! ### Next table -/
noncomputable def whN (K h j : ℕ) : ℕ := h.choose j * pw (393216 + K) (2 ^ 40) (h - j)
theorem wHs_nth {q h : ℕ} (hh : h ≤ q) (K : ℕ) : nth [] (wHs q K) h = rl (h + 1) (whN K h) := by
  change nth [] (mp (fun h => mp (fun j => Nat.mul (Nat.choose h j) (nth 0 (pws (393216 + K) (q + 1) (2 ^ 40)) (h - j))) (List.range (h + 1))) (List.range (q + 1))) h = _
  rw [mp_eq, nth_map [] _ (by omega), mp_eq, pws_eq]
  refine rl_congr rfl fun j hj => ?_
  rw [nth_map 0 _ (by omega)]; rfl

/-- Values `U` of `cellD`. -/
noncomputable def uu (q K : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (s h x : ℕ) : ℕ :=
  (∑ j ∈ range (h + 1), whN K h j * LL X (q - s - h) (min x 8) (x + j - min x 8)) / 2 ^ (47 + 3 * (q - s)) + 1

theorem uu_ge {q K : ℕ} {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) (e : ℕ) {s h x : ℕ} (hs : s + h ≤ q) (hx : x ≤ s) :
    2 ^ e * barK ((K : ℚ) / 2 ^ 16) (tabN V e) x h (q - s - h) / 2 ^ 7 ≤ uu q K X s h x := by
  refine le_trans ?_ (div_up _ (by positivity))
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨o, ho⟩ : ∃ o, o = q - s - h := ⟨_, rfl⟩
  rw [← ho]
  have e8 : (2 : ℚ) ^ (47 + 3 * (q - s)) = 2 ^ 47 * (8 ^ h * 8 ^ o) := by
    rw [show q - s = h + o by omega, pow_add, pow_mul, ← pow_add]; norm_num
  rw [e8]
  unfold barK LL
  push_cast
  simp only [mul_sum, sum_mul]
  refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
  rw [mem_range] at hj hk
  have p := pw_le (393216 + K) (h - j) (2 ^ 40)
  have ek : ((393216 + K : ℕ) : ℚ) / 2 ^ 16 = 6 + (K : ℚ) / 2 ^ 16 := by push_cast; norm_num [add_div]
  rw [ek] at p
  push_cast at p
  unfold tabN whN
  rw [at3_rep hV (min_le_right x 8) (by omega)]
  push_cast
  have hy : (0 : ℚ) ≤ (h.choose j : ℚ) * bw o k * X (min x 8) (x + j - min x 8) k * 2 ^ 7 := by positivity
  have m := mul_le_mul_of_nonneg_left p hy
  refine le_trans (le_of_eq ?_) (m.trans (le_of_eq ?_))
  · rw [show (1099511627776 : ℚ) = 2 ^ 40 by norm_num]; field_simp
  · ring

theorem n9 (s : ℕ) : cond (Nat.ble s 7) (Nat.succ s) 9 = min s 8 + 1 := by
  rw [cond_ble]; split_ifs <;> omega

/-- Entries of one row of the next table. -/
noncomputable def rw1 (q K T : ℕ) (KT : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) (s h c : ℕ) : ℕ :=
  rootN T (dt (nth [] (cntr q K KT) s) (rl (s + 1) (uu q K X s h)) / (2 ^ 384) ^ (min s 8 - c) % 2 ^ 384)

theorem cellD_ok {q K T s h : ℕ} (hs : s + h ≤ q) (KT : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) (k : List ℕ → ℕ)
    (hk : cellD T (2 ^ (47 + 3 * (q - s))) (nth [] (wHs q K) h) (nth [] (cntr q K KT) s) s (rl (s + h + 1) fun x => rl (s + h - x + 1) fun j =>
        LL X (q - s - h) (min x 8) (x + j - min x 8)) k ≠ 0) :
    cellD T (2 ^ (47 + 3 * (q - s))) (nth [] (wHs q K) h) (nth [] (cntr q K KT) s) s (rl (s + h + 1) fun x => rl (s + h - x + 1) fun j =>
        LL X (q - s - h) (min x 8) (x + j - min x 8)) k = k (rl (min s 8 + 1) (rw1 q K T KT X s h)) ∧ ∀ x ≤ s, uu q K X s h x < 2 ^ 57 := by
  have e : mp (fun l => Nat.succ (Nat.div (dt (nth [] (wHs q K) h) l) (2 ^ (47 + 3 * (q - s))))) (tk (Nat.succ s) (rl (s + h + 1) fun x =>
      rl (s + h - x + 1) fun j => LL X (q - s - h) (min x 8) (x + j - min x 8))) = rl (s + 1) (uu q K X s h) := by
    rw [tk_rl _ _ _ (by simp only [Nat.succ_eq_add_one]; omega), mp_eq, List.map_map, wHs_nth (by omega)]
    refine rl_congr rfl fun x hx => ?_
    simp only [Nat.succ_eq_add_one] at hx
    have := dt_rl (h + 1) (s + h - x + 1) (whN K h) (fun j => LL X (q - s - h) (min x 8) (x + j - min x 8)) (by omega)
    simp only [Function.comp, this]; rfl
  unfold cellD at hk ⊢
  rw [fn1_eq, e] at hk ⊢
  obtain ⟨h1, -⟩ := cond_ne hk
  rw [cond_tr _ _ h1, fn_eq, n9, roots_eq, List.append_nil]
  exact ⟨rfl, fun x hx => small_ok h1 _ (List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)⟩

theorem nextD_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {K t : ℕ}
    {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) {k : List (List (List ℕ)) → ℕ} (hk : nextD q K t (binL q) KT V k ≠ 0) :
    ∃ V' Y, nextD q K t (binL q) KT V k = k V' ∧ Rep q V' Y ∧ ∀ e e', e' + t = e + 57 →
      NextOk (kdN KT) q ((K : ℚ) / 2 ^ 16) (tabN V e) (tabN V' e') := by
  let R : ℕ → ℕ → List ℕ := fun s h => rl (min s 8 + 1) (rw1 q K (2 ^ t) KT X s h)
  let WW : List (List (List ℕ)) := rl (q + 1) fun s => rl (q - s + 1) fun h => R s h
  let V' := mp (fun c => mp (mp fun r => nth 0 r c) (dp c WW)) (List.range 9)
  have hV' : Rep q V' fun c b h => rw1 q K (2 ^ t) KT X (c + b) h c := by
    intro c hc hcq
    change nth [] (mp (fun c => mp (mp fun r => nth 0 r c) (dp c WW)) (List.range 9)) c = _
    rw [mp_eq, nth_map [] _ (by omega), mp_eq, dp_rl _ _ _ (by omega), List.map_map]
    refine rl_congr (by omega) fun b hb => ?_
    refine (mp_eq _ _).trans ?_
    rw [List.map_map]
    refine rl_congr (by omega) fun h _ => ?_
    exact nth_map 0 _ (by omega)
  unfold nextD at hk ⊢
  simp only [fn_eq, fn2_eq, fn3_eq] at hk ⊢
  obtain ⟨hl, hk⟩ := cond_ne hk
  rw [cond_tr _ _ hl]
  obtain ⟨e1, hU⟩ := mapF_ne _ (fun s => rl (q - s + 1) fun h => R s h) (fun s => ∀ h ≤ q - s, ∀ x ≤ s, uu q K X s h x < 2 ^ 57) _ (fun s hs k3 hk3 => by
    obtain ⟨e2, h2⟩ := mapF_ne _ (R s) (fun h => ∀ x ≤ s, uu q K X s h x < 2 ^ 57) _ (fun h hh k4 hk4 => by
      have hs' := List.mem_range.mp hs
      have hh' := List.mem_range.mp hh
      simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hs' hh' hk4 ⊢
      rw [mp_eq, nth_map [] _ (by omega), lay_nth (by omega) hV, ext_eq, show q - (q - s - h) = s + h by omega] at hk4 ⊢
      exact cellD_ok (by omega) KT X _ hk4) k3 hk3
    exact ⟨e2, fun h hh => h2 h (List.mem_range.mpr (Nat.lt_succ_of_le hh))⟩) _ hk
  refine ⟨V', _, e1, hV', fun e e' he a b h hs => ⟨by unfold tabN; positivity, ?_⟩⟩
  have e3 : tabN V' e' a b h = ((at3 V' (min a 8) (a + b - min a 8) h : ℕ) : ℚ) / 2 ^ e' := rfl
  rw [e3, at3_rep hV' (min_le_right a 8) (by omega), show min a 8 + (a + b - min a 8) = a + b by omega]
  have U57 := hU (a + b) (List.mem_range.mpr (by simp only [Nat.succ_eq_add_one]; omega)) h (by omega)
  unfold rw1
  set N := dt (nth [] (cntr q K KT) (a + b)) (rl (a + b + 1) (uu q K X (a + b) h)) with hN
  have A : ∀ d < 3, alK (kdN KT) ((K : ℚ) / 2 ^ 16) (tabN V e) q d a b h * 2 ^ e' ≤
      (N / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + d) % 2 ^ 128 / 2 ^ t + 1 : ℕ) := fun d hd => by
    refine le_trans ?_ (div_up _ (by positivity))
    have g := dt_ge hQ hq hK hl (by omega) hd U57 (β := fun x => 2 ^ e * barK ((K : ℚ) / 2 ^ 16) (tabN V e) x h (q - (a + b) - h) / 2 ^ 7)
      fun x hx => uu_ge hV e (by omega) hx
    rw [← hN] at g
    push_cast [slot] at g ⊢
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) g
    unfold alK
    rw [mul_assoc, ← pow_add, he, pow_add, sum_mul, mul_sum, ← Nat.sub_sub q a b]
    exact sum_congr rfl fun x _ => by ring
  have A0 := A 0 (by omega); have A1 := A 1 (by omega); have A2 := A 2 (by omega)
  have al0 : ∀ d, 0 ≤ alK (kdN KT) ((K : ℚ) / 2 ^ 16) (tabN V e) q d a b h := fun d => by
    unfold alK mK barK tabN
    refine sum_nonneg fun x _ => mul_nonneg (sum_nonneg fun y _ => mul_nonneg (by positivity) (kdN_nn _ _ _ _ _ _)) (by positivity)
  have r := rootN_ok (2 ^ t) (N / (2 ^ 384) ^ (min (a + b) 8 - min a 8) % 2 ^ 384)
  obtain ⟨s0, s1, s2⟩ := slot3 (2 ^ 128) N (min (a + b) 8 - min a 8)
  rw [show ((2 : ℕ) ^ 128) ^ 3 = 2 ^ 384 by rw [← pow_mul]] at s0 s1 s2
  rw [s0, s1, s2] at r
  generalize rootN (2 ^ t) (N / (2 ^ 384) ^ (min (a + b) 8 - min a 8) % 2 ^ 384) = y at *
  generalize N / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + 0) % 2 ^ 128 / 2 ^ t + 1 = y0 at *
  generalize N / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + 1) % 2 ^ 128 / 2 ^ t + 1 = y1 at *
  generalize N / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + 2) % 2 ^ 128 / 2 ^ t + 1 = y2 at *
  have r' : 4 * (y0 : ℚ) ^ 2 + 2 * (y1 : ℚ) ^ 2 + (y2 : ℚ) ^ 2 ≤ (y : ℚ) ^ 2 := by exact_mod_cast r
  have pe : (0 : ℚ) < 2 ^ e' := by positivity
  rw [div_pow, le_div_iff₀ (by positivity)]
  have q0 := pow_le_pow_left₀ (mul_nonneg (al0 0) pe.le) A0 2
  have q1 := pow_le_pow_left₀ (mul_nonneg (al0 1) pe.le) A1 2
  have q2 := pow_le_pow_left₀ (mul_nonneg (al0 2) pe.le) A2 2
  rw [mul_pow] at q0 q1 q2
  generalize ((2 : ℚ) ^ e') ^ 2 = w at *
  linarith
end P512S
