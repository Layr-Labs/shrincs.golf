import ShrincsGolfCandidate.S2795.PairKVa
/-! # The literals of round 1 hold the local tables (`PairKVb.lean`) -/
namespace P512V
open Finset P512S P512P P512K
open P512G (rd P64 Q40 t3 t4 get tab mp get_tab)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
theorem P64e : P64 = 2 ^ 64 := by decide +kernel
theorem Q40e : (Q40 : ℚ) = 2 ^ 40 := by rw [show Q40 = 2 ^ 40 by decide +kernel]; norm_num
theorem rd_le (A : ℕ) (T : T2) (a b k : ℕ) : rd A P64 T a b k ≤ 2 ^ 64 := by unfold rd; rw [P64e]; exact (Nat.mod_lt _ (by positivity)).le
theorem t3_s (A : ℕ) (T : T2) (a b x : ℕ) : 0 ≤ t3 A T a b x ∧ t3 A T a b x * 2 ^ 40 = rd A P64 T a b x := by
  unfold t3; rw [Q40e]; exact ⟨by positivity, by field_simp⟩
theorem t4_s (A : ℕ) (T : T2) (a b x z : ℕ) : 0 ≤ t4 A T a b x z ∧ t4 A T a b x z * 2 ^ 40 = rd A P64 T a b (29 * x + z) := by
  unfold t4; rw [Q40e]; exact ⟨by positivity, by field_simp⟩
theorem rd_mn (P : ℕ) (T : T2) (a b k : ℕ) : rd 8 P T (min a 8) (a + b - min a 8) k = rd 8 P T a b k := by
  unfold rd
  by_cases h : a < 8
  · rw [min_eq_left h.le, if_pos h, if_pos h, Nat.add_sub_cancel_left]
  · rw [min_eq_right (by omega), if_neg (lt_irrefl 8), if_neg h, show 8 + (a + b - 8) = a + b by omega]
theorem rd_8 (P : ℕ) (T : T2) {a : ℕ} (h : 8 ≤ a) (b k : ℕ) : rd 8 P T a b k = get 0 (get [] T 8) (a + b) / P ^ k % P := by unfold rd; rw [if_neg (by omega)]
/-! ### One leaf -/
theorem r3_ok (T : T2) : Rw1 (r3 T) (t3 8 T) := fun a b h => by
  refine ⟨fun x => rd 8 P64 T a b x, ?_, fun x _ => ⟨rd_le _ _ _ _ _, (t3_s _ _ _ _ _).1, (t3_s _ _ _ _ _).2.le⟩⟩
  unfold r3
  rw [get_tab _ _ (by omega), get_tab _ _ (by nrm; omega)]
  nrm
  rw [show min a 8 + (a + b - min a 8) = a + b by omega]
  simp only [rd_mn]
/-! ### Two leaves -/
theorem r4_row (Ts : List (ℕ × T2)) {a b : ℕ} (h : a + b ≤ 28) : get 0 (get [] (r4 Ts) (min a 8)) (a + b - min a 8) = P512K.pk B7 (mp (fun t => (Ts.map fun s => s.1 * rd 8 P64 s.2 a b (29 * t.1 + t.2)).sum) (ix (a + b))) := by
  unfold r4
  rw [get_tab _ _ (by omega), get_tab _ _ (by nrm; omega)]
  nrm
  rw [show min a 8 + (a + b - min a 8) = a + b by omega]
  congr 2
  funext t
  unfold rI; rw [P512G.an_eq, zero_add]; nrm
  simp only [rd_mn]
theorem r4_1 (T : T2) : Rw2 (2 ^ 64) (r4 [(1, T)]) (t4 8 T) := fun a b h => by
  refine ⟨_, r4_row _ h, fun x z _ => ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  exact ⟨rd_le _ _ _ _ _, (t4_s _ _ _ _ _ _).1, (t4_s _ _ _ _ _ _).2.le⟩
/-- The 14 leaves in six classes. -/
theorem s14 {M : Type*} [AddCommMonoid M] (G : T2 → M) (u4 u2 u1 u12 u10 u9 : T2) : ∑ e ∈ E14, G (P512G.pk [(4, u4), (2, u2), (1, u1), (12, u12), (10, u10), (9, u9)] (P512G.rA e)) =
    4 • G u4 + (2 • G u2 + (1 • G u1 + (4 • G u12 + (2 • G u10 + 1 • G u9)))) := by
  rw [show E14 = {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15} by decide]
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, or_false, not_false_eq_true, or_self]
  change G u1 + (G u2 + (G u2 + (G u4 + (G u4 + (G u4 + (G u4 + (G u9 + (G u10 + (G u10 + (G u12 + (G u12 + (G u12 + G u12)))))))))))) = _
  abel
theorem r4_14 (u4 u2 u1 u12 u10 u9 : T2) : Rw2 (14 * 2 ^ 64) (r4 [(4, u4), (2, u2), (1, u1), (4, u12), (2, u10), (1, u9)])
    fun a b x z => ∑ e ∈ E14, t4 8 (P512G.pk [(4, u4), (2, u2), (1, u1), (12, u12), (10, u10), (9, u9)] (P512G.rA e)) a b x z := fun a b h => by
  refine ⟨_, r4_row _ h, fun x z _ => ?_⟩
  dsimp only
  rw [s14 (fun u => t4 8 u a b x z)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, nsmul_eq_mul]
  have l := fun u => rd_le 8 u a b (29 * x + z)
  have e := fun u => t4_s 8 u a b x z
  refine ⟨?_, ?_, ?_⟩
  · have := l u4; have := l u2; have := l u1; have := l u12; have := l u10; have := l u9; omega
  · have := (e u4).1; have := (e u2).1; have := (e u1).1; have := (e u12).1; have := (e u10).1; have := (e u9).1; positivity
  · push_cast; rw [← (e u4).2, ← (e u2).2, ← (e u1).2, ← (e u12).2, ← (e u10).2, ← (e u9).2]; apply le_of_eq; ring
theorem gd14 {K4 K2 K1 K12 K10 K9 : T2} (u4 u2 u1 u12 u10 u9 : T2) (h : K4 = r3 u4 ∧ K2 = r3 u2 ∧ K1 = r3 u1 ∧ K12 = r3 u12 ∧ K10 = r3 u10 ∧ K9 = r3 u9) :
    Gd Rw1 E14 (fun e => t3 8 (P512G.pk [(4, u4), (2, u2), (1, u1), (12, u12), (10, u10), (9, u9)] (P512G.rA e))) [(4, K4), (2, K2), (1, K1), (4, K12), (2, K10), (1, K9)] := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨[(4, t3 8 u4), (2, t3 8 u2), (1, t3 8 u1), (4, t3 8 u12), (2, t3 8 u10), (1, t3 8 u9)], fun G => ?_, ?_⟩
  · rw [s14 fun u => G (t3 8 u)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, nsmul_eq_mul]
  · repeat' constructor
    all_goals exact r3_ok _
/-! ### Two owners -/
theorem jI_s (T : P512K.T3) (Tb : T2) (a a' c x : ℕ) : jI T Tb a a' c x ≤ 2 ^ 64 ∧ 0 ≤ P512G.jT 8 29 T Tb a a' c x ∧ P512G.jT 8 29 T Tb a a' c x * 2 ^ 40 = jI T Tb a a' c x := by
  unfold jI P512G.jT
  split_ifs
  · exact ⟨by rw [P64e]; exact (Nat.mod_lt _ (by positivity)).le, by positivity, by rw [Q40e]; field_simp⟩
  · exact ⟨rd_le _ _ _ _ _, t3_s _ _ _ _ _⟩
  · exact ⟨rd_le _ _ _ _ _, t3_s _ _ _ _ _⟩
theorem jI_mn (T : P512K.T3) (Tb : T2) {a a' c : ℕ} (x : ℕ) (h : a + a' + c ≤ 28) : jI T Tb (min a 8) (min a' 8) (a + a' + c - min a 8 - min a' 8) x = jI T Tb a a' c x := by
  unfold jI
  by_cases ha : a < 8 <;> by_cases hb : a' < 8
  · rw [min_eq_left ha.le, min_eq_left hb.le, show a + a' + c - a - a' = c by omega]
  · rw [min_eq_left ha.le, min_eq_right (by omega), show 8 + (a + a' + c - a - 8) = a' + c by omega]
    split_ifs <;> first | (exfalso; omega) | rfl
  · rw [min_eq_right (by omega), min_eq_left hb.le, show 8 + (a + a' + c - 8 - a') = a + c by omega]
    split_ifs <;> first | (exfalso; omega) | rfl
  · rw [min_eq_right (by omega), min_eq_right (by omega), rd_8 _ _ le_rfl, rd_8 _ _ (show 8 ≤ a by omega), rd_8 _ _ (show 8 ≤ a' by omega), show 8 + (8 + (a + a' + c - 8 - 8)) = a + a' + c by omega,
      show a + (a' + c) = a + a' + c by omega, show a' + (a + c) = a + a' + c by omega]
    split_ifs <;> first | (exfalso; omega) | rfl
theorem rJ_ok (T : P512K.T3) (Tb : T2) {a a' c : ℕ} (h : a + a' + c ≤ 28) : get 0 (get [] (get [] (rJ T Tb) (min a 8)) (min a' 8)) (a + a' + c - min a 8 - min a' 8) = P512K.pk B7 (tab (a + a' + c + 1) fun x => jI T Tb a a' c x) := by
  unfold rJ
  rw [get_tab _ _ (by omega), get_tab _ _ (by omega), get_tab _ _ (by nrm; omega)]
  nrm
  rw [show min a 8 + min a' 8 + (a + a' + c - min a 8 - min a' 8) = a + a' + c by omega]
  simp only [jI_mn T Tb _ h]
/-! ### Round 2 -/
theorem get_nth {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i = nth d l i := rfl
theorem rK_ok (KT : P512K.T3) {a b x : ℕ} (h : a + b ≤ 28) (hx : x ≤ a + b) : k1Q KT a b x = rd3 (rK KT) a b x / 2 ^ 40 := by
  rw [rd3_eq, rw3]
  unfold rK
  rw [get_tab _ _ (by omega), get_tab _ _ (by nrm; omega), get_tab _ _ (by nrm; omega), P512G.an_eq, zero_add, P512G.sumR]
  nrm
  rw [show min a 8 + (a + b - min a 8) = a + b by omega, mn_eq]
  unfold k1Q kdQ at3'
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [add_zero]; norm_cast
/-- **The literals of round 1.** -/
theorem lc_ok : LcOk Lcr where
  kO := by change Rw1 KOr _; rw [← KOr_eq]; exact r3_ok _
  kV := by change Rw1 KVr _; rw [← KVr_eq]; exact r3_ok _
  kH := gd14 _ _ _ _ _ _ ⟨KHr4_eq.symm, KHr2_eq.symm, KHr1_eq.symm, KHr12_eq.symm, KHr10_eq.symm, KHr9_eq.symm⟩
  kD := gd14 _ _ _ _ _ _ ⟨KDr4_eq.symm, KDr2_eq.symm, KDr1_eq.symm, KDr12_eq.symm, KDr10_eq.symm, KDr9_eq.symm⟩
  j a a' c h := by
    change ∃ f : ℕ → ℕ, get 0 (get [] (get [] Jr _) _) _ = _ ∧ _
    rw [← Jr_eq]
    exact ⟨_, rJ_ok _ _ h, fun x _ => ⟨(jI_s _ _ _ _ _ _).1, (jI_s _ _ _ _ _ _).2.1, (jI_s _ _ _ _ _ _).2.2.le⟩⟩
  t := by change Rw2 _ T14r _; rw [← T14r_eq]; exact r4_14 _ _ _ _ _ _
  t8 := by change Rw2 _ T8r _; rw [← T8r_eq]; exact r4_1 _
  s := by change Rw2 _ S14r _; rw [← S14r_eq]; exact r4_14 _ _ _ _ _ _
  s8 := by change Rw2 _ S8r _; rw [← S8r_eq]; exact r4_1 _
  k1 a b x h hx := by change _ ≤ (rd3 K1r a b x : ℚ) / _; rw [← K1r_eq]; exact (rK_ok _ h hx).le
end P512V
