import ShrincsGolfCandidate.S2795.PairKVb
import ShrincsGolfCandidate.S2795.PairKZa
/-! # The literals of round 0 hold the local tables (`PairKVc.lean`)

`z_la`, `z_lg1`, `z_lg2`: the statements `LcOK` and `LgOK` of `PairKZa.lean` for `La q`, `Lgr1` and `Lgr2`. -/
namespace P512V
open Finset P512S P512P P512K PowerSeries
open P512G (rd P64 Q40 t3 t4 get tab mp get_tab L0 rZ al al_ok)
open P512Z (Ser Two Mat Cls cH cD lv fo)
open scoped Nat
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
theorem cl_up {n d m : ℕ} (hd : 0 < d) (h : n ≤ m * d) : cl n d ≤ m := by
  unfold cl; nrm
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]; omega
theorem pas_s (n i : ℕ) : get [] (pas (n + 1)) (i + 1) = get [] (pas n) i := by
  change get [] (P512G.fL (get [] (pas n) 0) fun r => _ :: pas n) _ = _
  rw [P512G.fL_eq]; rfl
theorem pas_ok (n i j : ℕ) (hi : i ≤ n) : get 0 (get [] (pas n) i) j = (n - i).choose j := by
  induction n generalizing i j with
  | zero => obtain rfl : i = 0 := by omega
            cases j <;> rfl
  | succ n ih => cases i with
    | succ i => rw [pas_s, ih i j (by omega), Nat.succ_sub_succ]
    | zero =>
      change get 0 (get [] (P512G.fL (get [] (pas n) 0) fun r => _ :: pas n) 0) j = _
      rw [P512G.fL_eq]
      change get 0 (tab (n + 2) _) j = _
      by_cases h : j < n + 2
      · rw [get_tab _ _ h]
        cases j with
        | zero => simp
        | succ j => change get 0 (get [] (pas n) 0) j + get 0 (get [] (pas n) 0) (j + 1) = _
                    rw [ih 0 j (by omega), ih 0 (j + 1) (by omega)]; rfl
      · rw [P512G.get_eq, List.getD_eq_default _ _ (by rw [tab_map, List.length_map, List.length_range]; omega), Nat.choose_eq_zero_of_lt (by omega)]

/-! ### Series -/
/-- A mean over the split of `N` signatures, as a series. -/
theorem ser_of {n g : ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℚ} (h : ∀ N x, N ≤ 28 → 0 ≤ L N x ∧ 0 < g N x ∧ n N x ≤ 2 ^ 64 * g N x ∧ L N x * 2 ^ 40 * g N x = n N x) :
    Ser (tab 29 fun x => P512K.pk B9 (tab 29 fun N => cond (Nat.ble x N) (cl (n N x *. 2 ^. 16) (g N x *. fct N)) 0)) L := fun x hx => by
  rw [get_tab _ _ (by omega)]
  refine PP.tab fun N hN => ?_
  obtain ⟨a, b, c, d⟩ := h N x hN
  rw [P512G.cond_ble, aS, coeff_mk]
  split_ifs with e
  · have f1 : 0 < N ! := Nat.factorial_pos N
    refine ⟨cl_up (by rw [fct_eq]; exact Nat.mul_pos b f1) ?_, by positivity, cl_ge (by rw [fct_eq]; exact Nat.mul_pos b f1) (le_of_eq ?_)⟩
    · nrm; rw [fct_eq]
      calc n N x * 2 ^ 16 ≤ 2 ^ 64 * g N x * 2 ^ 16 := Nat.mul_le_mul_right _ c
        _ = 2 ^ 80 * (g N x * 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f1)
    · nrm; rw [fct_eq]; push_cast; rw [← d]; have := f0 N; field_simp; norm_num
  · simp
theorem aG_ok (T : T2) {g : ℕ} (hg : 0 < g) : Ser (aG T g) (Lg g (t3 10 T)) := by
  have g1 : (0 : ℚ) < g := by exact_mod_cast hg
  have e : ∀ N x, N ≤ 28 → lI T g N x = ∑ m ∈ range (N + 1), N.choose m * (g - 1) ^ (N - m) * rd 10 P64 T m (N - m) x := fun N x hN => by
    unfold lI; rw [P512G.an_eq, zero_add, P512G.sumR]; nrm
    exact sum_congr rfl fun m _ => by rw [pas_ok _ _ _ (by omega), show 28 - (28 - N) = N by omega]
  refine ser_of (g := fun N _ => g ^ N) fun N x hN => ⟨?_, by positivity, ?_, ?_⟩
  · unfold Lg bin
    have : (0 : ℚ) ≤ g - 1 := by have : (1 : ℚ) ≤ g := by exact_mod_cast hg
                                 linarith
    exact sum_nonneg fun m _ => by have := (t3_s 10 T m (N - m) x).1; positivity
  · rw [e N x hN]
    have b := add_pow 1 (g - 1) N
    rw [show 1 + (g - 1) = g by omega] at b
    rw [b, mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [one_pow, one_mul, mul_comm (2 ^ 64), mul_comm (N.choose m)]
    exact Nat.mul_le_mul_left _ (rd_le _ _ _ _ _)
  · rw [e N x hN]; unfold Lg bin; push_cast
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    rw [← (t3_s 10 T m (N - m) x).2, Nat.cast_sub hg, Nat.cast_one, div_pow, div_pow, one_pow]
    rw [show (g : ℚ) ^ N = g ^ m * g ^ (N - m) by rw [← pow_add]; congr 1; omega]
    field_simp
theorem se {T : T2} {A : List ℕ} {g : ℕ} (h : aG T g = A) (hg : 0 < g) : Ser A (Lg g (t3 10 T)) := h ▸ aG_ok T hg
/-- Two owners. -/
def jN (T : P512K.T3) (Tb : T2) (m m' x : ℕ) : ℕ := if m < 8 ∧ m' < 8 ∧ 0 < 1 then get 0 (get [] (get [] T (max m m')) (min m m')) 0 / P64 ^ x % P64 else if m ≤ m' then rd 8 P64 Tb m (m' + 0) x else rd 8 P64 Tb m' (m + 0) x
theorem jN_s (T : P512K.T3) (Tb : T2) (a a' x : ℕ) : jN T Tb a a' x ≤ 2 ^ 64 ∧ 0 ≤ P512G.jT 8 1 T Tb a a' 0 x ∧ P512G.jT 8 1 T Tb a a' 0 x * 2 ^ 40 = jN T Tb a a' x := by
  unfold jN P512G.jT
  split_ifs
  · exact ⟨by rw [P64e]; exact (Nat.mod_lt _ (by positivity)).le, by positivity, by rw [Q40e]; field_simp⟩
  · exact ⟨rd_le _ _ _ _ _, t3_s _ _ _ _ _⟩
  · exact ⟨rd_le _ _ _ _ _, t3_s _ _ _ _ _⟩
theorem Lj_2 (J : Tb4) (N x : ℕ) : Lj 2 J N x = ∑ m ∈ range (N + 1), (N.choose m : ℚ) * J m (N - m) 0 x / 2 ^ N := by
  unfold Lj tri
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.mp hm
  unfold bin
  rw [sum_eq_single (N - m)]
  · dsimp only; rw [Nat.choose_self, Nat.sub_self]; push_cast
    rw [show (2 : ℚ) ^ N = 2 ^ m * 2 ^ (N - m) by rw [← pow_add]; congr 1; omega]
    rw [div_pow, div_pow, one_pow, one_pow]; field_simp
  · intro i hi h
    have hi := mem_range.mp hi
    rw [show ((2 : ℕ) - 2 : ℚ) / (2 : ℕ) = 0 by norm_num, zero_pow (by omega)]; ring
  · intro h; exact absurd (mem_range.mpr (by omega)) h
theorem aJ_ok (T : P512K.T3) (Tb : T2) : Ser (aJ T Tb) (Lj 2 (P512G.jT 8 1 T Tb)) := by
  refine ser_of (g := fun N _ => 2 ^ N) (n := fun N x => P512G.an (fun m => get 0 (get [] (pas 28) (28 -. N)) m *. jN T Tb m (N - m) x) (List.range (Nat.succ N)) 0) fun N x hN => ?_
  have e : P512G.an (fun m => get 0 (get [] (pas 28) (28 -. N)) m *. jN T Tb m (N - m) x) (List.range (Nat.succ N)) 0 = ∑ m ∈ range (N + 1), N.choose m * jN T Tb m (N - m) x := by
    rw [P512G.an_eq, zero_add, P512G.sumR]; nrm
    exact sum_congr rfl fun m _ => by rw [pas_ok _ _ _ (by omega), show 28 - (28 - N) = N by omega]
  rw [e, Lj_2]
  refine ⟨sum_nonneg fun m _ => by have := (jN_s T Tb m (N - m) x).2.1; positivity, by positivity, ?_, ?_⟩
  · rw [← Nat.sum_range_choose N, mul_sum]
    exact sum_le_sum fun m _ => by rw [mul_comm]; exact Nat.mul_le_mul_right _ (jN_s _ _ _ _ _).1
  · push_cast
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [← (jN_s T Tb m (N - m) x).2.2]; field_simp

/-! ### Two leaves of one group -/
/-- `sI` holds the sum `F` over a class of leaves. -/
def SI (Ts : List (ℕ × T2)) (F : Tb3) : Prop := ∀ N x z, 0 ≤ F N x z ∧ F N x z * 2 ^ 40 = sI Ts N x z ∧ sI Ts N x z ≤ 12 * 2 ^ 64
theorem tG_ok {Ts : List (ℕ × T2)} {F : Tb3} {R : T2} (hR : tG Ts = R) (h : SI Ts F) : Two R F := fun x z hx => by
  subst hR
  unfold tG
  rw [get_tab _ _ (by omega), get_tab _ _ (by nrm; omega)]
  refine PP.tab fun N hN => ?_
  obtain ⟨a, b, c⟩ := h N x z
  rw [P512G.cond_ble, tS, coeff_mk]; nrm
  split_ifs with e
  · have f1 : 0 < N ! := Nat.factorial_pos N
    refine ⟨cl_up (by rw [fct_eq]; exact f1) ?_, by positivity, cl_ge (by rw [fct_eq]; exact f1) (le_of_eq ?_)⟩
    · rw [fct_eq]
      calc sI Ts N x z * 2 ^ 16 ≤ 12 * 2 ^ 64 * 2 ^ 16 := Nat.mul_le_mul_right _ c
        _ ≤ 2 ^ 84 * 1 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ f1
    · rw [fct_eq]; push_cast; rw [← b]; have := f0 N; field_simp; norm_num
  · simp
/-- All slots are small. -/
def ckR (R : T2) : Bool := al (fun N => al (fun x => al (fun z => Nat.ble (Nat.mod (Nat.div (get 0 (get [] R N) x) (Nat.pow B7 z)) B7) (2 ^ 66)) (List.range (Nat.succ N))) (List.range (Nat.succ N))) (List.range 29)
theorem pG_ok {Ts : List (ℕ × T2)} {F : Tb3} {R : T2} (hR : pG Ts = R) (h : SI Ts F) (hc : ckR R = true) : Mat R F := fun N x hx hN => by
  have e : get 0 (get [] R N) x = P512K.pk B7 (tab (N + 1) fun z => cond (Nat.ble (x +. z) N) (sI Ts N x z) 0) := by
    rw [← hR]; unfold pG; rw [get_tab _ _ (by omega), get_tab _ _ (by nrm; omega)]
  have l : ∀ z, cond (Nat.ble (x +. z) N) (sI Ts N x z) 0 < B7 := fun z => by
    rw [P512G.cond_ble, B7e]; have := (h N x z).2.2; split_ifs <;> [omega; positivity]
  refine ⟨_, e, fun z hz => ⟨?_, fun hxz => ?_⟩⟩
  · have c := Nat.le_of_ble_eq_true (al_ok (al_ok (al_ok hc N (List.mem_range.mpr (by omega))) x (List.mem_range.mpr (by omega))) z (List.mem_range.mpr (by omega)))
    simp only [pE, dE, mE] at c
    rw [e, pk_eq, tab_map, List.length_map, List.length_range] at c
    rw [pv_congr (g := fun z => cond (Nat.ble (x +. z) N) (sI Ts N x z) 0) fun i hi => by simp [List.getD_eq_getElem?_getD, hi], pv_slot (by omega) fun i _ => l i] at c
    exact c
  · rw [P512G.cond_ble, if_pos (show x +. z ≤ N from hxz)]; exact (h N x z).2.1.le

/-! ### Classes of leaves -/
theorem si_H (U : L16 → T2) : SI [(1, U 4), (2, U 8)] fun N x z => ∑ e ∈ cH.erase 0, t4 10 (U (rZ e)) N 0 x z := fun N x z => by
  dsimp only
  rw [show cH.erase 0 = {4, 8, 12} by decide]
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true, or_self]
  change 0 ≤ t4 10 (U 4) N 0 x z + (t4 10 (U 8) N 0 x z + t4 10 (U 8) N 0 x z) ∧ (t4 10 (U 4) N 0 x z + (t4 10 (U 8) N 0 x z + t4 10 (U 8) N 0 x z)) * 2 ^ 40 = _ ∧ _
  unfold sI
  rw [P512G.an_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]; nrm
  have l := fun i => rd_le 10 (U i) N 0 (29 * x + z)
  have e := fun i => t4_s 10 (U i) N 0 x z
  refine ⟨?_, ?_, ?_⟩
  · have := (e 4).1; have := (e 8).1; positivity
  · push_cast; rw [← (e 4).2, ← (e 8).2]; ring
  · have := l 4; have := l 8; omega
theorem si_D (U : L16 → T2) : SI [(1, U 1), (2, U 2), (1, U 5), (2, U 6), (2, U 9), (4, U 10)] fun N x z => ∑ e ∈ cD.erase 0, t4 10 (U (rZ e)) N 0 x z := fun N x z => by
  dsimp only
  rw [show cD.erase 0 = {1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15} by decide]
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq, not_false_eq_true, or_self]
  have r : rZ 1 = 1 ∧ rZ 2 = 2 ∧ rZ 3 = 2 ∧ rZ 5 = 5 ∧ rZ 6 = 6 ∧ rZ 7 = 6 ∧ rZ 9 = 9 ∧ rZ 10 = 10 ∧ rZ 11 = 10 ∧ rZ 13 = 9 ∧ rZ 14 = 10 ∧ rZ 15 = 10 := by decide
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := r
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  unfold sI
  rw [P512G.an_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]; nrm
  have l := fun i => rd_le 10 (U i) N 0 (29 * x + z)
  have e := fun i => t4_s 10 (U i) N 0 x z
  refine ⟨?_, ?_, ?_⟩
  · have := (e 1).1; have := (e 2).1; have := (e 5).1; have := (e 6).1; have := (e 9).1; have := (e 10).1; positivity
  · push_cast; rw [← (e 1).2, ← (e 2).2, ← (e 5).2, ← (e 6).2, ← (e 9).2, ← (e 10).2]; ring
  · have := l 1; have := l 2; have := l 5; have := l 6; have := l 9; have := l 10; omega
theorem cls_H {g : ℕ} {A4 A8 : List ℕ} (U : L16 → T2) (h4 : Ser A4 (Lg g (t3 10 (U 4)))) (h8 : Ser A8 (Lg g (t3 10 (U 8)))) : Cls (cH.erase 0) [(1, A4), (2, A8)] fun e => Lg g (t3 10 (U (rZ e))) := by
  refine ⟨fun e => if e = 4 then 0 else 1, fun e he => ?_, fun j hj => ?_⟩
  swap
  · have k : ∀ j < 2, ((cH.erase 0).filter fun e => (if e = 4 then 0 else 1) = j).card ≤ [1, 2].getD j 0 := by decide
    change j < 2 at hj; have k := k j hj; interval_cases j <;> exact k
  rw [show cH.erase 0 = {4, 8, 12} by decide] at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  exacts [⟨(by decide : 0 < 2), h4⟩, ⟨(by decide : 1 < 2), h8⟩, ⟨(by decide : 1 < 2), h8⟩]
theorem cls_D {g : ℕ} {A1 A2 A5 A6 A9 A10 : List ℕ} (U : L16 → T2) (h1 : Ser A1 (Lg g (t3 10 (U 1)))) (h2 : Ser A2 (Lg g (t3 10 (U 2)))) (h5 : Ser A5 (Lg g (t3 10 (U 5)))) (h6 : Ser A6 (Lg g (t3 10 (U 6))))
    (h9 : Ser A9 (Lg g (t3 10 (U 9)))) (h10 : Ser A10 (Lg g (t3 10 (U 10)))) : Cls cD [(1, A1), (2, A2), (1, A5), (2, A6), (2, A9), (4, A10)] fun e => Lg g (t3 10 (U (rZ e))) := by
  refine ⟨fun e => [0, 0, 1, 1, 0, 2, 3, 3, 0, 4, 5, 5, 0, 4, 5, 5].getD e.val 0, fun e he => ?_, fun j hj => ?_⟩
  swap
  · have k : ∀ j < 6, (cD.filter fun e => [0, 0, 1, 1, 0, 2, 3, 3, 0, 4, 5, 5, 0, 4, 5, 5].getD e.val 0 = j).card ≤ [1, 2, 1, 2, 2, 4].getD j 0 := by decide
    change j < 6 at hj; have k := k j hj; interval_cases j <;> exact k
  rw [show cD = {1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15} by decide] at he
  simp only [mem_insert, mem_singleton] at he
  have l : ∀ j < 6, j < 6 := fun _ h => h
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨l 0 (by decide), h1⟩, ⟨l 1 (by decide), h2⟩, ⟨l 1 (by decide), h2⟩, ⟨l 2 (by decide), h5⟩, ⟨l 3 (by decide), h6⟩, ⟨l 3 (by decide), h6⟩, ⟨l 4 (by decide), h9⟩, ⟨l 5 (by decide), h10⟩, ⟨l 5 (by decide), h10⟩, ⟨l 4 (by decide), h9⟩, ⟨l 5 (by decide), h10⟩, ⟨l 5 (by decide), h10⟩]
theorem cls_0 {A : List ℕ} {L : ℕ → ℕ → ℚ} (h : Ser A L) : Cls cH [(4, A)] fun _ => L :=
  ⟨fun _ => 0, fun _ _ => ⟨Nat.one_pos, h⟩, fun j hj => by
    have k : ∀ j < 1, (cH.filter fun _ => 0 = j).card ≤ [4].getD j 0 := by decide
    change j < 1 at hj; have k := k j hj; interval_cases j; exact k⟩
theorem cls_e {s s' : Finset L16} {G : List (ℕ × List ℕ)} {F F' : L16 → ℕ → ℕ → ℚ} (h : Cls s G F) (hs : s' = s) (hF : ∀ e ∈ s, F' e = F e) : Cls s' G F' := by
  subst hs; obtain ⟨c, a, b⟩ := h
  exact ⟨c, fun e he => by rw [hF e he]; exact a e he, b⟩
theorem cD0 : cD.erase 0 = cD := by decide
theorem mH {e : L16} (h : e ∈ cH) : e.val % 4 = 0 := (mem_filter.mp h).2
theorem mD {e : L16} (h : e ∈ cD) : ¬ e.val % 4 = 0 := (mem_filter.mp h).2
/-! ### The forms -/
theorem ix_fo (D : Dt1) : P512G.ixF (fo D 0) = 0 ∧ P512G.ixF (fo D 1) = 1 ∧ P512G.ixF (fo D 2) = 2 ∧ P512G.ixF (fo D 3) = 3 ∧ P512G.ixF (fo D 4) = 4 :=
  ⟨(P512G.ixF_ok _).1 rfl rfl, (P512G.ixF_ok _).2.1 rfl rfl, (P512G.ixF_ok _).2.2.1 rfl rfl, (P512G.ixF_ok _).2.2.2.1 rfl rfl, (P512G.ixF_ok _).2.2.2.2 rfl rfl⟩
theorem fo_0 (D : Dt1) (e : L16) : L0.FS (fo D 0) e = (fun N x z => t4 10 (P512G.tFS0 (rZ e)) N 0 x z) ∧ L0.FP (fo D 0) e = t3 10 (P512G.tFP0 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 0) e = t3 10 (P512G.tFQ0 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 0) e = t3 10 (P512G.tFQ0 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_1 (D : Dt1) (e : L16) : L0.FS (fo D 1) e = (fun N x z => t4 10 (P512G.tFS1 (rZ e)) N 0 x z) ∧ L0.FP (fo D 1) e = t3 10 (P512G.tFP1 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 1) e = t3 10 (P512G.tFQ1 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 1) e = t3 10 (P512G.tFQ1 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_2 (D : Dt1) (e : L16) : L0.FS (fo D 2) e = (fun N x z => t4 10 (P512G.tFS2 (rZ e)) N 0 x z) ∧ L0.FP (fo D 2) e = t3 10 (P512G.tFP2 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 2) e = t3 10 (P512G.tFQ2 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 2) e = t3 10 (P512G.tFQ2 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.2.1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_3 (D : Dt1) (e : L16) : L0.FS (fo D 3) e = (fun N x z => t4 10 (P512G.tFS3 (rZ e)) N 0 x z) ∧ L0.FP (fo D 3) e = t3 10 (P512G.tFP3 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 3) e = t3 10 (P512G.tFQ3 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 3) e = t3 10 (P512G.tFQ3 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.2.2.1]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
theorem fo_4 (D : Dt1) (e : L16) : L0.FS (fo D 4) e = (fun N x z => t4 10 (P512G.tFS4 (rZ e)) N 0 x z) ∧ L0.FP (fo D 4) e = t3 10 (P512G.tFP4 (rZ e)) ∧
    (e.val % 4 = 0 → L0.FQ (fo D 4) e = t3 10 (P512G.tFQ4 0)) ∧ (¬ e.val % 4 = 0 → L0.FQ (fo D 4) e = t3 10 (P512G.tFQ4 (rZ e))) := by
  simp only [L0, P512G.pF, (ix_fo D).2.2.2.2]
  exact ⟨rfl, rfl, fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; rfl⟩
/-- **Literals that do not depend on `g`.** -/
theorem z_lc (D : Dt1) : P512Z.LcOK L0 D L0r where
  K i hi := by interval_cases i <;> decide +kernel
  S i hi := by
    interval_cases i
    · simp only [(fo_0 D _).1]; exact tG_ok sF0_eq (si_H P512G.tFS0)
    · simp only [(fo_1 D _).1]; exact tG_ok sF1_eq (si_H P512G.tFS1)
    · simp only [(fo_2 D _).1]; exact tG_ok sF2_eq (si_H P512G.tFS2)
    · simp only [(fo_3 D _).1]; exact tG_ok sF3_eq (si_D P512G.tFS3)
    · simp only [(fo_4 D _).1]; exact tG_ok sF4_eq (si_D P512G.tFS4)
  SH := pG_ok sPH_eq (si_H P512G.tPSx) (by decide +kernel)
  SD := pG_ok sPD_eq (si_D P512G.tPSx) (by decide +kernel)
theorem z_lcv (D : Dt1) : P512Z.LcOK L0 D L0v := ⟨fun i hi => by interval_cases i <;> decide +kernel, (z_lc D).S, (z_lc D).SH, (z_lc D).SD⟩
theorem z_la (q : ℕ) (D : Dt1) : P512Z.LcOK L0 D (La q) := by rcases La_cs q with h | h <;> rw [h] <;> [exact z_lcv D; exact z_lc D]
theorem La_J (q : ℕ) : (La q).J = L0r.J := by rcases La_cs q with h | h <;> rw [h] <;> rfl
/-- **Literals for `g = 1`.** -/
theorem z_lg1 (D : Dt1) : P512Z.LgOK L0 D L0r.J 1 Lgr1 where
  K2 := se aK2_1_eq (by decide)
  J h := absurd rfl h
  KU := se aKU_1_eq (by decide)
  FP i hi := by
    interval_cases i
    · exact cls_e (cls_H P512G.tFP0 (se aFP0_4_1_eq (by decide)) (se aFP0_8_1_eq (by decide))) rfl fun e _ => by rw [(fo_0 D e).2.1]
    · exact cls_e (cls_H P512G.tFP1 (se aFP1_4_1_eq (by decide)) (se aFP1_8_1_eq (by decide))) rfl fun e _ => by rw [(fo_1 D e).2.1]
    · exact cls_e (cls_H P512G.tFP2 (se aFP2_4_1_eq (by decide)) (se aFP2_8_1_eq (by decide))) rfl fun e _ => by rw [(fo_2 D e).2.1]
    · exact cls_e (cls_D P512G.tFP3 (se aFP3_1_1_eq (by decide)) (se aFP3_2_1_eq (by decide)) (se aFP3_5_1_eq (by decide)) (se aFP3_6_1_eq (by decide)) (se aFP3_9_1_eq (by decide)) (se aFP3_10_1_eq (by decide))) cD0 fun e _ => by rw [(fo_3 D e).2.1]
    · exact cls_e (cls_D P512G.tFP4 (se aFP4_1_1_eq (by decide)) (se aFP4_2_1_eq (by decide)) (se aFP4_5_1_eq (by decide)) (se aFP4_6_1_eq (by decide)) (se aFP4_9_1_eq (by decide)) (se aFP4_10_1_eq (by decide))) cD0 fun e _ => by rw [(fo_4 D e).2.1]
  FQ i hi := by
    interval_cases i
    · exact cls_e (cls_0 (se aFQ0_0_1_eq (by decide))) rfl fun e he => by rw [(fo_0 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ1_0_1_eq (by decide))) rfl fun e he => by rw [(fo_1 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ2_0_1_eq (by decide))) rfl fun e he => by rw [(fo_2 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_D P512G.tFQ3 (se aFQ3_1_1_eq (by decide)) (se aFQ3_2_1_eq (by decide)) (se aFQ3_5_1_eq (by decide)) (se aFQ3_6_1_eq (by decide)) (se aFQ3_9_1_eq (by decide)) (se aFQ3_10_1_eq (by decide))) rfl fun e he => by rw [(fo_3 D e).2.2.2 (mD he)]
    · exact cls_e (cls_D P512G.tFQ4 (se aFQ4_1_1_eq (by decide)) (se aFQ4_2_1_eq (by decide)) (se aFQ4_5_1_eq (by decide)) (se aFQ4_6_1_eq (by decide)) (se aFQ4_9_1_eq (by decide)) (se aFQ4_10_1_eq (by decide))) rfl fun e he => by rw [(fo_4 D e).2.2.2 (mD he)]
  PPH := cls_H P512G.tPPx (se aPP_4_1_eq (by decide)) (se aPP_8_1_eq (by decide))
  PPD := cls_e (cls_D P512G.tPPx (se aPP_1_1_eq (by decide)) (se aPP_2_1_eq (by decide)) (se aPP_5_1_eq (by decide)) (se aPP_6_1_eq (by decide)) (se aPP_9_1_eq (by decide)) (se aPP_10_1_eq (by decide))) cD0 fun _ _ => rfl
  PQH := cls_e (cls_0 (se aPQ_0_1_eq (by decide))) rfl fun e he => by simp only [L0, if_pos (mH he)]; rfl
  PQD := cls_e (cls_D P512G.tPQx (se aPQ_1_1_eq (by decide)) (se aPQ_2_1_eq (by decide)) (se aPQ_5_1_eq (by decide)) (se aPQ_6_1_eq (by decide)) (se aPQ_9_1_eq (by decide)) (se aPQ_10_1_eq (by decide))) rfl fun e he => by simp only [L0, if_neg (mD he)]
/-- **Literals for `g = 2`.** -/
theorem z_lg2 (D : Dt1) : P512Z.LgOK L0 D L0r.J 2 Lgr2 where
  K2 := se aK2_2_eq (by decide)
  J h := by change Ser aJ0 _; rw [← aJ0_eq]; exact aJ_ok _ _
  KU := se aKU_2_eq (by decide)
  FP i hi := by
    interval_cases i
    · exact cls_e (cls_H P512G.tFP0 (se aFP0_4_2_eq (by decide)) (se aFP0_8_2_eq (by decide))) rfl fun e _ => by rw [(fo_0 D e).2.1]
    · exact cls_e (cls_H P512G.tFP1 (se aFP1_4_2_eq (by decide)) (se aFP1_8_2_eq (by decide))) rfl fun e _ => by rw [(fo_1 D e).2.1]
    · exact cls_e (cls_H P512G.tFP2 (se aFP2_4_2_eq (by decide)) (se aFP2_8_2_eq (by decide))) rfl fun e _ => by rw [(fo_2 D e).2.1]
    · exact cls_e (cls_D P512G.tFP3 (se aFP3_1_2_eq (by decide)) (se aFP3_2_2_eq (by decide)) (se aFP3_5_2_eq (by decide)) (se aFP3_6_2_eq (by decide)) (se aFP3_9_2_eq (by decide)) (se aFP3_10_2_eq (by decide))) cD0 fun e _ => by rw [(fo_3 D e).2.1]
    · exact cls_e (cls_D P512G.tFP4 (se aFP4_1_2_eq (by decide)) (se aFP4_2_2_eq (by decide)) (se aFP4_5_2_eq (by decide)) (se aFP4_6_2_eq (by decide)) (se aFP4_9_2_eq (by decide)) (se aFP4_10_2_eq (by decide))) cD0 fun e _ => by rw [(fo_4 D e).2.1]
  FQ i hi := by
    interval_cases i
    · exact cls_e (cls_0 (se aFQ0_0_2_eq (by decide))) rfl fun e he => by rw [(fo_0 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ1_0_2_eq (by decide))) rfl fun e he => by rw [(fo_1 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_0 (se aFQ2_0_2_eq (by decide))) rfl fun e he => by rw [(fo_2 D e).2.2.1 (mH he)]; rfl
    · exact cls_e (cls_D P512G.tFQ3 (se aFQ3_1_2_eq (by decide)) (se aFQ3_2_2_eq (by decide)) (se aFQ3_5_2_eq (by decide)) (se aFQ3_6_2_eq (by decide)) (se aFQ3_9_2_eq (by decide)) (se aFQ3_10_2_eq (by decide))) rfl fun e he => by rw [(fo_3 D e).2.2.2 (mD he)]
    · exact cls_e (cls_D P512G.tFQ4 (se aFQ4_1_2_eq (by decide)) (se aFQ4_2_2_eq (by decide)) (se aFQ4_5_2_eq (by decide)) (se aFQ4_6_2_eq (by decide)) (se aFQ4_9_2_eq (by decide)) (se aFQ4_10_2_eq (by decide))) rfl fun e he => by rw [(fo_4 D e).2.2.2 (mD he)]
  PPH := cls_H P512G.tPPx (se aPP_4_2_eq (by decide)) (se aPP_8_2_eq (by decide))
  PPD := cls_e (cls_D P512G.tPPx (se aPP_1_2_eq (by decide)) (se aPP_2_2_eq (by decide)) (se aPP_5_2_eq (by decide)) (se aPP_6_2_eq (by decide)) (se aPP_9_2_eq (by decide)) (se aPP_10_2_eq (by decide))) cD0 fun _ _ => rfl
  PQH := cls_e (cls_0 (se aPQ_0_2_eq (by decide))) rfl fun e he => by simp only [L0, if_pos (mH he)]; rfl
  PQD := cls_e (cls_D P512G.tPQx (se aPQ_1_2_eq (by decide)) (se aPQ_2_2_eq (by decide)) (se aPQ_5_2_eq (by decide)) (se aPQ_6_2_eq (by decide)) (se aPQ_9_2_eq (by decide)) (se aPQ_10_2_eq (by decide))) rfl fun e he => by simp only [L0, if_neg (mD he)]
end P512V
