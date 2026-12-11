import ShrincsGolfCandidate.S2795.PairKPrg2
import ShrincsGolfCandidate.S2795.PairLinkA
/-! # Programs for rounds 0 and 1 are right: tables and means (`PairKSa.lean`) -/
namespace P512K
open P512S Finset
open P512G hiding cond_ble an_eq
open ShrincsGolfCandidate.M167_2832.SplitFast (nth cond_ble)
set_option exponentiation.threshold 100000
theorem pE (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem dE (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mE (a b : ℕ) : Nat.mod a b = a % b := rfl
/-- Usual notation. -/
macro "nrm" : tactic => `(tactic| simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, pE, dE, mE, Nat.succ_eq_add_one])
theorem mn_eq (a b : ℕ) : mn a b = min a b := by unfold mn; rw [cond_ble, min_def]
theorem mx_eq (a b : ℕ) : mx a b = max a b := by unfold mx; rw [cond_ble, max_def]
theorem cl_le {n d : ℕ} (hd : 0 < d) : (n : ℚ) / d ≤ cl n d := by
  have h : n ≤ cl n d * d := by
    change n ≤ (n + (d - 1)) / d * d
    have := Nat.div_add_mod (n + (d - 1)) d; have := Nat.mod_lt (n + (d - 1)) hd
    rw [mul_comm]; omega
  rw [div_le_iff₀ (by exact_mod_cast hd)]; exact_mod_cast h
theorem cl_ge {n d : ℕ} (hd : 0 < d) {v : ℚ} (h : v * d ≤ n) : v ≤ cl n d := le_trans (by rwa [le_div_iff₀ (by exact_mod_cast hd)]) (cl_le hd)
theorem get_bd {m : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a ≤ m) (i : ℕ) : get 0 l i ≤ m := by rw [get_eq]; exact mem_bd h i
theorem get_mem {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i ∈ l ∨ get d l i = d := by
  rw [get_eq, List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h]; exact Or.inl (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact Or.inr rfl
theorem bd2_ok {m : ℕ} {T : T2} (h : bd2 m T = true) (i j : ℕ) : get 0 (get [] T i) j ≤ m := by
  rcases get_mem [] T i with h' | h'
  · exact get_bd (bd_ok (al_ok h _ h')) j
  · rw [h', get_eq]; simp
theorem bd3_ok {m : ℕ} {T : P512K.T3} (h : bd3 m T = true) (i j k : ℕ) : g3 T i j k ≤ m := by
  unfold g3
  rcases get_mem [] T i with h' | h'
  · exact bd2_ok (al_ok h _ h') j k
  · rw [h', show get ([] : List ℕ) [] j = [] from rfl, get_eq]; simp
/-! ### Tables with three indices -/
def rw3 (T : P512K.T3) (a b : ℕ) : List ℕ := get [] (get [] T (min a 8)) (a + b - min a 8)
theorem rd3_eq (T : P512K.T3) (a b h : ℕ) : rd3 T a b h = get 0 (rw3 T a b) h := by unfold rd3 g3 rw3; rw [mn_eq]; rfl
theorem tabQ_rd (T : P512K.T3) (e a b h : ℕ) : tabQ T e a b h = (rd3 T a b h : ℚ) / 2 ^ e := by rw [rd3_eq]; rfl
theorem lt1 {a b : ℕ} (h : a ≤ b) : a ∈ List.range (Nat.succ b) := List.mem_range.mpr (by omega)
theorem alr_ok {q : ℕ} {T : P512K.T3} {f : List ℕ → List ℕ → ℕ → Bool} (H : alr q T f = true) (a b h : ℕ) (hq : a + b + h + 1 ≤ q) : f (rw3 T a b) (rw3 T a (b + 1)) h = true := by
  have e : min a 8 ≤ mn q 8 := by rw [mn_eq]; omega
  have H := al_ok H _ (lt1 e)
  rw [ev_eq] at H
  have H := al_ok H (a + b - min a 8) (lt1 (show _ ≤ q - min a 8 by omega))
  rw [ev_eq, ev_eq] at H
  have H := al_ok H h (List.mem_range.mpr (show h < q - min a 8 - (a + b - min a 8) by omega))
  rw [show rw3 T a (b + 1) = get [] (get [] T (min a 8)) (Nat.succ (a + b - min a 8)) by unfold rw3; congr 1; omega]
  exact H
theorem ckG_ok {q : ℕ} {T T' : P512K.T3} (H : ckG q T T' = true) {a b h : ℕ} (hq : a + b + h ≤ q) : rd3 T a b h ≤ rd3 T' a b h := by
  have e : min a 8 ≤ mn q 8 := by rw [mn_eq]; omega
  have H := al_ok H _ (lt1 e)
  rw [ev_eq, ev_eq] at H
  have H := al_ok H (a + b - min a 8) (lt1 (show _ ≤ q - min a 8 by omega))
  rw [ev_eq, ev_eq] at H
  have H := al_ok H h (lt1 (show h ≤ q - min a 8 - (a + b - min a 8) by omega))
  rw [rd3_eq, rd3_eq]; exact Nat.le_of_ble_eq_true H
theorem dv2 {x y : ℚ} (e : ℕ) (h : x ≤ y) : x / 2 ^ e ≤ y / 2 ^ e := div_le_div_of_nonneg_right h (by positivity)
theorem ckG_q {q : ℕ} {T T' : P512K.T3} (H : ckG q T T' = true) (e : ℕ) : ∀ a b h, a + b + h ≤ q → tabQ T e a b h ≤ tabQ T' e a b h := fun a b h hq => by
  rw [tabQ_rd, tabQ_rd]; exact dv2 _ (by exact_mod_cast ckG_ok H hq)
theorem tq_nn (T : P512K.T3) (e a b h : ℕ) : 0 ≤ tabQ T e a b h := by rw [tabQ_rd]; positivity
theorem k_up {x y k : ℕ} {κ : ℚ} (hk : κ = k / 1024) (e : ℕ) (h : x * 1024 ≤ k * y) : (x : ℚ) / 2 ^ e ≤ κ * (y / 2 ^ e) := by
  have h : (x : ℚ) * 1024 ≤ k * y := by exact_mod_cast h
  rw [hk, ← mul_div_assoc]; exact dv2 _ (by linarith)
theorem ckH_ok {q kh : ℕ} {T : P512K.T3} (H : ckH q kh T = true) {κ : ℚ} (hk : κ = kh / 1024) (k1 : 1024 ≤ kh) (e : ℕ) : HClo q κ (tabQ T e) where
  k1 := by rw [hk, le_div_iff₀ (by norm_num)]; exact_mod_cast by omega
  nn a b h _ := tq_nn _ _ _ _ _
  clo a b h hq := by
    have := Nat.le_of_ble_eq_true (alr_ok H a b h hq)
    rw [tabQ_rd, tabQ_rd, rd3_eq, rd3_eq]
    exact k_up hk e this
theorem ckM_ok {q : ℕ} {T : P512K.T3} (H : ckM q T = true) (e : ℕ) : YOk q (tabQ T e) where
  nn a b h _ := tq_nn _ _ _ _ _
  mb a b h hq := by
    have := Nat.le_of_ble_eq_true (cnd (alr_ok H a b h hq)).2
    rw [tabQ_rd, tabQ_rd, rd3_eq, rd3_eq]; exact dv2 _ (by exact_mod_cast this)
  mh a b h hq := by
    have := Nat.le_of_ble_eq_true (cnd (alr_ok H a b h hq)).1
    rw [tabQ_rd, tabQ_rd, rd3_eq, rd3_eq]; exact dv2 _ (by exact_mod_cast this)
theorem ckB_ok {q kb : ℕ} {T : P512K.T3} (M : ckM q T = true) (H : ckB q kb T = true) {κ : ℚ} (hk : κ = kb / 1024) (k1 : 1024 ≤ kb) (e : ℕ) : YClo q κ (tabQ T e) where
  toYOk := ckM_ok M e
  k1 := by rw [hk, le_div_iff₀ (by norm_num)]; exact_mod_cast by omega
  clo a b h hq := by
    have := Nat.le_of_ble_eq_true (alr_ok H a b h hq)
    rw [tabQ_rd, tabQ_rd, rd3_eq, rd3_eq]
    exact k_up hk e this
theorem t3b_rd {q : ℕ} (f : ℕ → ℕ → ℕ → ℕ) {a b h : ℕ} (hq : a + b + h ≤ q) : rd3 (t3b q f) a b h = f (min a 8) (a + b - min a 8) h := by
  have e : min a 8 < Nat.succ (mn q 8) := by rw [mn_eq]; omega
  rw [rd3_eq, rw3, t3b, get_tab _ _ e]
  nrm
  rw [get_tab _ _ (by omega), get_tab _ _ (by omega)]

/-! ### Means -/
theorem pv_nest (B k n : ℕ) (k0 : 0 < k) (f : ℕ → ℕ → ℕ) : pv (B ^ k) n (fun j => pv B k (f j)) = pv B (k * n) fun i => f (i / k) (i % k) := by
  induction n with
  | zero => simp [pv]
  | succ n ih =>
    have a : pv (B ^ k) (n + 1) (fun j => pv B k (f j)) = pv (B ^ k) n (fun j => pv B k (f j)) + pv B k (f n) * (B ^ k) ^ n := sum_range_succ _ _
    rw [a, ih, Nat.mul_succ, pv_split, ← pow_mul, mul_comm (pv B k (f n))]
    congr 2
    exact pv_congr fun i hi => by rw [Nat.mul_add_div k0, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]; rfl
/-- The table `F` of one hit number `x`, packed. -/
theorem pk0_ok {w B q m x e : ℕ} {T : P512K.T3} (hw : B = 2 ^ w) (hm : bd3 m T = true) (hB : m < B) (hq : q ≤ 28) (hx : x ≤ q) : ∃ v, SP B (29 * (q - x + 1)) m (pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x) v ∧
    ∀ j k, j + k ≤ q - x → tabQ T e x j k * 2 ^ e ≤ v (29 * j + k) := by
  have row : ∀ j, get 0 (get [] (mp (fun R => mp (fun r => pkn B 29 r) R) T) (min x 8)) (x + j - min x 8) = pv B 29 fun i => get 0 (rw3 T x j) i := fun j => by
    have z : pkn B 29 [] = 0 := rfl
    have g : ∀ {α β : Type} (f : α → β) (d : α) (l : List α) (i : ℕ), get (f d) (mp f l) i = f (get d l i) := fun f d l i => by
      rw [get_eq, get_eq, mp_eq, List.getD_map]
    rw [show ([] : List ℕ) = mp (fun r => pkn B 29 r) [] from rfl, g (fun R => mp (fun r => pkn B 29 r) R), ← z, g (fun r => pkn B 29 r), pkn_eq]; rfl
  have lt : ∀ j i, get 0 (rw3 T x j) i ≤ m := fun j i => bd3_ok hm _ _ _
  refine ⟨fun i => if i < 29 * (q - x + 1) then get 0 (rw3 T x (i / 29)) (i % 29) else 0, ⟨?_, fun i => ⟨?_, fun hi => if_neg (by omega)⟩⟩, fun j k h => ?_⟩
  · have e : pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x = pv (B ^ 29) (q - x + 1) fun j => pv B 29 fun i => get 0 (rw3 T x j) i := by
      have p : 2 ^. (29 *. w) = B ^ 29 := by rw [hw, ← pow_mul, mul_comm w]; rfl
      unfold pk0; rw [p]
      rw [pk_eq, tab, mp_eq, List.length_map, List.length_range]
      refine pv_congr fun j hj => ?_
      rw [← row, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, mn_eq]; rfl
    rw [e, pv_nest _ _ _ (by norm_num)]
    exact pv_congr fun i hi => (if_pos hi).symm
  · dsimp only; split_ifs
    · exact lt _ _
    · exact Nat.zero_le _
  · dsimp only
    rw [if_pos (by omega), Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (show k < 29 by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (show k < 29 by omega), tabQ_rd, rd3_eq, div_mul_cancel₀ _ (by positivity)]; rfl
theorem tri0 (n : ℕ) (β γ : ℚ) (F : ℕ → ℕ → ℚ) : tri n 0 β γ F = bin n β γ (F 0) := by
  unfold tri
  rw [sum_eq_single_of_mem 0 (by simp) fun j _ hj => by rw [zero_pow hj]; ring]
  simp
/-- **Means over the signatures outside the group.** -/
theorem bT_ok {w B A G M q m e x H O : ℕ} {γ : ℚ} {T : P512K.T3} (hw : B = 2 ^ w) (hm : bd3 m T = true) (hq : q ≤ 28) (hM : M = A + A + G) (h16 : M = 16 * A) (A0 : 0 < A) (hγ : γ = G / M) (hB : m * 8 ^ 28 * M ^ 28 < B) (hx : x + O + H ≤ q) :
    b16 γ (tabQ T e) x H O ≤ (g3 (bT w A G M q T) x O H : ℚ) / 2 ^ e := by
  have M0 : 0 < M := by omega
  have p1 : ∀ {a b : ℕ}, a ≤ 28 → b ≤ 28 → m * 8 ^ a * M ^ b < B := fun ha hb => lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha)) (Nat.pow_le_pow_right M0 hb)) hB
  have mB : m < B := by simpa using p1 (a := 0) (b := 0) (by omega) (by omega)
  obtain ⟨v, hv, hF⟩ := pk0_ok (e := e) hw hm mB hq (show x ≤ q by omega)
  obtain ⟨v1, h1, F1⟩ := stp_ok hw hv (show 8 = 0 + 1 + 7 by norm_num) (by norm_num) hF O (by simpa using p1 (a := O) (b := 0) (by omega) (by omega))
  obtain ⟨v2, h2, F2⟩ := stp_ok (R := q - x - O) (F := fun j k => bin O (1 / 8) (7 / 8) fun k' => tabQ T e x j (k + k')) (e := 8 ^ O * 2 ^ e) hw h1 hM M0 (fun j k h => by
    have := F1 j k (by omega)
    push_cast at this
    rw [zero_div, tri0] at this
    simpa using this) H (p1 (by omega) (by omega))
  have F2 := F2 0 0 (by omega)
  have s0 := pv_slot (show 0 < 29 * (q - x + 1) by omega) fun i _ => (h2.2 i).1.trans_lt (p1 (a := O) (b := H) (by omega) (by omega))
  rw [← h2.1, pow_zero, Nat.div_one] at s0
  have g : g3 (bT w A G M q T) x O H = cl ((stp w (29 * w) A A G)^[H] ((stp w (29 * w) 0 1 7)^[O] (pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x)) % B) (M ^ H * 8 ^ O) := by
    unfold g3 bT
    rw [fN_eq, fLL_eq, fN_eq]
    nrm
    rw [get_tab _ _ (by omega), fL_eq, get_tab _ _ (by omega), fL_eq, get_tab _ _ (by omega), its_get _ _ _ _ (by omega), its_get _ _ _ _ (by omega), md_eq, ← hw]
  rw [g, s0, le_div_iff₀ (by positivity)]
  refine cl_ge (by positivity) ?_
  have a : (A : ℚ) / M = 1 / 16 := by rw [h16]; have : (A : ℚ) ≠ 0 := by positivity
                                      push_cast; field_simp
  rw [a, ← hγ] at F2
  simp only [zero_add, mul_zero] at F2
  unfold b16
  push_cast
  linarith
/-- **Mean of a product table over `r` draws.** -/
theorem av_ok {w B b h m q n e x r c : ℕ} {T : P512K.T3} (hw : B = 2 ^ w) (hm : bd3 n T = true) (hq : q ≤ 28) (hM : b + h ≤ m) (m0 : 0 < m) (hB : n * m ^ 28 < B) (hx : x + r + c ≤ q) :
    avP (tabQ T e x) m b h r c ≤ (g3 (vT w b h m q T) x r c : ℚ) / 2 ^ e ∧ (c = 0 → avP (tabQ T e x) m b h r c ≤ (g3 (vT0 w b h m q T) x r c : ℚ) / 2 ^ e) := by
  have p1 : ∀ {a : ℕ}, a ≤ 28 → n * m ^ a < B := fun ha => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right m0 ha)) hB
  have mB : n < B := by simpa using p1 (a := 0) (by omega)
  obtain ⟨v, hv, hF⟩ := pk0_ok (e := e) hw hm mB hq (show x ≤ q by omega)
  obtain ⟨v1, h1, F1⟩ := stp_ok hw hv (show m = b + h + (m - b - h) by omega) m0 hF r (p1 (by omega))
  have F1 := F1 0 c (by omega)
  have main : avP (tabQ T e x) m b h r c ≤ (cl ((stp w (29 * w) b h (m - b - h))^[r] (pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x) / B ^ c % B) (m ^ r) : ℚ) / 2 ^ e := by
    rw [h1.1, pv_slot (show c < 29 * (q - x + 1) by omega) fun i _ => (h1.2 i).1.trans_lt (p1 (by omega)), le_div_iff₀ (by positivity)]
    refine cl_ge (by positivity) ?_
    simp only [zero_add, mul_zero] at F1
    unfold avP
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at F1
    simp only [add_comm c] at F1
    push_cast
    linarith
  refine ⟨main.trans_eq ?_, fun c0 => main.trans_eq ?_⟩
  · unfold g3 vT
    rw [fN_eq, fLL_eq, fN_eq]
    nrm
    rw [get_tab _ _ (by omega), fL_eq, get_tab _ _ (by omega), fN_eq, fN_eq, get_tab _ _ (by omega), its_get _ _ _ _ (by omega), md_eq, sr_eq, pow_mul, ← hw]
  · subst c0
    unfold g3 vT0
    rw [fN_eq, fLL_eq, fN_eq]
    nrm
    rw [get_tab _ _ (by omega), fL_eq, get_tab _ _ (by omega), its_get _ _ _ _ (by omega), md_eq, ← hw, pow_zero, Nat.div_one]
    rfl
end P512K
