import ShrincsGolfCandidate.S2795.PairM1Step
import ShrincsGolfCandidate.S2795.PairM1Prog
import ShrincsGolfCandidate.S2795.PairM2Sound
/-! Soundness of the kernel program of step M1. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

theorem c8_eq (a : ℕ) : c8 a = min a 8 := by unfold c8; rw [cond_ble]; split_ifs <;> omega

theorem cup_ge (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℚ) / b ≤ cup a b := by
  rw [div_le_iff₀ (by exact_mod_cast h)]
  have e : cup a b = (a + (b - 1)) / b := rfl
  have d := Nat.div_add_mod (a + (b - 1)) b
  have m := Nat.mod_lt (a + (b - 1)) h
  rw [← e] at d
  have : a ≤ cup a b * b := by rw [mul_comm]; omega
  exact_mod_cast this

theorem plo_le {q K n : ℕ} (h : n ≤ q) : ((nth 0 (plo q K) n : ℕ) : ℚ) ≤ 2 ^ 40 * ((K : ℚ) / 2 ^ 16) ^ n := by
  unfold plo
  rw [mp_eq, nth_map 0 _ (by simp only [Nat.succ_eq_add_one]; omega)]
  refine (Nat.cast_div_le (α := ℚ)).trans (le_of_eq ?_)
  change ((K ^ n * 2 ^ 40 : ℕ) : ℚ) / ((2 ^ (16 * n) : ℕ) : ℚ) = _
  push_cast
  rw [div_pow, ← pow_mul]; ring

/-! ### Same next leaf -/
/-- Entries of `eS`. -/
noncomputable def ee (T : ℕ) (E : List (List ℕ)) (x y : ℕ) : ℕ := cup (nth 0 (nth [] E x) y * 1048577) T
theorem eS_nth {q x : ℕ} (h : x ≤ q) (T : ℕ) (E : List (List ℕ)) : nth [] (eS q T E) x = rl (q - x + 1) (ee T E x) := by
  unfold eS; rw [mp_eq, nth_map [] _ (by simp only [Nat.succ_eq_add_one]; omega), mp_eq]; rfl

/-- `dt_ge` for `κ = 1`, owner slot, longer second list. -/
theorem own_ge {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true)
    (hl : lowR q 65536 (cntr q 65536 KT) = true) {a b n : ℕ} (hs : a + b ≤ q) (hn : a + b + 1 ≤ n) {U : ℕ → ℕ} (hU : ∀ x ≤ a + b, U x < 2 ^ 57)
    {β : ℕ → ℚ} (hβ : ∀ x ≤ a + b, β x ≤ U x) :
    2 ^ 64 * ∑ x ∈ range (a + b + 1), k1N KT a b x * β x ≤ own (dt (nth [] (cntr q 65536 KT) (a + b)) (rl n U)) (a + b) a := by
  have g := dt_ge (d := 0) hQ hq hK hl hs (by omega) hU hβ
  have e : dt (nth [] (cntr q 65536 KT) (a + b)) (rl n U) = dt (nth [] (cntr q 65536 KT) (a + b)) (rl (a + b + 1) U) := by
    rw [cntr_nth hQ hK, nth_map [] _ (by omega), dt_rl _ _ _ _ hn, dt_rl _ _ _ _ le_rfl]
  have e3 : ∀ x, mK (kdN KT) (((65536 : ℕ) : ℚ) / 2 ^ 16) 0 a b x = k1N KT a b x := fun x => by
    unfold mK k1N
    refine sum_congr rfl fun y _ => ?_
    rw [show ((65536 : ℕ) : ℚ) / 2 ^ 16 = 1 by norm_num, one_pow, one_mul]
  simp only [e3] at g
  unfold own
  rw [e, c8_eq, c8_eq]
  exact g

theorem m1S_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {tE t1 u eE g : ℕ} {E : List (List ℕ)} {f : FamL}
    (h : m1S q tE t1 u KT E f = true) (hu : 2 * g + 40 + t1 + tE = 148 + eE + u) {a b a' b' : ℕ} (hs : a + b + (a' + b') ≤ q) :
    mgM (k1N KT) (fun x y => ((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20)) a b a' b' ≤ (famN f g).E a a' * (famN f g).be ^ (b + b') := by
  unfold m1S at h
  simp only [fn_eq, fn1_eq, fn2_eq] at h
  obtain ⟨hl, h⟩ := cond_tt h
  obtain ⟨hE, h⟩ := cond_tt h
  have h1 := allL_ok (allL_ok h (a' + b') (List.mem_range.mpr (Nat.lt_succ_of_le (by omega)))) a' (List.mem_range.mpr (Nat.lt_succ_of_le (by omega)))
  obtain ⟨hc, h2⟩ := cond_tt h1
  have h3 := Nat.le_of_ble_eq_true (allL_ok (allL_ok h2 (a + b) (List.mem_range.mpr (Nat.lt_succ_of_le (show a + b ≤ q - (a' + b') by omega)))) a
    (List.mem_range.mpr (Nat.lt_succ_of_le (by omega))))
  clear h h1 h2
  let Ns : ℕ → ℕ := fun x => dt (nth [] (cntr q 65536 KT) (a' + b')) (rl (q - x + 1) (ee (2 ^ tE) E x))
  let col : ℕ → ℕ := fun x => cup (own (Ns x) (a' + b') a') (2 ^ t1)
  have ec : mp (fun N => cup (own N (a' + b') a') (Nat.pow 2 t1)) (mp (fun x => dt (nth [] (cntr q 65536 KT) (a' + b')) (nth [] (eS q (Nat.pow 2 tE) E) x))
      (List.range (Nat.succ (Nat.sub q (a' + b'))))) = rl (q - (a' + b') + 1) col := by
    rw [mp_eq, mp_eq, List.map_map]
    refine rl_congr rfl fun x hx => ?_
    simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hx
    simp only [Function.comp, col, Ns]
    rw [eS_nth (by omega)]; rfl
  rw [ec] at h3 hc
  have hb : Nat.add (Nat.sub (a + b) a) (Nat.sub (a' + b') a') = b + b' := by
    change a + b - a + (a' + b' - a') = _; omega
  rw [hb] at h3
  -- sizes
  have E57 : ∀ x ≤ q, ∀ y ≤ q - x, ee (2 ^ tE) E x y < 2 ^ 57 := fun x hx y hy => by
    have m := allL_ok hE (nth [] (eS q (Nat.pow 2 tE) E) x) (nth_mem [] (by unfold eS; rw [mp_eq]; simp; omega))
    rw [eS_nth hx] at m
    exact small_ok m _ (List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), rfl⟩)
  have c57 : ∀ x ≤ a + b, col x < 2 ^ 57 := fun x hx => small_ok hc _ (List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)
  -- inner sum
  let I1 : ℕ → ℚ := fun x => ∑ y ∈ range (a' + b' + 1), k1N KT a' b' y * (((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ tE)
  have s1 : ∀ x ≤ a + b, 2 ^ 64 * I1 x / 2 ^ t1 ≤ col x := fun x hx => by
    refine le_trans ?_ (cup_ge _ (by positivity))
    push_cast
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine own_ge hQ hq hK hl (by omega) (by omega) (fun y hy => E57 x (by omega) y (by omega)) fun y _ => ?_
    refine le_trans (le_of_eq ?_) (cup_ge _ (by positivity))
    push_cast; rfl
  have s2 := own_ge hQ hq hK hl (a := a) (b := b) (n := q - (a' + b') + 1) (by omega) (by omega) c57 s1
  have h4 : ((own (dt (nth [] (cntr q 65536 KT) (a + b)) (rl (q - (a' + b') + 1) col)) (a + b) a : ℕ) : ℚ) * 2 ^ u ≤
      ((nth 0 (nth [] f.E a) a' : ℕ) : ℚ) * (nth 0 (plo q f.be) (b + b') : ℕ) := by exact_mod_cast h3
  have p := mul_le_mul_of_nonneg_left (plo_le (K := f.be) (show b + b' ≤ q by omega)) (show (0 : ℚ) ≤ ((nth 0 (nth [] f.E a) a' : ℕ) : ℚ) by positivity)
  have s3 := (mul_le_mul_of_nonneg_right s2 (show (0 : ℚ) ≤ 2 ^ u by positivity)).trans (h4.trans p)
  have eM : mgM (k1N KT) (fun x y => ((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20)) a b a' b' =
      (∑ x ∈ range (a + b + 1), k1N KT a b x * I1 x) * (2 ^ tE / 2 ^ (eE + 20)) := by
    unfold mgM
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [I1]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    field_simp
  have eL : 2 ^ 64 * ∑ x ∈ range (a + b + 1), k1N KT a b x * (2 ^ 64 * I1 x / 2 ^ t1) = (∑ x ∈ range (a + b + 1), k1N KT a b x * I1 x) * (2 ^ 128 / 2 ^ t1) := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [show (128 : ℕ) = 64 + 64 by norm_num, pow_add]; ring
  rw [eL] at s3
  rw [eM]
  simp only [famN]
  generalize (∑ x ∈ range (a + b + 1), k1N KT a b x * I1 x) = X at *
  generalize ((nth 0 (nth [] f.E a) a' : ℕ) : ℚ) = F at *
  generalize ((f.be : ℚ) / 2 ^ 16) ^ (b + b') = B at *
  have two : (2 : ℚ) ^ (2 * g) * 2 ^ 40 * 2 ^ t1 * 2 ^ tE = 2 ^ 128 * 2 ^ (eE + 20) * 2 ^ u := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hp : (0 : ℚ) < 2 ^ 40 := by positivity
  rw [mul_div_assoc', div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at s3
  have k1 : (0 : ℚ) < 2 ^ 40 * 2 ^ t1 := by positivity
  refine le_of_mul_le_mul_right ?_ k1
  calc _ = X * (2 ^ (2 * g) * 2 ^ 40 * 2 ^ t1 * 2 ^ tE) := by ring
    _ = X * 2 ^ 128 * 2 ^ u * 2 ^ (eE + 20) := by rw [two]; ring
    _ ≤ F * (2 ^ 40 * B) * 2 ^ t1 * 2 ^ (eE + 20) := mul_le_mul_of_nonneg_right s3 (by positivity)
    _ = _ := by ring

/-! ### Different next leaves -/
theorem belM_ok {B : ℕ} {l : List ℕ} (h : belM B l = true) : ∀ a ∈ l, a < B := fun a ha => Nat.le_of_ble_eq_true (allL_ok h a ha)

theorem lowB_ok {B : ℕ} : ∀ (n N : ℕ), lowB B n N = true → ∀ i < n, slot 128 N i < B
  | 0, N, h, i, hi => absurd hi (by omega)
  | n + 1, N, h, i, hi => by
    have e : lowB B (n + 1) N = cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 128))) B) (fn (Nat.div N (Nat.pow 2 128)) (lowB B n)) false := rfl
    rw [e, fn_eq] at h
    obtain ⟨h1, h2⟩ := cond_tt h
    cases i with
    | zero => rw [slot_zero]; exact Nat.le_of_ble_eq_true h1
    | succ i => rw [slot_succ]; exact lowB_ok n _ h2 i (by omega)

/-- Slots of the contraction with the weights `w`. -/
noncomputable def mmW (w : ℕ → ℕ) (KT : List (List (List ℕ))) (s x i : ℕ) : ℕ := ∑ y ∈ range (s - x + 1), ws KT s x y i * w y

theorem cnt_nth {Q q : ℕ} (hQ : q ≤ Q) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (w : ℕ → ℕ) :
    cnt q (rl (q + 1) w) KT = rl (q + 1) fun s => rl (s + 1) fun x => pack 128 (nS s) (mmW w KT s x) := by
  obtain ⟨h1, h2⟩ := kt_ok hQ hK
  change mp (fun R => mp (fun r => dt r (rl (q + 1) w)) R) (tk (q + 1) KT) = _
  rw [h1, mp_eq, List.map_map]
  refine rl_congr rfl fun s hs => ?_
  obtain ⟨h3, h4⟩ := h2 s (by omega)
  refine (mp_eq _ _).trans ?_
  rw [h3, List.map_map]
  refine rl_congr rfl fun x hx => ?_
  refine (dt_rl _ _ _ _ (by omega)).trans ?_
  unfold mmW
  rw [← pack_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  rw [(h4 x (by omega) y (by omega)).1, pack_mul]

theorem lowM_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {v : ℕ} {w : ℕ → ℕ}
    (h : lowM q v (rl (q + 1) w) KT = true) : ∀ s ≤ q, ∀ i < nS s, ∑ x ∈ range (s + 1), mmW w KT s x i < 2 ^ (70 + v) := by
  let w' : ℕ → ℕ := fun y => cup (w y) (2 ^ 30)
  have e' : mp (fun a => cup a (Nat.pow 2 30)) (rl (q + 1) w) = rl (q + 1) w' := by rw [mp_eq, List.map_map]; rfl
  unfold lowM at h
  rw [fn1_eq, e'] at h
  obtain ⟨h1, h2⟩ := cond_tt h
  intro s hs i hi
  have hp : ∀ y ≤ q, w' y < 2 ^ 72 := fun y hy => belM_ok h1 _ (List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), rfl⟩)
  have hw : ∀ y, w y ≤ 2 ^ 30 * w' y := fun y => by
    have := cup_ge (w y) (b := 2 ^ 30) (by positivity)
    rw [div_le_iff₀ (by positivity)] at this
    rw [mul_comm]; exact_mod_cast this
  have hb : ∀ x ≤ s, ∀ i, mmW w' KT s x i ≤ 29 * 2 ^ 113 := fun x hx i => by
    unfold mmW
    refine (sum_le_card_nsmul _ _ (2 ^ 113) fun y hy => ?_).trans ?_
    · rw [mem_range] at hy
      have a := (((kt_ok hQ hK).2 s hs).2 x hx y (by omega)).2 i
      have b := hp y (by omega)
      calc _ ≤ 2 ^ 41 * 2 ^ 72 := Nat.mul_le_mul a.le b.le
        _ = _ := by norm_num
    · rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hs' : ∀ i, ∑ x ∈ range (s + 1), mmW w' KT s x i < 2 ^ 128 := fun i => by
    refine ((sum_le_card_nsmul _ _ (29 * 2 ^ 113) fun x hx => hb x (by rw [mem_range] at hx; omega) i).trans
      (Nat.mul_le_mul_right _ (show _ ≤ 29 by rw [card_range]; omega))).trans_lt (by norm_num)
  rw [cnt_nth hQ hK] at h2
  have h3 := allL_ok h2 _ (List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩)
  have h4 := lowB_ok 27 _ h3 i (by rw [nS_eq] at hi; omega)
  rw [sumL_eq, sum_range_map, pack_sum, slot_pack (fun i _ => hs' i) hi] at h4
  change _ < 2 ^ (40 + v) at h4
  calc _ ≤ 2 ^ 30 * ∑ x ∈ range (s + 1), mmW w' KT s x i := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        unfold mmW
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        calc _ ≤ ws KT s x y i * (2 ^ 30 * w' y) := Nat.mul_le_mul_left _ (hw y)
          _ = _ := by ring
    _ < 2 ^ 30 * 2 ^ (40 + v) := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- **Sum over the hits**: no slot overflows, and the slot is at least the rational sum. -/
theorem dtM_ge {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {p v K : ℕ} (hv : v ≤ 57)
    (h : lowM q v (pws K (q + 1) (2 ^ p)) KT = true) {a b d : ℕ} (hs : a + b ≤ q) (hd : d < 3) {U : ℕ → ℕ} (hU : ∀ x ≤ a + b, U x < 2 ^ (57 - v))
    {β : ℕ → ℚ} (hβ : ∀ x ≤ a + b, β x ≤ U x) :
    2 ^ (40 + p) * ∑ x ∈ range (a + b + 1), mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x * β x ≤
      slot 128 (dt (nth [] (cnt q (pws K (q + 1) (2 ^ p)) KT) (a + b)) (rl (a + b + 1) U)) (3 * (min (a + b) 8 - min a 8) + d) := by
  have hi : 3 * (min (a + b) 8 - min a 8) + d < nS (a + b) := by rw [nS_eq]; omega
  rw [pws_eq] at h ⊢
  set w := pw K (2 ^ p) with hwd
  have hl := lowM_ok hQ hq hK h (a + b) hs
  rw [cnt_nth hQ hK, nth_map [] _ (by omega), dt_rl _ _ _ _ le_rfl]
  have e : ∀ x ∈ range (a + b + 1), pack 128 (nS (a + b)) (mmW w KT (a + b) x) * U x = pack 128 (nS (a + b)) fun i => mmW w KT (a + b) x i * U x :=
    fun x _ => pack_mul _ _ _
  rw [sum_congr rfl e, pack_sum, slot_pack (fun j hj => ?_) hi]
  · push_cast
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mem_range] at hx
    have m0 : 0 ≤ mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x := by
      unfold mK; exact sum_nonneg fun y _ => mul_nonneg (by positivity) (kdN_nn _ _ _ _ _ _)
    have m1 : 2 ^ (40 + p) * mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x ≤ mmW w KT (a + b) x (3 * (min (a + b) 8 - min a 8) + d) := by
      unfold mK mmW kdN
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have h := pw_le K y (2 ^ p)
      rw [← hwd] at h
      push_cast at h
      calc _ = (ws KT (a + b) x y (3 * (min (a + b) 8 - min a 8) + d) : ℚ) * (2 ^ p * ((K : ℚ) / 2 ^ 16) ^ y) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    calc _ ≤ 2 ^ (40 + p) * (mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x * U x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hβ x (by omega)) m0) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right m1 (by positivity)
  · calc _ ≤ ∑ x ∈ range (a + b + 1), mmW w KT (a + b) x j * 2 ^ (57 - v) :=
          sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hU x (by rw [mem_range] at hx; omega)).le
      _ ≤ 2 ^ (70 + v) * 2 ^ (57 - v) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (hl j hj).le
      _ = 2 ^ 127 := by rw [← pow_add]; congr 1; omega
      _ < _ := by norm_num

/-- Mean over the signatures outside the group, `7 + v` bits dropped. -/
noncomputable def uM (q v : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (s h x : ℕ) : ℕ :=
  (∑ j ∈ range (h + 1), whN 65536 h j * LL X (q - s - h) (min x 8) (x + j - min x 8)) / 2 ^ (47 + v + 3 * (q - s)) + 1

theorem uM_ge {q v : ℕ} {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) (e : ℕ) {s h x : ℕ} (hs : s + h ≤ q) (hx : x ≤ s) :
    2 ^ e * barK 1 (tabN V e) x h (q - s - h) / 2 ^ (7 + v) ≤ uM q v X s h x := by
  refine le_trans ?_ (div_up _ (by positivity))
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨o, ho⟩ : ∃ o, o = q - s - h := ⟨_, rfl⟩
  rw [← ho]
  have e8 : (2 : ℚ) ^ (47 + v + 3 * (q - s)) = 2 ^ 40 * 2 ^ (7 + v) * (8 ^ h * 8 ^ o) := by
    rw [show 47 + v + 3 * (q - s) = 40 + (7 + v) + 3 * (h + o) by omega, pow_add, pow_add _ 40, pow_mul, ← pow_add 8]; norm_num
  rw [e8]
  unfold barK LL
  push_cast
  simp only [mul_sum, sum_mul]
  refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
  rw [mem_range] at hj hk
  have p := pw_le (393216 + 65536) (h - j) (2 ^ 40)
  have ek : ((393216 + 65536 : ℕ) : ℚ) / 2 ^ 16 = 6 + 1 := by norm_num
  rw [ek] at p
  push_cast at p
  unfold tabN whN
  rw [at3_rep hV (min_le_right x 8) (by omega)]
  push_cast
  have hz : (0 : ℚ) ≤ 2 ^ (7 + v) := by positivity
  generalize (2 : ℚ) ^ (7 + v) = z7 at *
  have hy : (0 : ℚ) ≤ (h.choose j : ℚ) * bw o k * X (min x 8) (x + j - min x 8) k * z7 := by positivity
  have m := mul_le_mul_of_nonneg_left p hy
  refine le_trans (le_of_eq ?_) (m.trans (le_of_eq ?_))
  · rw [show (1099511627776 : ℚ) = 2 ^ 40 by norm_num]; field_simp
  · ring

/-- Entries of one row of the next table. -/
noncomputable def rwM (q p v K T : ℕ) (KT : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) (s h c : ℕ) : ℕ :=
  rootN T (dt (nth [] (cnt q (pws K (q + 1) (2 ^ p)) KT) s) (rl (s + 1) (uM q v X s h)) / (2 ^ 384) ^ (min s 8 - c) % 2 ^ 384)

theorem cellM_ok {q p v K T s h : ℕ} (hs : s + h ≤ q) (KT : List (List (List ℕ))) (X : ℕ → ℕ → ℕ → ℕ) (k : List ℕ → ℕ)
    (hk : cellM (2 ^ (57 - v)) T (2 ^ (47 + v + 3 * (q - s))) (nth [] (wHs q 65536) h) (nth [] (cnt q (pws K (q + 1) (2 ^ p)) KT) s) s (rl (s + h + 1) fun x => rl (s + h - x + 1) fun j =>
        LL X (q - s - h) (min x 8) (x + j - min x 8)) k ≠ 0) :
    cellM (2 ^ (57 - v)) T (2 ^ (47 + v + 3 * (q - s))) (nth [] (wHs q 65536) h) (nth [] (cnt q (pws K (q + 1) (2 ^ p)) KT) s) s (rl (s + h + 1) fun x => rl (s + h - x + 1) fun j =>
        LL X (q - s - h) (min x 8) (x + j - min x 8)) k = k (rl (min s 8 + 1) (rwM q p v K T KT X s h)) ∧ ∀ x ≤ s, uM q v X s h x < 2 ^ (57 - v) := by
  have e : mp (fun l => Nat.succ (Nat.div (dt (nth [] (wHs q 65536) h) l) (2 ^ (47 + v + 3 * (q - s))))) (tk (Nat.succ s) (rl (s + h + 1) fun x =>
      rl (s + h - x + 1) fun j => LL X (q - s - h) (min x 8) (x + j - min x 8))) = rl (s + 1) (uM q v X s h) := by
    rw [tk_rl _ _ _ (by simp only [Nat.succ_eq_add_one]; omega), mp_eq, List.map_map, wHs_nth (by omega)]
    refine rl_congr rfl fun x hx => ?_
    simp only [Nat.succ_eq_add_one] at hx
    have := dt_rl (h + 1) (s + h - x + 1) (whN 65536 h) (fun j => LL X (q - s - h) (min x 8) (x + j - min x 8)) (by omega)
    simp only [Function.comp, this]; rfl
  unfold cellM at hk ⊢
  rw [fn1_eq, e] at hk ⊢
  obtain ⟨h1, -⟩ := cond_ne hk
  rw [cond_tr _ _ h1, fn_eq, n9, roots_eq, List.append_nil]
  exact ⟨rfl, fun x hx => belM_ok h1 _ (List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)⟩

theorem nextM_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {p v K t : ℕ}
    {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) {k : List (List (List ℕ)) → ℕ} (hk : nextM q p v K t (binL q) KT V k ≠ 0) :
    ∃ V', nextM q p v K t (binL q) KT V k = k V' ∧ ∀ e e', e' + t + v = e + 33 + p → NextM (kdN KT) q ((K : ℚ) / 2 ^ 16) (tabN V e) (tabN V' e') := by
  let R : ℕ → ℕ → List ℕ := fun s h => rl (min s 8 + 1) (rwM q p v K (2 ^ t) KT X s h)
  let WW : List (List (List ℕ)) := rl (q + 1) fun s => rl (q - s + 1) fun h => R s h
  let V' := mp (fun c => mp (mp fun r => nth 0 r c) (dp c WW)) (List.range 9)
  have hV' : Rep q V' fun c b h => rwM q p v K (2 ^ t) KT X (c + b) h c := by
    intro c hc hcq
    change nth [] (mp (fun c => mp (mp fun r => nth 0 r c) (dp c WW)) (List.range 9)) c = _
    rw [mp_eq, nth_map [] _ (by omega), mp_eq, dp_rl _ _ _ (by omega), List.map_map]
    refine rl_congr (by omega) fun b hb => ?_
    refine (mp_eq _ _).trans ?_
    rw [List.map_map]
    refine rl_congr (by omega) fun h _ => ?_
    exact nth_map 0 _ (by omega)
  unfold nextM at hk ⊢
  simp only [fn_eq, fn1_eq, fn2_eq, fn3_eq] at hk ⊢
  obtain ⟨hv, hk⟩ := cond_ne hk
  rw [cond_tr _ _ hv]
  obtain ⟨hl, hk⟩ := cond_ne hk
  rw [cond_tr _ _ hl]
  have hv' : v ≤ 57 := Nat.le_of_ble_eq_true hv
  obtain ⟨e1, hU⟩ := mapF_ne _ (fun s => rl (q - s + 1) fun h => R s h) (fun s => ∀ h ≤ q - s, ∀ x ≤ s, uM q v X s h x < 2 ^ (57 - v)) _ (fun s hs k3 hk3 => by
    obtain ⟨e2, h2⟩ := mapF_ne _ (R s) (fun h => ∀ x ≤ s, uM q v X s h x < 2 ^ (57 - v)) _ (fun h hh k4 hk4 => by
      have hs' := List.mem_range.mp hs
      have hh' := List.mem_range.mp hh
      simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hs' hh' hk4 ⊢
      rw [mp_eq, nth_map [] _ (by omega), lay_nth (by omega) hV, ext_eq, show q - (q - s - h) = s + h by omega] at hk4 ⊢
      exact cellM_ok (by omega) KT X _ hk4) k3 hk3
    exact ⟨e2, fun h hh => h2 h (List.mem_range.mpr (Nat.lt_succ_of_le hh))⟩) _ hk
  refine ⟨V', e1, fun e e' he a b h hs => ⟨tabN_nn _ _ _ _ _, ?_⟩⟩
  have e3 : tabN V' e' a b h = ((at3 V' (min a 8) (a + b - min a 8) h : ℕ) : ℚ) / 2 ^ e' := rfl
  rw [e3, at3_rep hV' (min_le_right a 8) (by omega), show min a 8 + (a + b - min a 8) = a + b by omega]
  have U57 := hU (a + b) (List.mem_range.mpr (by simp only [Nat.succ_eq_add_one]; omega)) h (by omega)
  unfold rwM
  set N := dt (nth [] (cnt q (pws K (q + 1) (2 ^ p)) KT) (a + b)) (rl (a + b + 1) (uM q v X (a + b) h)) with hN
  have A : ∀ d < 3, alM (kdN KT) ((K : ℚ) / 2 ^ 16) (tabN V e) q d a b h * 2 ^ e' ≤
      (N / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + d) % 2 ^ 128 / 2 ^ t + 1 : ℕ) := fun d hd => by
    refine le_trans ?_ (div_up _ (by positivity))
    have g := dtM_ge hQ hq hK hv' hl (by omega) hd U57 (β := fun x => 2 ^ e * barK 1 (tabN V e) x h (q - (a + b) - h) / 2 ^ (7 + v))
      fun x hx => uM_ge hV e (by omega) hx
    rw [← hN] at g
    push_cast [slot] at g ⊢
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) g
    unfold alM
    rw [mul_assoc, ← pow_add, sum_mul, mul_sum, ← Nat.sub_sub q a b]
    refine sum_congr rfl fun x _ => ?_
    have two : (2 : ℚ) ^ (e' + t) * 2 ^ (7 + v) = 2 ^ (40 + p) * 2 ^ e := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [mul_div_assoc', mul_div_assoc', eq_div_iff (by positivity)]
    linear_combination (mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x * barK 1 (tabN V e) x h (q - a - b - h)) * two
  have A0 := A 0 (by omega); have A1 := A 1 (by omega); have A2 := A 2 (by omega)
  have al0 : ∀ d, 0 ≤ alM (kdN KT) ((K : ℚ) / 2 ^ 16) (tabN V e) q d a b h := fun d => by
    unfold alM mK barK tabN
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
  have pe' : (0 : ℚ) < 2 ^ e' := by positivity
  rw [div_pow, le_div_iff₀ (by positivity)]
  have q0 := pow_le_pow_left₀ (mul_nonneg (al0 0) pe'.le) A0 2
  have q1 := pow_le_pow_left₀ (mul_nonneg (al0 1) pe'.le) A1 2
  have q2 := pow_le_pow_left₀ (mul_nonneg (al0 2) pe'.le) A2 2
  rw [mul_pow] at q0 q1 q2
  generalize ((2 : ℚ) ^ e') ^ 2 = w at *
  linarith

theorem fitG_ok {q w be ga : ℕ} {g : List ℕ} {V : List (List (List ℕ))} (h : fitG q w be ga g V = true) {e gg : ℕ} (he : e + w = gg + 80) {a b x : ℕ}
    (hs : a + b + x ≤ q) : tabN V e a b x ≤ (nth 0 g a : ℕ) / 2 ^ gg * ((be : ℚ) / 2 ^ 16) ^ b * ((ga : ℚ) / 2 ^ 16) ^ x := by
  unfold fitG at h
  simp only [fn_eq, fn1_eq] at h
  have h1 := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h a (List.mem_range.mpr (Nat.lt_succ_of_le (by omega)))) b
    (List.mem_range.mpr (Nat.lt_succ_of_le (show b ≤ q - a by omega)))) x (List.mem_range.mpr (Nat.lt_succ_of_le (show x ≤ q - a - b by omega))))
  rw [c8_eq] at h1
  have h2 : ((at3 V (min a 8) (a + b - min a 8) x : ℕ) : ℚ) * 2 ^ w ≤ ((nth 0 g a : ℕ) : ℚ) * (nth 0 (plo q be) b : ℕ) * (nth 0 (plo q ga) x : ℕ) := by exact_mod_cast h1
  have p1 := plo_le (K := be) (show b ≤ q by omega)
  have p2 := plo_le (K := ga) (show x ≤ q by omega)
  have p := mul_le_mul (mul_le_mul_of_nonneg_left p1 (show (0 : ℚ) ≤ ((nth 0 g a : ℕ) : ℚ) by positivity)) p2 (by positivity) (by positivity)
  have h3 := h2.trans p
  unfold tabN
  generalize ((at3 V (min a 8) (a + b - min a 8) x : ℕ) : ℚ) = Z at *
  generalize ((be : ℚ) / 2 ^ 16) ^ b = B at *
  generalize ((ga : ℚ) / 2 ^ 16) ^ x = G at *
  generalize ((nth 0 g a : ℕ) : ℚ) = F at *
  have two : (2 : ℚ) ^ e * 2 ^ w = 2 ^ gg * (2 ^ 40 * 2 ^ 40) := by rw [← pow_add, ← pow_add, ← pow_add, he]
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have pp : (0 : ℚ) < 2 ^ w := by positivity
  refine le_of_mul_le_mul_right ?_ pp
  calc _ = Z * 2 ^ w * 2 ^ gg := by ring
    _ ≤ F * (2 ^ 40 * B) * (2 ^ 40 * G) * 2 ^ gg := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = F * B * G * (2 ^ gg * (2 ^ 40 * 2 ^ 40)) := by ring
    _ = _ := by rw [← two]; ring

/-! ### Tables -/
theorem cloC_ok {q K : ℕ} {V : List (List (List ℕ))} (h : cloC q K V = true) (hm : monC q V = true) (hK : 65536 ≤ K) (e : ℕ) :
    YClo q ((K : ℚ) / 2 ^ 16) (tabN V e) := by
  refine { monC_ok hm e with k1 := ?_, clo := fun a b x hq => ?_ }
  · rw [le_div_iff₀ (by positivity)]
    have : (65536 : ℚ) ≤ K := by exact_mod_cast hK
    linarith
  · have h1 := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h (min a 8) (List.mem_range.mpr (by omega))) (a + b - min a 8)
      (List.mem_range.mpr (show _ < q - min a 8 by omega))) x (List.mem_range.mpr (show _ < q - min a 8 - (a + b - min a 8) by omega)))
    have h2 : ((at3 V (min a 8) (a + b - min a 8 + 1) x : ℕ) : ℚ) * 65536 ≤ K * (at3 V (min a 8) (a + b - min a 8) x : ℕ) := by exact_mod_cast h1
    unfold tabN
    rw [show a + (b + 1) - min a 8 = a + b - min a 8 + 1 by omega, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

theorem domC_ok {q : ℕ} {Y V : List (List (List ℕ))} (h : domC q Y V = true) (e : ℕ) {a b x : ℕ} (hq : a + b + x ≤ q) : tabN Y e a b x ≤ tabN V e a b x := by
  have h1 := Nat.le_of_ble_eq_true (allL_ok (allL_ok (allL_ok h (min a 8) (List.mem_range.mpr (by omega))) (a + b - min a 8)
    (List.mem_range.mpr (show _ < q - min a 8 + 1 by omega))) x (List.mem_range.mpr (show _ < q - min a 8 - (a + b - min a 8) + 1 by omega)))
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)

/-- **The kernel program of step M1 is sound**, for loads up to 28. Open: the law of the local literal `KT` and the two bounds after the round
(`Y Y'` from step D0, `m2E` from step M2). The result is the bound M1 that step D0 uses. -/
theorem m1R_sound {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (law : KDOK q (kdQ KT))
    {E : List (List ℕ)} {Y Yc : List (List (List ℕ))} {f g : FamL} {p v K t w ga tE t1 u e2 e1 eE eY eN gf gg : ℕ}
    (cS : shpC q Yc = true) (cM : monC q Yc = true) (cC : cloC q K Yc = true) (cY : domC q Y Yc = true) (cP : prdC q g = true) (cK : cstC K e2 e1 ga f g = true)
    (rS : m1S q tE t1 u KT E f = true) (rD : m1D q p v K t w ga KT Yc g ≠ 0)
    (su : 2 * gf + 40 + t1 + tE = 148 + eE + u) (sN : eN + t + v = eY + 33 + p) (sw : eN + w = gg + 80)
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => tabQ Y eY a b h * tabQ Y eY a' b' h') (m : M2OK Φ (m2E E eE e2 e1)) :
    M1OK q (pairRound Φ) (m1B [famQ f gf, famQ g gg]) := by
  unfold m1D at rD
  simp only [fn3_eq, fn2_eq] at rD
  obtain ⟨V, e, hN⟩ := nextM_ok hQ hq hK (shp_rep cS) rD
  rw [e] at rD
  obtain ⟨hG, -⟩ := cond_ne rD
  obtain ⟨k1, cK⟩ := cond_tt cK
  obtain ⟨k2, cK⟩ := cond_tt cK
  obtain ⟨k3, cK⟩ := cond_tt cK
  obtain ⟨k4, k5⟩ := cond_tt cK
  have k2' : ((458752 : ℕ) + e2 : ℚ) ≤ 8 * f.e1 := by exact_mod_cast Nat.le_of_ble_eq_true k2
  have k3' : ((458752 : ℕ) + e1 : ℚ) ≤ 8 * f.e0 := by exact_mod_cast Nat.le_of_ble_eq_true k3
  have k4' : (ga * ga : ℚ) ≤ 65536 * g.e1 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have k5' : (65536 : ℚ) ≤ g.e0 := by exact_mod_cast Nat.le_of_ble_eq_true k5
  push_cast at k2' k3'
  rw [famQ_eq, famQ_eq]
  have fS : FitS q (k1N KT) (fun x y => ((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20)) ((e2 : ℚ) / 2 ^ 16) ((e1 : ℚ) / 2 ^ 16) (famN f gf) := by
    refine ⟨fun a b a' b' hs => m1S_ok hQ hq hK rS su hs, ?_, ?_⟩
    · change _ ≤ (f.e1 : ℚ) / 2 ^ 16; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    · change _ ≤ (f.e0 : ℚ) / 2 ^ 16; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have fD : FitD q (tabN V eN) (gN g gg) ((ga : ℚ) / 2 ^ 16) (famN g gg) := by
    refine ⟨fun a b x hs => fitG_ok hG sw hs, fun a a' hs => ?_, fun a => ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := Nat.le_of_ble_eq_true (allL_ok (allL_ok cP a (List.mem_range.mpr (Nat.lt_succ_of_le (by omega)))) a'
        (List.mem_range.mpr (Nat.lt_succ_of_le (show a' ≤ q - a by omega))))
      have h2 : ((nth 0 g.g a : ℕ) : ℚ) * (nth 0 g.g a' : ℕ) ≤ (nth 0 (nth [] g.E a) a' : ℕ) := by exact_mod_cast h1
      change _ ≤ ((nth 0 (nth [] g.E a) a' : ℕ) : ℚ) / 2 ^ (2 * gg)
      unfold gN
      rw [div_mul_div_comm, ← pow_add, ← two_mul]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    · unfold gN; positivity
    · change 0 ≤ (g.be : ℚ) / 2 ^ 16; positivity
    · positivity
    · change _ ≤ (g.e1 : ℚ) / 2 ^ 16; rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    · change _ ≤ (g.e0 : ℚ) / 2 ^ 16; rw [le_div_iff₀ (by norm_num)]; linarith
  have d' : D0OK q Φ fun a b h a' b' h' _ => tabN Yc eY a b h * tabN Yc eY a' b' h' := fun p t t' ht => by
    have lq : ∀ t, sA p t + sB p t + sH p t ≤ q := fun t => by rw [← card_L, ← hI]; exact card_le_univ _
    exact (d p t t' ht).trans (mul_le_mul (domC_ok cY eY (lq t)) (domC_ok cY eY (lq t')) (tabN_nn _ _ _ _ _) (tabN_nn _ _ _ _ _))
  have yc := cloC_ok cC cM (Nat.le_of_ble_eq_true k1) eY
  have n1 := hN eY eN sN
  have l1 : K1OK q (k1N KT) := k1_of_kd law
  have l2 : KDOK q (kdN KT) := law
  have E00 : ∀ x y, x + y ≤ q → 0 ≤ (fun x y => ((nth 0 (nth [] E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (eE + 20)) x y := fun x y _ => by positivity
  exact m1_step hI l1 l2 (k1N_nn KT) yc n1 E00 (by positivity) (by positivity) fS fD d' m
end P512S
