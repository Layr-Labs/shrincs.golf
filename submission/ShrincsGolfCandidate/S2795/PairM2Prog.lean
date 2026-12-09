import ShrincsGolfCandidate.S2795.PairM2Step
import ShrincsGolfCandidate.S2795.PairD0Sound
import ShrincsGolfCandidate.S2795.PairProgB
/-! Soundness of the kernel program `m2R` of step M2: slots, sizes, the folded sum over the two hit numbers. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum pack_add)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

/-! ### Position of a pair of owner loads `a ≤ b ≤ 8`, `a + b ≤ s`: lexicographic, highest first -/
/-- Number of partners `j` with `i ≤ j ≤ 8`, `i + j ≤ s`. -/
def cntP (s i : ℕ) : ℕ := min 8 (s - i) + 1 - i
/-- Pairs whose first load is one of the `k` highest. -/
def topP (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => topP s k + cntP s (8 - k)
def ppos (s a b : ℕ) : ℕ := topP s (8 - a) + (min 8 (s - a) - b)
/-- Slot of two owner loads; loads above 8 count as 8. -/
def pos2 (s a a' : ℕ) : ℕ := ppos s (min (min a 8) (min a' 8)) (max (min a 8) (min a' 8))

theorem topP_mono (s : ℕ) : Monotone (topP s) := monotone_nat_of_le_succ fun k => Nat.le_add_right _ _
theorem pos2_lt {s a a' : ℕ} (h : a + a' ≤ s) : pos2 s a a' < topP s 9 := by
  unfold pos2 ppos
  set i := min (min a 8) (min a' 8) with hi
  set j := max (min a 8) (min a' 8) with hj
  have e : topP s (8 - i + 1) = topP s (8 - i) + cntP s i := by
    have : 8 - (8 - i) = i := by omega
    rw [topP, this]
  have m : topP s (8 - i + 1) ≤ topP s 9 := topP_mono s (by omega)
  have : min 8 (s - i) - j < cntP s i := by unfold cntP; omega
  omega

/-! ### Literals -/
/-- The joint table stored in `TJ`, 192-bit slots, scale `2 ^ 40`. -/
noncomputable def tjQ (TJ : List (List ℕ)) (a a' c x : ℕ) : ℚ := (slot 192 (nth 0 (nth [] TJ (a + a' + c)) x) (pos2 (a + a' + c) a a') : ℕ) / 2 ^ 40
/-- The literal `SQ[s][x][u - x]` holds the sum of the two roots for `(x, u)` and `(u, x)` (one root if `x = u`), scale `2 ^ 40`. -/
def SQOK (q : ℕ) (KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (SQ : List (List (List ℕ))) : Prop := ∃ w, RootOK q KS w ∧
  ∀ a a' c x u, a + a' + c ≤ q → x ≤ u → x + u ≤ a + a' + c → w a a' c x u + (if x < u then w a a' c u x else 0) ≤
    (slot 192 (at3 SQ (a + a' + c) x (u - x)) (pos2 (a + a' + c) a a') : ℕ) / 2 ^ 40

/-- The `n` slots are below `L` and nothing is above them. -/
noncomputable def slotG (L n : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun N => Nat.beq N 0)
  (fun _ ih N => cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 192))) L) (fn (Nat.div N (Nat.pow 2 192)) ih) false) n
theorem slotG_ok {L : ℕ} (hL : 0 < L) : ∀ (n N : ℕ), slotG L n N = true → N = pack 192 n (slot 192 N) ∧ ∀ i, slot 192 N i < L := by
  have : ∀ (n N : ℕ), slotG L n N = true → N < (2 ^ 192) ^ n ∧ ∀ i, slot 192 N i < L := fun n => by
    induction n with
    | zero =>
      intro N h
      have : N = 0 := Nat.eq_of_beq_eq_true h
      subst this; exact ⟨by simp, fun i => by simpa [slot] using hL⟩
    | succ n ih =>
      intro N h
      have e : slotG L (n + 1) N = cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 192))) L) (fn (Nat.div N (Nat.pow 2 192)) (slotG L n)) false := rfl
      rw [e, fn_eq] at h
      obtain ⟨h1, h2⟩ := cond_tt h
      obtain ⟨h3, h4⟩ := ih _ h2
      refine ⟨by rw [pow_succ]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp h3, fun i => ?_⟩
      cases i with
      | zero => rw [slot_zero]; exact Nat.le_of_ble_eq_true h1
      | succ i => rw [slot_succ]; exact h4 i
  intro n N h
  exact ⟨(pack_slot _ _ (this n N h).1).symm, (this n N h).2⟩

/-- Static check of the local literals: shapes, all slots below `2 ^ 42`. -/
noncomputable def SQchk (q : ℕ) (TJ : List (List ℕ)) (SQ : List (List (List ℕ))) : Bool := allL (fun s => fn (topP s 9) fun n =>
  cond (Nat.beq (len (nth [] TJ s)) (Nat.succ s)) (cond (allL (slotG (Nat.pow 2 42) n) (nth [] TJ s)) (cond (Nat.beq (len (nth [] SQ s)) (Nat.succ s))
    (allL (fun x => cond (Nat.beq (len (nth [] (nth [] SQ s) x)) (Nat.sub (Nat.sub (Nat.succ s) x) x))
      (allL (slotG (Nat.pow 2 42) n) (nth [] (nth [] SQ s) x)) false) (List.range (Nat.succ s))) false) false) false) (List.range (Nat.succ q))

theorem sqchk_ok {Q : ℕ} {TJ : List (List ℕ)} {SQ : List (List (List ℕ))} (h : SQchk Q TJ SQ = true) {s : ℕ} (hs : s ≤ Q) :
    nth [] TJ s = rl (s + 1) (nth 0 (nth [] TJ s)) ∧ nth [] SQ s = rl (s + 1) (fun x => rl (s + 1 - x - x) (at3 SQ s x)) ∧
    (∀ x ≤ s, nth 0 (nth [] TJ s) x = pack 192 (topP s 9) (slot 192 (nth 0 (nth [] TJ s) x)) ∧ ∀ i, slot 192 (nth 0 (nth [] TJ s) x) i < 2 ^ 42) ∧
    ∀ x ≤ s, ∀ j < s + 1 - x - x, at3 SQ s x j = pack 192 (topP s 9) (slot 192 (at3 SQ s x j)) ∧ ∀ i, slot 192 (at3 SQ s x j) i < 2 ^ 42 := by
  have h0 := allL_ok h s (List.mem_range.mpr (by omega))
  simp only [fn_eq] at h0
  obtain ⟨h1, h0⟩ := cond_tt h0
  obtain ⟨h2, h0⟩ := cond_tt h0
  obtain ⟨h3, h4⟩ := cond_tt h0
  have l1 : (nth [] TJ s).length = s + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h1
  have l2 : (nth [] SQ s).length = s + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h3
  have l3 : ∀ x ≤ s, (nth [] (nth [] SQ s) x).length = s + 1 - x - x ∧ allL (slotG (2 ^ 42) (topP s 9)) (nth [] (nth [] SQ s) x) = true := fun x hx => by
    obtain ⟨h5, h6⟩ := cond_tt (allL_ok h4 x (List.mem_range.mpr (by omega)))
    exact ⟨by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h5, h6⟩
  refine ⟨(list_rl 0 _).trans (rl_congr l1 fun _ _ => rfl), (list_rl [] _).trans (rl_congr l2 fun x hx => ?_), fun x hx => ?_, fun x hx j hj => ?_⟩
  · exact (list_rl 0 _).trans (rl_congr (l3 x (by omega)).1 fun _ _ => rfl)
  · exact slotG_ok (by norm_num) _ _ (allL_ok h2 _ (nth_mem 0 (by omega)))
  · exact slotG_ok (by norm_num) _ _ (allL_ok (l3 x hx).2 _ (nth_mem 0 (by rw [(l3 x hx).1]; exact hj)))

/-! ### Means -/
/-- Entry of `ubar`. -/
noncomputable def vv (q : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (s h x : ℕ) : ℕ :=
  (∑ j ∈ range (h + 1), whN 65536 h j * LL X (q - s - h) (min x 8) (x + j - min x 8)) / 2 ^ (40 + 3 * (q - s)) + 1

theorem vv_ge {q : ℕ} {V : List (List (List ℕ))} {X : ℕ → ℕ → ℕ → ℕ} (hV : Rep q V X) (e : ℕ) {s h x : ℕ} (hs : s + h ≤ q) (hx : x ≤ s) :
    2 ^ e * barK 1 (tabN V e) x h (q - s - h) ≤ vv q X s h x := by
  refine le_trans ?_ (div_up _ (by positivity))
  push_cast
  rw [le_div_iff₀ (by positivity)]
  obtain ⟨o, ho⟩ : ∃ o, o = q - s - h := ⟨_, rfl⟩
  rw [← ho]
  have e8 : (2 : ℚ) ^ (40 + 3 * (q - s)) = 2 ^ 40 * (8 ^ h * 8 ^ o) := by
    rw [show q - s = h + o by omega, pow_add, pow_mul, ← pow_add]; norm_num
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
  have hy : (0 : ℚ) ≤ (h.choose j : ℚ) * bw o k * X (min x 8) (x + j - min x 8) k := by positivity
  have m := mul_le_mul_of_nonneg_left p hy
  refine le_trans (le_of_eq ?_) (m.trans (le_of_eq ?_))
  · rw [show (1099511627776 : ℚ) = 2 ^ 40 by norm_num]; field_simp
  · ring

theorem pw_hi : ∀ i p : ℕ, 1 ≤ p → pw 458752 p i ≤ p * 8 ^ i
  | 0, p, _ => by simp [pw]
  | i + 1, p, h => by
    have e : p * 458752 / 65536 = p * 7 := by omega
    have := pw_hi i (p * 458752 / 65536 + 1) (by omega)
    refine (show pw 458752 p (i + 1) ≤ _ from this).trans ?_
    rw [pow_succ, e]
    calc (p * 7 + 1) * 8 ^ i ≤ (p * 8) * 8 ^ i := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem vv_lt {q : ℕ} (hq : q ≤ 28) {X : ℕ → ℕ → ℕ → ℕ} (hX : ∀ c b h, c ≤ 8 → c + b + h ≤ q → X c b h < 2 ^ 64) {s h x : ℕ} (hs : s + h ≤ q) (hx : x ≤ s) :
    vv q X s h x ≤ 2 ^ 70 := by
  obtain ⟨o, ho⟩ : ∃ o, o = q - s - h := ⟨_, rfl⟩
  have b1 : ∀ j ∈ range (h + 1), whN 65536 h j * LL X (q - s - h) (min x 8) (x + j - min x 8) ≤ 2 ^ 104 * 8 ^ o * (8 ^ (h - j) * h.choose j) := fun j hj => by
    rw [mem_range] at hj
    have l1 : LL X (q - s - h) (min x 8) (x + j - min x 8) ≤ 8 ^ o * 2 ^ 64 := by
      rw [← ho, ← sum_bw o, sum_mul]
      refine sum_le_sum fun k hk => Nat.mul_le_mul_left _ (hX _ _ _ (min_le_right _ _) ?_).le
      rw [mem_range] at hk; omega
    have l2 : whN 65536 h j ≤ h.choose j * (2 ^ 40 * 8 ^ (h - j)) := Nat.mul_le_mul_left _ (pw_hi _ _ (by norm_num))
    refine (Nat.mul_le_mul l2 l1).trans_eq ?_
    rw [show (2 : ℕ) ^ 104 = 2 ^ 40 * 2 ^ 64 by norm_num]; ring
  have b2 : ∑ j ∈ range (h + 1), 8 ^ (h - j) * h.choose j = 9 ^ h := by
    have := add_pow 1 8 h
    simp only [one_pow, one_mul] at this
    exact this.symm
  have b3 : 9 ^ h ≤ 2 ^ 5 * 8 ^ h := by
    have : h ≤ 28 := by omega
    interval_cases h <;> norm_num
  have b4 : (2 : ℕ) ^ (40 + 3 * (q - s)) = 2 ^ 40 * (8 ^ h * 8 ^ o) := by
    rw [show q - s = h + o by omega, pow_add, pow_mul, ← pow_add]; norm_num
  have b5 := sum_le_sum b1
  rw [← mul_sum, b2] at b5
  have : (∑ j ∈ range (h + 1), whN 65536 h j * LL X (q - s - h) (min x 8) (x + j - min x 8)) / 2 ^ (40 + 3 * (q - s)) ≤ 2 ^ 69 := by
    rw [b4]
    refine Nat.div_le_of_le_mul (b5.trans ((Nat.mul_le_mul_left _ b3).trans_eq ?_))
    rw [show (2 : ℕ) ^ 104 = 2 ^ 40 * 2 ^ 64 by norm_num, show (2 : ℕ) ^ 69 = 2 ^ 5 * 2 ^ 64 by norm_num]; ring
  unfold vv; omega

/-! ### The folded sum -/
theorem fold_sum (s : ℕ) (w : ℕ → ℕ → ℚ) (U : ℕ → ℚ) : ∑ x ∈ range (s + 1), ∑ u ∈ range (s - x + 1), w x u * (U x * U u) =
    ∑ x ∈ range (s + 1), ∑ j ∈ range (s + 1 - x - x), (w x (x + j) + if x < x + j then w (x + j) x else 0) * (U x * U (x + j)) := by
  have sq : ∀ f : ℕ → ℕ → ℚ, ∑ x ∈ range (s + 1), ∑ u ∈ range (s - x + 1), f x u = ∑ x ∈ range (s + 1), ∑ u ∈ range (s + 1), if x + u ≤ s then f x u else 0 :=
    fun f => sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext u; simp only [mem_range, mem_filter]; omega
  have up : ∀ f : ℕ → ℕ → ℚ, ∑ x ∈ range (s + 1), ∑ j ∈ range (s + 1 - x - x), f x (x + j) = ∑ x ∈ range (s + 1), ∑ u ∈ range (s + 1), if x + u ≤ s ∧ x ≤ u then f x u else 0 :=
    fun f => sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      rw [← sum_Ico_eq_sum_range (f x) x (s + 1 - x), ← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext u; simp only [mem_range, mem_filter, mem_Ico]; omega
  rw [sq, up fun x u => (w x u + if x < u then w u x else 0) * (U x * U u)]
  have e1 : ∀ x u, (if x + u ≤ s then w x u * (U x * U u) else 0) =
      (if x + u ≤ s ∧ x ≤ u then w x u * (U x * U u) else 0) + if u + x ≤ s ∧ u < x then w x u * (U u * U x) else 0 := fun x u => by
    by_cases h : x + u ≤ s
    · by_cases h2 : x ≤ u
      · simp [h, h2, show ¬ u < x by omega]
      · simp [h, h2, show u < x by omega, show u + x ≤ s by omega, mul_comm (U u)]
    · simp [h, show ¬ u + x ≤ s by omega]
  simp_rw [e1, sum_add_distrib]
  rw [sum_comm (f := fun x u => if u + x ≤ s ∧ u < x then w x u * (U u * U x) else 0), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : x + u ≤ s
  · rcases lt_trichotomy x u with h2 | h2 | h2
    · simp [h, h2, h2.le]; ring
    · simp [h2]
    · simp [show ¬ x ≤ u by omega, show ¬ x < u by omega]
  · simp [h]

theorem dt2_rl : ∀ (m : ℕ) (L : ℕ → ℕ) (S : ℕ → ℕ → ℕ) (U : ℕ → ℕ), (∀ x < m, L x ≤ m - x) →
    dt2 (rl m fun x => rl (L x) (S x)) (rl m U) = ∑ x ∈ range m, (∑ j ∈ range (L x), S x j * U (x + j)) * U x
  | 0, _, _, _, _ => rfl
  | m + 1, L, S, U, h => by
    have ih := dt2_rl m (fun x => L (x + 1)) (fun x => S (x + 1)) (fun x => U (x + 1)) fun x hx => by have := h (x + 1) (by omega); omega
    have d := dt_rl (L 0) (m + 1) (S 0) U (h 0 (by omega))
    rw [sum_range_succ', rl_succ m fun x => rl (L x) (S x), rl_succ m U]
    change dt (rl (L 0) (S 0)) (U 0 :: rl m fun i => U (i + 1)) * U 0 + dt2 (rl m fun x => rl (L (x + 1)) (S (x + 1))) (rl m fun i => U (i + 1)) = _
    rw [ih, ← rl_succ, d, add_comm]
    simp only [Nat.zero_add]
    congr 1
    exact sum_congr rfl fun x _ => by congr 1; exact sum_congr rfl fun j _ => by rw [show x + j + 1 = x + 1 + j by omega]

theorem sleq_ok : ∀ (n A B : ℕ), sleq n A B = true → ∀ i < n, slot 192 A i ≤ slot 192 B i
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n + 1, A, B, h, i, hi => by
    have e : sleq (n + 1) A B = cond (Nat.ble (Nat.mod A (Nat.pow 2 192)) (Nat.mod B (Nat.pow 2 192)))
      (fn (Nat.div A (Nat.pow 2 192)) fun A => fn (Nat.div B (Nat.pow 2 192)) fun B => sleq n A B) false := rfl
    rw [e] at h
    simp only [fn_eq] at h
    obtain ⟨h1, h2⟩ := cond_tt h
    cases i with
    | zero => rw [slot_zero, slot_zero]; exact Nat.le_of_ble_eq_true h1
    | succ i => rw [slot_succ, slot_succ]; exact sleq_ok n _ _ h2 i (by omega)
end P512S
