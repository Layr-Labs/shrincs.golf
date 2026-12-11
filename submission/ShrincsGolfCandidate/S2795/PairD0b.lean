import ShrincsGolfCandidate.S2795.PairD0a
/-! The local table: slots, sums over the hits. -/
set_option exponentiation.threshold 4000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq sum_range_map)
open Finset

theorem slot_zero (W a : ℕ) : slot W a 0 = a % 2 ^ W := by simp [slot]
theorem slot_succ (W a i : ℕ) : slot W a (i + 1) = slot W (a / 2 ^ W) i := by unfold slot; rw [pow_succ', Nat.div_div_eq_div_mul]

theorem slotC_ok : ∀ (n N : ℕ), slotC n N = true → N < (2 ^ 128) ^ n ∧ ∀ i, slot 128 N i < 2 ^ 41
  | 0, N, h => by
    have : N = 0 := Nat.eq_of_beq_eq_true h
    subst this; exact ⟨by simp, fun i => by simp [slot]⟩
  | n + 1, N, h => by
    have e : slotC (n + 1) N = cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 128))) (Nat.pow 2 41)) (fn (Nat.div N (Nat.pow 2 128)) (slotC n)) false := rfl
    rw [e, fn_eq] at h
    obtain ⟨h1, h2⟩ := cond_tt h
    obtain ⟨h3, h4⟩ := slotC_ok n _ h2
    refine ⟨by rw [pow_succ]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp h3, fun i => ?_⟩
    cases i with
    | zero => rw [slot_zero]; exact Nat.le_of_ble_eq_true h1
    | succ i => rw [slot_succ]; exact h4 i

theorem lowS_ok : ∀ (n N : ℕ), lowS n N = true → ∀ i < n, slot 128 N i < 2 ^ 70
  | 0, N, h, i, hi => absurd hi (by omega)
  | n + 1, N, h, i, hi => by
    have e : lowS (n + 1) N = cond (Nat.ble (Nat.succ (Nat.mod N (Nat.pow 2 128))) (Nat.pow 2 70)) (fn (Nat.div N (Nat.pow 2 128)) (lowS n)) false := rfl
    rw [e, fn_eq] at h
    obtain ⟨h1, h2⟩ := cond_tt h
    cases i with
    | zero => rw [slot_zero]; exact Nat.le_of_ble_eq_true h1
    | succ i => rw [slot_succ]; exact lowS_ok n _ h2 i (by omega)

theorem sumL_eq : ∀ l : List ℕ, sumL l = l.sum
  | [] => rfl
  | a :: l => by rw [List.sum_cons, ← sumL_eq l]; rfl

/-- Number of slots at group load `s`. -/
def nS (s : ℕ) : ℕ := 3 * (min s 8 + 1)
theorem nS_eq (s : ℕ) : nS s = 3 * (min s 8 + 1) := rfl
/-- Slots of `KT`. -/
noncomputable def ws (KT : List (List (List ℕ))) (s x y i : ℕ) : ℕ := slot 128 (at3 KT s x y) i

theorem kt_ok {Q q : ℕ} (hQ : q ≤ Q) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) :
    tk (q + 1) KT = rl (q + 1) (nth [] KT) ∧ ∀ s ≤ q, nth [] KT s = (rl (s + 1) fun x => rl (s - x + 1) (at3 KT s x)) ∧
      ∀ x ≤ s, ∀ y ≤ s - x, at3 KT s x y = pack 128 (nS s) (ws KT s x y) ∧ ∀ i, ws KT s x y i < 2 ^ 41 := by
  obtain ⟨h1, h2⟩ := cond_tt hK
  have l1 : KT.length = Q + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h1
  refine ⟨?_, fun s hs => ?_⟩
  · rw [list_rl [] KT, l1, tk_rl _ _ _ (by omega)]
    exact rl_congr rfl fun i hi => (nth_map [] _ (by omega)).symm
  · obtain ⟨h3, h4⟩ := cond_tt (allL_ok h2 s (List.mem_range.mpr (by omega)))
    have l2 : (nth [] KT s).length = s + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h3
    have hx : ∀ x ≤ s, (nth [] (nth [] KT s) x).length = s - x + 1 ∧ ∀ y ≤ s - x, slotC (nS s) (at3 KT s x y) = true := fun x hx => by
      obtain ⟨h5, h6⟩ := cond_tt (allL_ok h4 x (List.mem_range.mpr (by omega)))
      have l3 : (nth [] (nth [] KT s) x).length = s - x + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h5
      refine ⟨l3, fun y hy => ?_⟩
      have := allL_ok h6 (at3 KT s x y) (nth_mem 0 (by rw [l3]; omega))
      rw [cond_ble] at this
      have e : (if s ≤ 7 then Nat.mul 3 (Nat.succ s) else 27) = nS s := by
        change (if s ≤ 7 then 3 * (s + 1) else 27) = _
        rw [nS_eq]; split_ifs <;> omega
      rwa [e] at this
    refine ⟨?_, fun x hx' y hy => ?_⟩
    · refine (list_rl [] (nth [] KT s)).trans (rl_congr l2 fun x hx' => ?_)
      exact (list_rl 0 _).trans (rl_congr (hx x (by omega)).1 fun y _ => rfl)
    · obtain ⟨a, b⟩ := slotC_ok _ _ ((hx x hx').2 y hy)
      exact ⟨(pack_slot _ _ a).symm, b⟩

/-- Slots of the local table with weight `K / 2 ^ 16` per hit at the other leaf. -/
noncomputable def mm (K : ℕ) (KT : List (List (List ℕ))) (s x i : ℕ) : ℕ := ∑ y ∈ range (s - x + 1), ws KT s x y i * pw K (2 ^ 24) y

theorem cntr_nth {Q q : ℕ} (hQ : q ≤ Q) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (K : ℕ) :
    cntr q K KT = rl (q + 1) fun s => rl (s + 1) fun x => pack 128 (nS s) (mm K KT s x) := by
  obtain ⟨h1, h2⟩ := kt_ok hQ hK
  change mp (fun R => mp (fun r => dt r (pws K (q + 1) (2 ^ 24))) R) (tk (q + 1) KT) = _
  rw [h1, mp_eq, List.map_map, pws_eq]
  refine rl_congr rfl fun s hs => ?_
  obtain ⟨h3, h4⟩ := h2 s (by omega)
  refine (mp_eq _ _).trans ?_
  rw [h3, List.map_map]
  refine rl_congr rfl fun x hx => ?_
  refine (dt_rl _ _ _ _ (by omega)).trans ?_
  unfold mm
  rw [← pack_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  rw [(h4 x (by omega) y (by omega)).1, pack_mul]

theorem lowR_ok {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {K : ℕ}
    (h : lowR q K (cntr q K KT) = true) : ∀ s ≤ q, ∀ i < nS s, ∑ x ∈ range (s + 1), mm K KT s x i < 2 ^ 70 := by
  obtain ⟨h1, h2⟩ := cond_tt h
  intro s hs i hi
  have hp : ∀ y ≤ q, pw K (2 ^ 24) y < 2 ^ 57 := fun y hy => by
    refine small_ok h1 _ ?_
    change _ ∈ pws K (q + 1) (2 ^ 24)
    rw [pws_eq]; exact List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), rfl⟩
  have hb : ∀ x ≤ s, ∀ i, mm K KT s x i ≤ 29 * 2 ^ 98 := fun x hx i => by
    unfold mm
    refine (sum_le_card_nsmul _ _ (2 ^ 98) fun y hy => ?_).trans ?_
    · rw [mem_range] at hy
      have a := (((kt_ok hQ hK).2 s hs).2 x hx y (by omega)).2 i
      have b := hp y (by omega)
      calc _ ≤ 2 ^ 41 * 2 ^ 57 := Nat.mul_le_mul a.le b.le
        _ = _ := by norm_num
    · rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hs' : ∀ i, ∑ x ∈ range (s + 1), mm K KT s x i < 2 ^ 128 := fun i => by
    refine ((sum_le_card_nsmul _ _ (29 * 2 ^ 98) fun x hx => hb x (by rw [mem_range] at hx; omega) i).trans
      (Nat.mul_le_mul_right _ (show _ ≤ 29 by rw [card_range]; omega))).trans_lt (by norm_num)
  rw [cntr_nth hQ hK] at h2
  have h3 := allL_ok h2 _ (List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩)
  have h4 := lowS_ok 27 _ h3 i (by rw [nS_eq] at hi; omega)
  rw [sumL_eq, sum_range_map, pack_sum, slot_pack (fun i _ => hs' i) hi] at h4
  exact h4

/-- Sum over the hits: no slot overflows. -/
theorem dt_slot {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {K : ℕ}
    (h : lowR q K (cntr q K KT) = true) {s : ℕ} (hs : s ≤ q) {U : ℕ → ℕ} (hU : ∀ x ≤ s, U x < 2 ^ 57) {i : ℕ} (hi : i < nS s) :
    slot 128 (dt (nth [] (cntr q K KT) s) (rl (s + 1) U)) i = ∑ x ∈ range (s + 1), mm K KT s x i * U x := by
  have hl := lowR_ok hQ hq hK h s hs
  rw [cntr_nth hQ hK, nth_map [] _ (by omega), dt_rl _ _ _ _ le_rfl]
  have e : ∀ x ∈ range (s + 1), pack 128 (nS s) (mm K KT s x) * U x = pack 128 (nS s) fun i => mm K KT s x i * U x := fun x _ => pack_mul _ _ _
  rw [sum_congr rfl e, pack_sum, slot_pack (fun j hj => ?_) hi]
  calc _ ≤ ∑ x ∈ range (s + 1), mm K KT s x j * 2 ^ 57 := sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hU x (by rw [mem_range] at hx; omega)).le
    _ ≤ 2 ^ 70 * 2 ^ 57 := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (hl j hj).le
    _ < _ := by norm_num

/-- `kdQ` with `at3`. -/
noncomputable def kdN (KT : List (List (List ℕ))) (d a b x y : ℕ) : ℚ := (ws KT (a + b) x y (3 * (min (a + b) 8 - min a 8) + d) : ℕ) / 2 ^ 40
theorem kdN_nn (KT : List (List (List ℕ))) (d a b x y : ℕ) : 0 ≤ kdN KT d a b x y := by unfold kdN; positivity

theorem mm_ge (K : ℕ) (KT : List (List (List ℕ))) (d a b x : ℕ) :
    2 ^ 64 * mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x ≤ mm K KT (a + b) x (3 * (min (a + b) 8 - min a 8) + d) := by
  unfold mK mm kdN
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := pw_le K y (2 ^ 24)
  push_cast at h
  calc _ = (ws KT (a + b) x y (3 * (min (a + b) 8 - min a 8) + d) : ℚ) * (2 ^ 24 * ((K : ℚ) / 2 ^ 16) ^ y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Sum over the hits**, in rationals. -/
theorem dt_ge {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) {K : ℕ}
    (h : lowR q K (cntr q K KT) = true) {a b d : ℕ} (hs : a + b ≤ q) (hd : d < 3) {U : ℕ → ℕ} (hU : ∀ x ≤ a + b, U x < 2 ^ 57)
    {β : ℕ → ℚ} (hβ : ∀ x ≤ a + b, β x ≤ U x) :
    2 ^ 64 * ∑ x ∈ range (a + b + 1), mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x * β x ≤
      slot 128 (dt (nth [] (cntr q K KT) (a + b)) (rl (a + b + 1) U)) (3 * (min (a + b) 8 - min a 8) + d) := by
  rw [dt_slot hQ hq hK h hs hU (by rw [nS_eq]; omega)]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mem_range] at hx
  have m0 : 0 ≤ mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x := by
    unfold mK; exact sum_nonneg fun y _ => mul_nonneg (by positivity) (kdN_nn _ _ _ _ _ _)
  calc _ ≤ 2 ^ 64 * (mK (kdN KT) ((K : ℚ) / 2 ^ 16) d a b x * U x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hβ x (by omega)) m0) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mm_ge K KT d a b x) (by positivity)
end P512S
