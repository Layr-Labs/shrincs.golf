import ShrincsGolfCandidate.S2795.PairDef
import ShrincsGolfCandidate.S2795.PairD0Prog
import ShrincsGolfCandidate.S2795.PairSound
/-! Basic steps of the program. -/
set_option exponentiation.threshold 1000
set_option linter.unusedVariables false
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_sum)
open Finset

theorem fn1_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : fn1 l k = k l := forceL_eq fn_eq l k
theorem fn2_eq {β : Type} (l : List (List ℕ)) (k : List (List ℕ) → β) : fn2 l k = k l := forceL_eq fn1_eq l k
theorem fn3_eq {β : Type} (l : List (List (List ℕ))) (k : List (List (List ℕ)) → β) : fn3 l k = k l := forceL_eq fn2_eq l k

theorem cond_ne {b : Bool} {x : ℕ} (h : cond b x 0 ≠ 0) : b = true ∧ x ≠ 0 := by cases b <;> simp_all
theorem cond_tr {α : Type} {b : Bool} (x y : α) (h : b = true) : cond b x y = x := by rw [h]; rfl
theorem cond_tt {b c : Bool} (h : cond b c false = true) : b = true ∧ c = true := by cases b <;> simp_all

theorem allL_ok {α : Type} {p : α → Bool} : ∀ {l : List α}, allL p l = true → ∀ a ∈ l, p a = true
  | [], _, _, h => absurd h (by simp)
  | b :: l, h, a, ha => by
    obtain ⟨h1, h2⟩ := cond_tt (c := allL p l) h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact allL_ok h2 a ha

theorem len_eq {α : Type} : ∀ l : List α, len l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_eq l)

theorem small_ok : ∀ {l : List ℕ}, small l = true → ∀ a ∈ l, a < 2 ^ 57
  | [], _, _, h => absurd h (by simp)
  | b :: l, h, a, ha => by
    obtain ⟨h1, h2⟩ := cond_tt (c := small l) h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_of_ble_eq_true h1
    · exact small_ok h2 a ha

/-- `mapF` whose steps may fail. -/
theorem mapF_ne {α γ : Type} (F : α → (γ → ℕ) → ℕ) (G : α → γ) (P : α → Prop) (l : List α)
    (h : ∀ a ∈ l, ∀ k, F a k ≠ 0 → F a k = k (G a) ∧ P a) : ∀ k, mapF F l k ≠ 0 → mapF F l k = k (l.map G) ∧ ∀ a ∈ l, P a := by
  induction l with
  | nil => intro k _; exact ⟨rfl, by simp⟩
  | cons a l ih =>
    intro k hk
    obtain ⟨h1, h2⟩ := h a (by simp) _ hk
    have e : mapF F (a :: l) k = mapF F l fun t => k (G a :: t) := h1
    rw [e] at hk
    obtain ⟨h3, h4⟩ := ih (fun b hb => h b (by simp [hb])) _ hk
    refine ⟨e.trans h3, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [h2, h4 b hb]

/-! ### Powers -/
def pw (K : ℕ) : ℕ → ℕ → ℕ
  | p, 0 => p
  | p, i + 1 => pw K (p * K / 65536 + 1) i
theorem pws_eq (K : ℕ) : ∀ n p, pws K n p = rl n (pw K p)
  | 0, _ => rfl
  | n + 1, p => by rw [rl_succ]; exact congrArg (p :: ·) (pws_eq K n _)

theorem div_up (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℚ) / b ≤ (a / b + 1 : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast h)]
  have := Nat.lt_div_mul_add (a := a) h
  have e : a ≤ (a / b + 1) * b := by rw [Nat.succ_mul]; exact this.le
  exact_mod_cast e

theorem pw_le (K : ℕ) : ∀ i (p : ℕ), (p : ℚ) * ((K : ℚ) / 2 ^ 16) ^ i ≤ pw K p i
  | 0, p => by simp [pw]
  | i + 1, p => by
    refine le_trans ?_ (pw_le K i _)
    rw [pow_succ', ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := div_up (p * K) (b := 65536) (by norm_num)
    refine le_trans (le_of_eq ?_) this
    push_cast; ring

/-! ### Roots -/
theorem newt_ok {v x : ℕ} (hx : 0 < x) : v ≤ newt v x ^ 2 ∧ 0 < newt v x := by
  refine ⟨?_, Nat.succ_pos _⟩
  have e : newt v x = (x + v / x) / 2 + 1 := rfl
  have h1 : x + v / x + 1 ≤ 2 * newt v x := by rw [e]; omega
  have h2 : v < x * (v / x + 1) := by rw [mul_comm]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hx
  generalize v / x = d at *
  generalize newt v x = r at *
  have h3 : (x + (d + 1)) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : 4 * (x * (d + 1)) ≤ (x + (d + 1)) ^ 2 := by
    have := four_mul_le_sq_add (x : ℤ) (d + 1)
    zify; linarith
  have : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  omega

def rt3N (v x : ℕ) : ℕ := newtN v (newtN v (newtN v x))
where newtN (v x : ℕ) : ℕ := (x + v / x) / 2 + 1
theorem rt3_eq (v x : ℕ) (k : ℕ → ℕ) : rt3 v x k = k (rt3N v x) := rfl
theorem rt3N_ok {v x : ℕ} (hx : 0 < x) : v ≤ rt3N v x ^ 2 :=
  (newt_ok (newt_ok (v := v) (newt_ok (v := v) hx).2).2).1

/-- Value of `root`. -/
noncomputable def rootN (T c : ℕ) : ℕ :=
  let x := c % 2 ^ 128 / T + 1
  let y := c / 2 ^ 128 % 2 ^ 128 / T + 1
  let z := c / 2 ^ 128 / 2 ^ 128 / T + 1
  rt3N (4 * (x * x) + (2 * (y * y) + z * z)) (387 * (4 * x + (2 * y + z)) / 1024 + 1)
theorem root_eq (T c : ℕ) (k : ℕ → ℕ) : root T c k = k (rootN T c) := by
  unfold root; simp only [fn_eq, rt3_eq]; rfl
theorem rootN_ok (T c : ℕ) : 4 * (c % 2 ^ 128 / T + 1) ^ 2 + 2 * (c / 2 ^ 128 % 2 ^ 128 / T + 1) ^ 2 + (c / 2 ^ 128 / 2 ^ 128 / T + 1) ^ 2 ≤
    rootN T c ^ 2 := by
  refine le_trans (le_of_eq ?_) (rt3N_ok (Nat.succ_pos _))
  ring

theorem rl_snoc {α : Type} (n : ℕ) (f : ℕ → α) (l : List α) : rl (n + 1) f ++ l = rl n f ++ f n :: l := by
  simp [rl, List.range_succ]

theorem roots_eq (T : ℕ) : ∀ (n N : ℕ) (acc : List ℕ) (k : List ℕ → ℕ),
    roots T n N acc k = k (rl n (fun c => rootN T (N / (2 ^ 384) ^ (n - 1 - c) % 2 ^ 384)) ++ acc)
  | 0, _, _, _ => rfl
  | n + 1, N, acc, k => by
    have e : roots T (n + 1) N acc k = root T (N % 2 ^ 384) fun r => roots T n (N / 2 ^ 384) (r :: acc) k := rfl
    rw [e, root_eq, roots_eq T n, rl_snoc]
    congr 2
    · refine rl_congr rfl fun c hc => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n - 1 - c + 1 = n + 1 - 1 - c by omega]
    · congr 2
      rw [show n + 1 - 1 - n = 0 by omega, pow_zero, Nat.div_one]

theorem zrow_eq : ∀ (n N : ℕ) (acc : List ℕ) (k : List ℕ → ℕ),
    zrow n N acc k = k (rl n (fun c => N / (2 ^ 384) ^ (n - 1 - c) % 2 ^ 128) ++ acc)
  | 0, _, _, _ => rfl
  | n + 1, N, acc, k => by
    have e : zrow (n + 1) N acc k = zrow n (N / 2 ^ 384) (N % 2 ^ 128 :: acc) k := rfl
    rw [e, zrow_eq n, rl_snoc]
    congr 2
    · refine rl_congr rfl fun c hc => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n - 1 - c + 1 = n + 1 - 1 - c by omega]
    · congr 2
      rw [show n + 1 - 1 - n = 0 by omega, pow_zero, Nat.div_one]

/-- The three slots of one owner load. -/
theorem slot3 (B N j : ℕ) : N / (B ^ 3) ^ j % B ^ 3 % B = N / B ^ (3 * j + 0) % B ∧
    N / (B ^ 3) ^ j % B ^ 3 / B % B = N / B ^ (3 * j + 1) % B ∧ N / (B ^ 3) ^ j % B ^ 3 / B / B = N / B ^ (3 * j + 2) % B := by
  rw [← pow_mul]
  have e : ∀ d, N / B ^ (3 * j + d) = N / B ^ (3 * j) / B ^ d := fun d => by rw [pow_add, Nat.div_div_eq_div_mul]
  simp only [e]
  generalize N / B ^ (3 * j) = a
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_zero, Nat.div_one]; exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by norm_num))
  · rw [show B ^ 3 = B * B ^ 2 by ring, Nat.mod_mul_right_div_self, pow_one]; exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by norm_num))
  · rw [Nat.div_div_eq_div_mul, show B ^ 3 = B * B * B by ring, Nat.mod_mul_right_div_self, sq]

/-! ### Closed rows -/
def cloN (K : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, m => (match cloN K l (max m a) with
    | [] => max m a
    | c :: _ => max (max m a) ((c * 65536 + (K - 1)) / K)) :: cloN K l (max m a)
theorem mx2_eq (a b : ℕ) : mx2 a b = max a b := by
  unfold mx2; rw [cond_ble]; split_ifs <;> omega
theorem clo_eq (K : ℕ) : ∀ (l : List ℕ) (m : ℕ) (k : List ℕ → ℕ), clo K l m k = k (cloN K l m)
  | [], _, _ => rfl
  | a :: l, m, k => by
    have e : clo K (a :: l) m k = clo K l (mx2 m a) fun r =>
      k ((List.rec (motive := fun _ => ℕ) (mx2 m a) (fun c _ _ => mx2 (mx2 m a) ((c * 65536 + (K - 1)) / K)) r) :: r) := rfl
    rw [e, clo_eq K l, cloN, mx2_eq]
    cases cloN K l (max m a) with
    | nil => rfl
    | cons c r => simp only [mx2_eq]

theorem ceil_ok {K c : ℕ} (hK : 65536 ≤ K) : (c * 65536 + (K - 1)) / K ≤ c ∧ c * 65536 ≤ K * ((c * 65536 + (K - 1)) / K) := by
  have h0 : 0 < K := by omega
  have d := Nat.div_add_mod (c * 65536 + (K - 1)) K
  have m := Nat.mod_lt (c * 65536 + (K - 1)) h0
  refine ⟨Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h0).mpr ?_), by omega⟩
  have := Nat.mul_le_mul_left c hK
  rw [Nat.succ_mul]; omega

theorem cloN_len (K : ℕ) : ∀ l m, (cloN K l m).length = l.length
  | [], _ => rfl
  | a :: l, m => congrArg Nat.succ (cloN_len K l _)

theorem cloN_ok {K : ℕ} (hK : 65536 ≤ K) : ∀ (l : List ℕ) (m i : ℕ), i < l.length →
    m ≤ nth 0 (cloN K l m) i ∧ nth 0 l i ≤ nth 0 (cloN K l m) i ∧
    (i + 1 < l.length → nth 0 (cloN K l m) i ≤ nth 0 (cloN K l m) (i + 1) ∧ nth 0 (cloN K l m) (i + 1) * 65536 ≤ K * nth 0 (cloN K l m) i)
  | [], _, _, h => absurd h (by simp)
  | a :: l, m, i + 1, h => by
    have := cloN_ok hK l (max m a) i (by simpa using h)
    exact ⟨(le_max_left _ _).trans this.1, this.2.1, fun h' => this.2.2 (by simpa using h')⟩
  | a :: l, m, 0, _ => by
    have e1 : nth 0 (cloN K (a :: l) m) 1 = nth 0 (cloN K l (max m a)) 0 := rfl
    have e2 : nth 0 (a :: l) 0 = a := rfl
    have ih := cloN_ok hK l (max m a) 0
    have hl := cloN_len K l (max m a)
    have e0 : nth 0 (cloN K (a :: l) m) 0 = match cloN K l (max m a) with
      | [] => max m a
      | c :: _ => max (max m a) ((c * 65536 + (K - 1)) / K) := rfl
    rw [Nat.zero_add, e1, e2, e0]
    cases hc : cloN K l (max m a) with
    | nil =>
      rw [hc] at hl
      exact ⟨le_max_left _ _, le_max_right _ _, fun h => by have h0 : l.length = 0 := hl.symm; rw [List.length_cons] at h; omega⟩
    | cons c r =>
      rw [hc] at hl ih
      have h1 : max m a ≤ c := (ih (by simp at hl; omega)).1
      have h2 := ceil_ok (c := c) hK
      refine ⟨(le_max_left m a).trans (le_max_left _ _), (le_max_right m a).trans (le_max_left _ _), fun _ => ⟨max_le h1 h2.1, h2.2.trans ?_⟩⟩
      exact Nat.mul_le_mul_left _ (le_max_right _ _)

/-! ### The law with one leaf -/
theorem far (l : Leaf) : ∃ m : Leaf, l ≠ m ∧ dvl l m = 0 := by revert l; unfold dvl; decide

section
attribute [local instance 10] Classical.propDecidable
/-- The law with two leaves gives the law with one. -/
theorem k1_sum {q : ℕ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h : KDOK q KD) : K1OK q fun a b x => ∑ y ∈ range (a + b - x + 1), KD 0 a b x y := by
  intro Z _ _ M l x hZ hx
  obtain ⟨m, hm, hd⟩ := far l
  have hM : M.card + (Fintype.card Z - M.card) = Fintype.card Z := Nat.add_sub_cancel' (card_le_univ M)
  simp only [hM]
  have c : ∀ y ∈ range (Fintype.card Z - x + 1), _ := fun y hy => h Z M l m x y hm hZ (by rw [mem_range] at hy; omega)
  rw [hd] at c
  refine le_trans ?_ (sum_le_sum c)
  rw [← umean_sum]
  refine umean_mono fun r => ?_
  rw [← umean_sum]
  refine umean_mono fun v => ?_
  split_ifs with hc
  · have hd : Disjoint (univ.filter fun i => r i = l) (univ.filter fun i => r i = m) :=
      disjoint_filter.mpr fun i _ h1 h2 => hm (h1.symm.trans h2)
    have hy : (univ.filter fun i => r i = l).card + (univ.filter fun i => r i = m).card ≤ Fintype.card Z := by
      rw [← card_union_of_disjoint hd]; exact card_le_univ _
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun y => if (univ.filter fun i => r i = l).card = x ∧
      (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) (fun y _ => ?_) (mem_range.mpr (show (univ.filter fun i => r i = m).card < _ by omega)))
    · exact (if_pos ⟨hc, rfl⟩).symm
    · split_ifs; exacts [frZ_nonneg _ _ _ _, le_rfl]
  · exact sum_nonneg fun y _ => by split_ifs; exacts [frZ_nonneg _ _ _ _, le_rfl]
end
end P512S
