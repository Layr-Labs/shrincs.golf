-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.PairCheck
import ShrincsGolfCandidate.Match.PairLaw

/-! Kernel evaluation of the exact pair law. All values `zz B b n m / (n! m!)` modulo `P = B ^ K` for `n, m < N`
sit in one large number (base `Y` for `m`, base `Y ^ (2 N)` for `n`); one squaring doubles the residues. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Pair

lemma lowD_eq {Y s : ℕ} (hs : Y = 2 ^ s) (h x : ℕ) : lowD Y h x = x % Y ^ h := by
  subst hs; rw [lowD, ← pow_mul]; exact Nat.and_two_pow_sub_one_eq_mod x _

lemma highD_eq {Y s : ℕ} (hs : Y = 2 ^ s) (h x : ℕ) : highD s h x = x / Y ^ h := by
  subst hs; rw [highD, ← pow_mul]; exact Nat.shiftRight_eq_div_pow x _

lemma dig_low (Y x h i : ℕ) (hi : i < h) : x % Y ^ h / Y ^ i % Y = x / Y ^ i % Y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show Y ^ (i + k + 1) = Y ^ i * (Y * Y ^ k) by ring, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]

lemma dig_high (Y x h i : ℕ) : x / Y ^ h / Y ^ i = x / Y ^ (h + i) := by
  rw [Nat.div_div_eq_div_mul, pow_add]

lemma red_eq {s Y : ℕ} (hs : Y = 2 ^ s) (φ : ℕ → ℕ) : ∀ f n x, 0 < n → n ≤ 2 ^ f →
    red s Y φ f n x = ∑ i ∈ range n, φ (x / Y ^ i % Y) * Y ^ i
  | 0, n, x, h0, h => by
    obtain rfl : n = 1 := by simp at h; omega
    simp [red]
  | f + 1, n, x, h0, h => by
    rw [red]
    by_cases h1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      simp [show Nat.ble 1 1 = true from rfl]
    · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), cond_false, lowD_eq hs, highD_eq hs, red_eq hs φ f _ _ (by omega) (by rw [pow_succ] at h; omega),
        red_eq hs φ f _ _ (by omega) (by rw [pow_succ] at h; omega)]
      conv_rhs => rw [show n = n / 2 + (n - n / 2) by omega, sum_range_add]
      rw [mul_sum]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [dig_low _ _ _ _ (mem_range.1 hi)]
      · exact sum_congr rfl fun i _ => by rw [dig_high, pow_add]; ring

lemma bld_eq (Y : ℕ) (g : ℕ → ℕ) : ∀ f n lo, 0 < n → n ≤ 2 ^ f →
    bld Y g f n lo = ∑ i ∈ range n, g (lo + i) * Y ^ i
  | 0, n, lo, h0, h => by
    obtain rfl : n = 1 := by simp at h; omega
    simp [bld]
  | f + 1, n, lo, h0, h => by
    rw [bld]
    by_cases h1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      simp [show Nat.ble 1 1 = true from rfl]
    · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), cond_false, bld_eq Y g f _ _ (by omega) (by rw [pow_succ] at h; omega),
        bld_eq Y g f _ _ (by omega) (by rw [pow_succ] at h; omega)]
      conv_rhs => rw [show n = n / 2 + (n - n / 2) by omega, sum_range_add]
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_add, add_assoc]; ring

lemma digs_eq {s Y : ℕ} (hs : Y = 2 ^ s) : ∀ f n x, 0 < n → n ≤ 2 ^ f →
    digs s Y f n x = (List.range n).map fun i => x / Y ^ i % Y
  | 0, n, x, h0, h => by
    obtain rfl : n = 1 := by simp at h; omega
    simp [digs]
  | f + 1, n, x, h0, h => by
    rw [digs]
    by_cases h1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      simp [show Nat.ble 1 1 = true from rfl]
    · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), cond_false, lowD_eq hs, highD_eq hs, digs_eq hs f _ _ (by omega) (by rw [pow_succ] at h; omega),
        digs_eq hs f _ _ (by omega) (by rw [pow_succ] at h; omega)]
      conv_rhs => rw [show n = n / 2 + (n - n / 2) by omega, List.range_add, List.map_append, List.map_map]
      congr 1
      · exact List.map_congr_left fun i hi => dig_low _ _ _ _ (List.mem_range.1 hi)
      · exact List.map_congr_left fun i _ => by simp [dig_high]

lemma sum_lt (Y : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < Y) : ∀ L, ∑ i ∈ range L, c i * Y ^ i < Y ^ L
  | 0 => by simp
  | L + 1 => by
    rw [sum_range_succ, pow_succ]
    have := sum_lt Y c hc L
    have : (c L + 1) * Y ^ L ≤ Y * Y ^ L := Nat.mul_le_mul_right _ (hc L)
    nlinarith

lemma dig_sum (Y : ℕ) (L : ℕ) : ∀ (c : ℕ → ℕ) (_ : ∀ i, c i < Y) (i : ℕ), i < L →
    (∑ i ∈ range L, c i * Y ^ i) / Y ^ i % Y = c i := by
  induction L with
  | zero => intro c _ i h; omega
  | succ L ih =>
    intro c hc i h
    have e : ∑ i ∈ range (L + 1), c i * Y ^ i = c 0 + Y * ∑ i ∈ range L, c (i + 1) * Y ^ i := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by ring
    have hY : 0 < Y := (Nat.zero_le _).trans_lt (hc 0)
    rw [e]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt (hc 0)]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt (hc 0), zero_add]
      exact ih (fun i => c (i + 1)) (fun i => hc _) i (by omega)

/-- Digits of a product. -/
lemma mul_dig {S : Type*} [CommSemiring S] (N : ℕ) (s r : ℕ → S) (t : S) :
    (∑ i ∈ range N, s i * t ^ i) * (∑ i ∈ range N, r i * t ^ i)
      = ∑ k ∈ range (2 * N), (∑ i ∈ range N, ∑ j ∈ range N, if i + j = k then s i * r j else 0) * t ^ k := by
  simp_rw [sum_mul_sum, sum_mul]
  rw [sum_comm (s := range (2 * N))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range (2 * N))]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [sum_eq_single (i + j) (fun k _ hk => by rw [if_neg (Ne.symm hk), zero_mul])
    (fun h => absurd (mem_range.2 (by omega)) h), if_pos rfl, pow_add]
  ring

section
variable (N K B s Y u : ℕ)

/-- `Z` holds the law for `2 ^ b` residues. -/
def Holds (b Z : ℕ) : Prop := ∃ e : ℕ → ℕ → ℕ, (∀ n j, e n j < B ^ K) ∧
  (∀ n < N, ∀ j < N, (e n j * n.factorial * j.factorial : ZMod (B ^ K)) = zz B b n j) ∧
  Z = ∑ n ∈ range N, (∑ j ∈ range N, e n j * Y ^ j) * (Y ^ (2 * N)) ^ n

variable {N K B s Y u}

lemma inv_mul (hu : u * (N - 1).factorial % B ^ K = 1) {j : ℕ} (hj : j < N) :
    (inv N K B u j : ZMod (B ^ K)) * j.factorial = 1 := by
  unfold inv
  rw [ZMod.natCast_mod, ← Nat.cast_mul, mul_assoc,
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega)), ← ZMod.natCast_mod, hu, Nat.cast_one]

lemma start_holds (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K = 1) :
    Holds N K B Y 0 (start N K B Y u) := by
  refine ⟨fun n j => B ^ (n * j) * inv N K B u n * inv N K B u j % B ^ K,
    fun n j => Nat.mod_lt _ (by positivity), fun n hn j hj => ?_, ?_⟩
  · have h1 := inv_mul hu hn
    have h2 := inv_mul hu hj
    rw [ZMod.natCast_mod, zz]
    push_cast
    linear_combination (B : ZMod (B ^ K)) ^ (n * j) * (inv N K B u j * j.factorial) * h1
      + (B : ZMod (B ^ K)) ^ (n * j) * h2
  · simp only [start, bld_eq _ _ 7 N _ hN hN7, zero_add]

lemma next_holds (hs : Y = 2 ^ s) (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K = 1)
    (hY : N ^ 4 * (B ^ K * B ^ K) < Y) {b Z : ℕ} (h : Holds N K B Y b Z) :
    Holds N K B Y (b + 1) (next N K B s Y Z) := by
  obtain ⟨e, he, hz, rfl⟩ := h
  have hP : 0 < B ^ K := by positivity
  set c : ℕ → ℕ → ℕ := fun n j => ∑ a ∈ range N, ∑ a' ∈ range N, if a + a' = n then
    (∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then e a i * e a' i' else 0) else 0 with hc
  have hcY : ∀ n j, c n j < Y := by
    intro n j
    refine lt_of_le_of_lt ?_ hY
    have h1 : ∀ a a', (∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then e a i * e a' i' else 0)
        ≤ N * (N * (B ^ K * B ^ K)) := by
      intro a a'
      refine (sum_le_card_nsmul _ _ (N * (B ^ K * B ^ K)) fun i _ => ?_).trans (by simp)
      refine (sum_le_card_nsmul _ _ (B ^ K * B ^ K) fun i' _ => ?_).trans (by simp)
      split_ifs
      · exact Nat.mul_le_mul (he _ _).le (he _ _).le
      · exact Nat.zero_le _
    refine (sum_le_card_nsmul _ _ (N * (N * (N * (B ^ K * B ^ K)))) fun a _ => ?_).trans
      (le_of_eq (by simp; ring))
    refine (sum_le_card_nsmul _ _ (N * (N * (B ^ K * B ^ K))) fun a' _ => ?_).trans (by simp)
    split_ifs
    · exact h1 a a'
    · exact Nat.zero_le _
  have hsq : (∑ n ∈ range N, (∑ j ∈ range N, e n j * Y ^ j) * (Y ^ (2 * N)) ^ n)
      * (∑ n ∈ range N, (∑ j ∈ range N, e n j * Y ^ j) * (Y ^ (2 * N)) ^ n)
      = ∑ n ∈ range (2 * N), (∑ j ∈ range (2 * N), c n j * Y ^ j) * (Y ^ (2 * N)) ^ n := by
    rw [mul_dig]
    refine sum_congr rfl fun n _ => ?_
    congr 1
    simp only [hc, sum_mul]
    rw [sum_comm (s := range (2 * N))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm (s := range (2 * N))]
    refine sum_congr rfl fun a' _ => ?_
    split_ifs
    · rw [← sum_mul, mul_dig]
    · simp
  refine ⟨fun n j => c n j % B ^ K, fun n j => Nat.mod_lt _ hP, fun n hn j hj => ?_, ?_⟩
  · -- binomial weights
    have key : ∀ (m : ℕ) (_ : m < N) (F : ℕ → ℕ → ZMod (B ^ K)),
        (∑ a ∈ range N, ∑ a' ∈ range N, if a + a' = m then F a a' else 0)
          = ∑ a ∈ range (m + 1), F a (m - a) := by
      intro m hm F
      rw [← sum_subset (range_subset_range.2 (show m + 1 ≤ N by omega))]
      · refine sum_congr rfl fun a ha => ?_
        rw [mem_range] at ha
        rw [sum_eq_single (m - a) (fun k _ hk => if_neg (by omega))
          (fun h => absurd (mem_range.2 (by omega)) h), if_pos (by omega)]
      · intro a _ ha
        rw [mem_range] at ha
        exact sum_eq_zero fun a' _ => if_neg (by omega)
    have un : ∀ m < N, IsUnit (m.factorial : ZMod (B ^ K)) := fun m hm =>
      IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (inv_mul hu hm))
    rw [ZMod.natCast_mod, hc]
    push_cast
    rw [key n hn fun a a' => ∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then (e a i * e a' i' : ZMod (B ^ K)) else 0]
    simp only [key j hj, zz, sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun i hi => ?_
    rw [mem_range] at ha hi
    have h1 := hz a (by omega) i (by omega)
    have h2 := hz (n - a) (by omega) (j - i) (by omega)
    have h3 : (n.choose a * a.factorial * (n - a).factorial : ZMod (B ^ K)) = n.factorial := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod (B ^ K))) (Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ n))
    have h4 : (j.choose i * i.factorial * (j - i).factorial : ZMod (B ^ K)) = j.factorial := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod (B ^ K))) (Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ j))
    push_cast
    rw [← h1, ← h2, ← h3, ← h4]
    ring
  · have hX : 0 < Y ^ (2 * N) := pow_pos ((Nat.zero_le _).trans_lt (hcY 0 0)) _
    unfold next
    have hs' : Y ^ (2 * N) = 2 ^ (s * (2 * N)) := by rw [hs, ← pow_mul]
    rw [red_eq hs' _ 7 N _ hN hN7, lowD_eq hs', hsq]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [dig_low _ _ _ _ hn, dig_sum (Y ^ (2 * N)) (2 * N) (fun n => ∑ j ∈ range (2 * N), c n j * Y ^ j)
      (fun n => sum_lt Y (c n) (hcY n) _) n (by omega), red_eq hs _ 7 N _ hN hN7]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [dig_sum Y (2 * N) (c n) (hcY n) j (by omega)]

/-- Reading one entry. -/
lemma Holds.read (hs : Y = 2 ^ s) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) {b Z : ℕ} (h : Holds N K B Y b Z) {n j : ℕ}
    (hn : n < N) (hj : j < N) :
    ((digs (s * (2 * N)) (Y ^ (2 * N)) 7 N Z).getD n 0 / Y ^ j % Y) * n.factorial * j.factorial % B ^ K = zz B b n j % B ^ K := by
  obtain ⟨e, he, hz, rfl⟩ := h
  have heY : ∀ n j, e n j < Y := fun n j => (he n j).trans_le hY
  have hY0 : 0 < Y := (Nat.zero_le _).trans_lt (heY 0 0)
  rw [digs_eq (show Y ^ (2 * N) = 2 ^ (s * (2 * N)) by rw [hs, ← pow_mul]) 7 N _ hN hN7, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range,
    dig_sum (Y ^ (2 * N)) N (fun n => ∑ j ∈ range N, e n j * Y ^ j)
      (fun n => (sum_lt Y (e n) (heY n) N).trans_le (Nat.pow_le_pow_right hY0 (by omega))) n hn,
    dig_sum Y N (e n) (heY n) j hj]
  have := hz n hn j hj
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact this)

/-- The same, straight from the square. -/
lemma read_sq (hs : Y = 2 ^ s) (hB : 0 < B) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) {b Z : ℕ}
    (h : Holds N K B Y b (next N K B s Y Z)) {n j : ℕ} (hn : n < N) (hj : j < N) :
    ((digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))).getD n 0 / Y ^ j % Y) * n.factorial
      * j.factorial % B ^ K = zz B b n j % B ^ K := by
  have hs' : Y ^ (2 * N) = 2 ^ (s * (2 * N)) := by rw [hs, ← pow_mul]
  have hP : 0 < B ^ K := by positivity
  have hY0 : 0 < Y := hP.trans_le hY
  rw [← h.read hs hY hN hN7 hn hj]
  simp only [digs_eq hs' 7 N _ hN hN7]
  rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getD_eq_getElem _ _ (by simpa using hn)]
  simp only [List.getElem_map, List.getElem_range]
  have hc : ∀ r j, r / Y ^ j % Y % B ^ K < Y := fun r j => (Nat.mod_lt _ hP).trans_le hY
  conv_rhs =>
    rw [next, red_eq hs' _ 7 N _ hN hN7]
    simp only [red_eq hs _ 7 N _ hN hN7]
  generalize lowD (Y ^ (2 * N)) N (Z * Z) = S
  rw [dig_sum (Y ^ (2 * N)) N
      (fun n => ∑ j ∈ range N, (S / (Y ^ (2 * N)) ^ n % Y ^ (2 * N)) / Y ^ j % Y % B ^ K * Y ^ j)
      (fun n => (sum_lt Y _ (hc _) N).trans_le (Nat.pow_le_pow_right hY0 (by omega))) n hn,
    dig_sum Y N _ (hc _) j hj]
  simp [Nat.mul_mod]

/-- The digits of the generating function count the lists. -/
lemma dig_num {b n j k : ℕ} (hB : (2 ^ b) ^ (n + j) < B) (hk : k < K) :
    zz B b n j % B ^ K / B ^ k % B = num (Fin (2 ^ b)) n j k := by
  have h0 : ∀ i, n * j + 1 ≤ i → num (Fin (2 ^ b)) n j i = 0 := by
    intro i hi
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => ?_)
    have := cnt_lt p.1 p.2
    omega
  rw [dig_low _ _ _ _ hk, ← pgf_eq, pgf_num,
    sum_subset (range_subset_range.2 (show n * j + 1 ≤ n * j + 1 + K by omega)) fun i _ hi => by
      rw [h0 i (by simpa using hi), zero_mul]]
  exact dig_sum B _ _ (fun i => (num_le n j i).trans_lt (by simpa using hB)) k (by omega)

end

lemma scan_sound (B C : ℕ) : ∀ k w acc r, scan B C k w acc r = true → ∀ T < k,
    (acc + ∑ i ∈ range (T + 1), w / B ^ i % B) * 2 ^ 20 ≤ r / (2 ^ 21) ^ T % 2 ^ 21 * C
  | 0, _, _, _, _, T, hT => by omega
  | k + 1, w, acc, r, h, T, hT => by
    rw [scan, Bool.and_eq_true] at h
    cases T with
    | zero => simpa using Nat.le_of_ble_eq_true h.1
    | succ T =>
      have := scan_sound B C k _ _ _ h.2 T (by omega)
      rw [sum_range_succ']
      simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at this
      refine le_trans (le_of_eq ?_) this
      simp; ring

lemma rows_sound {N K B s Y b Z : ℕ} (hs : Y = 2 ^ s) (hB : 0 < B) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (h : Holds N K B Y b (next N K B s Y Z)) :
    ∀ (l : List ℕ) (t : ℕ), rows N K B Y b (digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))) t l = true →
      ∀ i (hi : i < l.length), ∀ T < K,
        pT (Fin (2 ^ b)) ((t + i + 1) / 2) ((t + i) / 2) (T + 1) ≤ (ent l[i] T : ℝ) / 2 ^ 20
  | [], _, _, i, hi, _, _ => by simp at hi
  | r :: l, t, hr, i, hi, T, hT => by
    simp only [rows, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    cases i with
    | succ i =>
      have := rows_sound hs hB hY hN hN7 h l (t + 1) h4 i (by simpa using hi) T hT
      simpa [add_assoc, add_comm 1 i] using this
    | zero =>
      have h1 := Nat.le_of_ble_eq_true h1
      have h2 : (2 ^ b) ^ t < B := Nat.le_of_ble_eq_true h2
      have e : (t + 1) / 2 + t / 2 = t := by omega
      have s := scan_sound _ _ _ _ _ _ h3 T hT
      rw [read_sq hs hB hY hN hN7 h (by omega) (by omega), zero_add,
        sum_congr rfl fun k hk => dig_num (by rw [e]; exact h2) (by rw [mem_range] at hk; omega)] at s
      simp only [add_zero, List.getElem_cons_zero]
      rw [pT_num, e, div_le_div_iff₀ (by simp) (by positivity)]
      simp only [Fintype.card_fin]
      exact_mod_cast s

lemma tabs_sound {N K B s Y u : ℕ} (hs : Y = 2 ^ s) (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K = 1)
    (hY : N ^ 4 * (B ^ K * B ^ K) < Y) : ∀ (ls : List (List ℕ)) (b Z : ℕ), Holds N K B Y b Z →
      tabs N K B s Y b Z ls = true → ∀ j (hj : j < ls.length) i (hi : i < ls[j].length), ∀ T < K,
        pT (Fin (2 ^ (b + j + 1))) ((i + 1) / 2) (i / 2) (T + 1) ≤ (ent ls[j][i] T : ℝ) / 2 ^ 20
  | [], _, _, _, _, j, hj, _, _, _, _ => by simp at hj
  | l :: ls, b, Z, h, ht, j, hj, i, hi, T, hT => by
    simp only [tabs, Bool.and_eq_true] at ht
    have hn := next_holds hs hB hN hN7 hu hY h
    have hP : 0 < B ^ K := by positivity
    cases j with
    | zero =>
      have hY' : B ^ K ≤ Y := by
        have : 1 * (1 * B ^ K) ≤ N ^ 4 * (B ^ K * B ^ K) :=
          Nat.mul_le_mul (Nat.pos_of_ne_zero (by positivity)) (Nat.mul_le_mul_right _ hP)
        omega
      simpa using rows_sound hs hB hY' hN hN7 hn l 0 ht.1 i hi T hT
    | succ j =>
      have := tabs_sound hs hB hN hN7 hu hY ls (b + 1) _ hn ht.2 j (by simpa using hj) i hi T hT
      rw [show b + (j + 1) + 1 = b + 1 + j + 1 by ring]
      exact this

/-- A passed check bounds the law for `2 ^ (j + 1)` residues. -/
theorem check_sound {N K B s Y u : ℕ} {ls : List (List ℕ)} (h : check N K B s Y u ls = true) (j : ℕ)
    (hj : j < ls.length) (i : ℕ) (hi : i < ls[j].length) (T : ℕ) (hT : T < K) :
    pT (Fin (2 ^ (j + 1))) ((i + 1) / 2) (i / 2) (T + 1) ≤ (ent ls[j][i] T : ℝ) / 2 ^ 20 := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hs := Nat.eq_of_beq_eq_true h0
  have hB := Nat.le_of_ble_eq_true h1
  have hN := Nat.le_of_ble_eq_true h2
  have hN7 := Nat.le_of_ble_eq_true h3
  have hu := Nat.eq_of_beq_eq_true h4
  have := tabs_sound hs hB hN hN7 hu (Nat.le_of_ble_eq_true h5) ls 0 _ (start_holds hB hN hN7 hu) h6 j hj i hi T hT
  rw [show 0 + j + 1 = j + 1 by omega] at this
  exact this

/-- K low digits in base B. The per-bucket limit L is independent of K. -/
def packed (L c B K n m : ℕ) :=
  mass L c n m (fun d => if d < K then B^d else 0)

lemma packed_digits (L c B K n m : ℕ) :
    packed L c B K n m = ∑ k ∈ range K, countAt L c n m k * B^k :=
  mass_cut L c n m K (fun k => B^k)

lemma countAt_lt {c B n m : ℕ} (hB : c^(n+m) < B) (L k : ℕ) :
    countAt L c n m k < B :=
  (mass_le L c n m fun d => by split <;> simp).trans_lt hB

lemma packed_digit {c B K n m k : ℕ} (hB : c^(n+m) < B) (hk : k < K) (L : ℕ) :
    packed L c B K n m / B^k % B = countAt L c n m k := by
  rw [packed_digits]
  exact dig_sum B K _ (countAt_lt hB L) k hk

/-- Apply the degree cutoff after shifting, before the signed multiplication. -/
lemma packed_shift {c B n m : ℕ} (hB : c^(n+m) < B) (L K a : ℕ) :
    mass L c n m (fun d => if a+d < K then B^(a+d) else 0) =
      B^a * packed L c B K n m % B^K := by
  let f (k d : ℕ) := if a+d = k then 1 else 0
  have e : mass L c n m (fun d => if a+d < K then B^(a+d) else 0) =
      ∑ k ∈ range K, mass L c n m (f k) * B^k := by
    rw [← mass_linear L c n m K f (fun k => B^k)]
    simp [f]
  have lt : mass L c n m (fun d => if a+d < K then B^(a+d) else 0) < B^K := by
    rw [e]
    exact sum_lt B _ (fun k => (mass_le L c n m (f := f k)
      (fun d => by unfold f; split <;> simp)).trans_lt hB) K
  have t : ∀ i, (if i < K then B^i else 0) ≡ B^i [MOD B^K] := by
    intro i
    split
    · exact Nat.ModEq.refl _
    · exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow B (by omega))).symm
  have scale : mass L c n m (fun d => B^(a+d)) =
      B^a * mass L c n m (fun d => B^d) := by
    simpa [pow_add, mul_comm] using mass_linear L c n m 1
      (fun _ d => B^d) (fun _ => B^a)
  rw [← Nat.mod_eq_of_lt lt]
  change _ ≡ B^a * packed L c B K n m [MOD B^K]
  refine (mass_mod L c n m (g := fun d => B^(a+d)) (fun d => t _)).trans ?_
  rw [scale]
  exact Nat.ModEq.mul_left _ (mass_mod L c n m t).symm

theorem packed_signed {c B n m : ℕ} (hB : c^(n+m) < B) (L K : ℕ) :
    ((n:ℤ)+m) * packed L c B K n m =
      ∑ i ∈ range (L+1), ∑ j ∈ range (L+1),
        if i+j = 0 then (0:ℤ) else
          ((c+1:ℤ) * (i+j:ℕ) - (n+m:ℕ)) * n.choose i * m.choose j *
            (↑(B^(i*j) * packed L c B K (n-i) (m-j) % B^K) : ℤ) := by
  unfold packed
  rw [mass_signed]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : n < i
  · simp [Nat.choose_eq_zero_of_lt hi]
  by_cases hj : m < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  by_cases hc : c = 0
  · subst c
    by_cases h : n-i + (m-j) = 0
    · by_cases z : i+j = 0
      · simp [z]
      · have : i+j = n+m := by omega
        simp [this]
    · simp only [mass, if_neg h, mul_zero, Nat.zero_mod, Nat.cast_zero]
  · have hb := (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hc)
      (show n-i+(m-j) ≤ n+m by omega)).trans_lt hB
    rw [packed_shift hb]; rfl

lemma packed_full {c B n m : ℕ} (hB : c^(n+m) < B) (L K : ℕ)
    (hn : n ≤ L) (hm : m ≤ L) :
    packed L c B K n m = pgf B (Fin c) n m % B^K := by
  have h := packed_shift hB L K 0
  simp only [zero_add, pow_zero, one_mul] at h
  have eq : packed L c B K n m ≡ mass L c n m (fun d => B^d) [MOD B^K] := by
    apply mass_mod
    intro d
    split
    · exact Nat.ModEq.refl _
    · exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow B (by omega))).symm
  rw [show mass L c n m (fun d => B^d) = pgf B (Fin c) n m by
    simpa using mass_pgf L c n m B 0 hn hm] at eq
  exact h.trans eq

lemma countAt_full (L c n m k : ℕ) (hn : n ≤ L) (hm : m ≤ L) :
    countAt L c n m k = num (Fin c) n m k := by
  let B := c^(n+m)+1
  have hb : c^(n+m) < B := Nat.lt_succ_self _
  rw [← packed_digit hb (Nat.lt_succ_self k) L, packed_full hb L _ hn hm,
    dig_low _ _ _ _ (Nat.lt_succ_self k), pgf_num]
  have h0 : ∀ i, n*m+1 ≤ i → num (Fin c) n m i = 0 := by
    intro i hi
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => ?_)
    have := cnt_lt p.1 p.2
    omega
  rw [sum_subset (range_subset_range.2 (show n*m+1 ≤ n*m+1+k by omega))
    fun i _ hi => by rw [h0 i (by simpa using hi), zero_mul]]
  exact dig_sum B _ _ (fun i => (num_le n m i).trans_lt (by simpa using hb)) k (by omega)

/-- Add the entire missing load mass to each retained prefix. A separate
evaluation at one counts *all* degrees, including degrees above the cutoff. -/
theorem cdf_mass (L c n m T : ℕ) :
    (∑ k ∈ range T, num (Fin c) n m k) ≤
      (∑ k ∈ range T, countAt L c n m k) + (c^(n+m) - mass L c n m (fun _ => 1)) := by
  let U := L+n+m
  let f (d : ℕ) := if d < T then 0 else 1
  have splitMass (l : ℕ) :
      (∑ k ∈ range T, countAt l c n m k) + mass l c n m f =
        mass l c n m (fun _ => 1) := by
    have e := mass_cut l c n m T (fun _ => 1)
    simp only [mul_one] at e
    rw [← e, ← mass_add]
    congr 1
    funext d
    unfold f
    split <;> simp
  have lo := splitMass L
  have hi := splitMass U
  have hn : n ≤ U := by unfold U; omega
  have hm : m ≤ U := by unfold U; omega
  simp only [countAt_full U c n m _ hn hm, mass_total U c n m hn hm] at hi
  have := mass_mono (show L ≤ U by unfold U; omega) c n m (f := f) (g := f) fun _ => le_rfl
  omega

theorem pT_packed {c B K n m T : ℕ} (hB : c^(n+m) < B) (hT : T ≤ K) (L : ℕ) :
    pT (Fin c) n m T ≤
      (↑((∑ k ∈ range T, packed L c B K n m / B^k % B) +
        (c^(n+m) - mass L c n m (fun _ => 1))) : ℝ) / (c:ℝ)^(n+m) := by
  rw [pT_num, Fintype.card_fin, sum_congr rfl fun k hk =>
    packed_digit hB (lt_of_lt_of_le (mem_range.mp hk) hT) L]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cdf_mass L c n m T)) (by positivity)

/-- Recover a cumulative count using two remainders, without scanning digits. -/
theorem packed_prefix {c B K n m T : ℕ} (hB : c^(n+m)+1 < B) (hT : T ≤ K) (L : ℕ) :
    packed L c B K n m % B^T % (B-1) = ∑ k ∈ range T, countAt L c n m k := by
  have cut : packed L c B K n m ≡ packed L c B T n m [MOD B^T] := by
    unfold packed
    apply mass_mod
    intro d
    split_ifs with h1 h2
    · exact Nat.ModEq.refl _
    · exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow B (by omega))
    · omega
    · exact Nat.ModEq.refl _
  have lt : packed L c B T n m < B^T := by
    rw [packed_digits]
    exact sum_lt B _ (countAt_lt (by omega : c^(n+m) < B) L) T
  have hb : B ≡ 1 [MOD B-1] := ((Nat.modEq_iff_dvd' (show 1 ≤ B by omega)).mpr dvd_rfl).symm
  have hd : packed L c B T n m ≡
      mass L c n m (fun d => if d < T then 1 else 0) [MOD B-1] := by
    unfold packed
    apply mass_mod
    intro d
    split
    · simpa only [one_pow] using hb.pow d
    · exact Nat.ModEq.refl _
  have h := mass_le L c n m (f := fun d => if d < T then 1 else 0) (by intro d; split <;> simp)
  have he := mass_cut L c n m T (fun _ => 1)
  simp only [mul_one] at he
  unfold Nat.ModEq at cut hd
  rw [cut, Nat.mod_eq_of_lt lt, hd, Nat.mod_eq_of_lt (h.trans_lt (by omega)), he]

theorem cdfBound_sound {c bits K n m T scale upper L : ℕ}
    (hc : 0 < c) (hs : 0 < scale) (hB : c^(n+m)+1 < 2^bits) (hT : T ≤ K)
    (ok : cdfBound bits T (packed L c (2^bits) K n m) (c^(n+m))
      (mass L c n m (fun _ => 1)) scale upper = true) :
    pT (Fin c) n m T ≤ (upper:ℝ) / scale := by
  have h := Nat.le_of_ble_eq_true ok
  rw [lowD_eq (s := bits) rfl, packed_prefix hB hT L] at h
  have e := (Nat.mul_le_mul_right scale (cdf_mass L c n m T)).trans h
  rw [pT_num, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast e

namespace Triangle

variable {L c bits K n m : ℕ} {r : Rows} {a : List ℕ}

/-- Only the lower triangle is stored. The first index counts complete lines,
and the second counts completed columns of the current line. -/
def Valid (L c bits K n : ℕ) (r : Rows) : Prop :=
  ∀ x < n, n ≤ x + (L+1) → ∀ y ≤ x, (r.getD (n-1-x) []).getD (x-y) 0 = packed L c (2^bits) K x y

def Partial (L c bits K n m : ℕ) (a : List ℕ) : Prop :=
  ∀ y < m, a.getD (m-1-y) 0 = packed L c (2^bits) K n y

lemma prior_eq (hr : Valid L c bits K n r) (ha : Partial L c bits K n m a)
    (hm : m ≤ n) {i j : ℕ} (hil : i ≤ L) (hi : i ≤ n) (hj : j ≤ m) (h : i+j ≠ 0) :
    prior r a n m (n-i) (m-j) = packed L c (2^bits) K (n-i) (m-j) := by
  let x := max (n-i) (m-j)
  let y := min (n-i) (m-j)
  have e : packed L c (2^bits) K (n-i) (m-j) = packed L c (2^bits) K x y := by
    unfold x y
    rcases le_total (m-j) (n-i) with h'|h'
    · rw [max_eq_left h', min_eq_right h']
    · rw [max_eq_right h', min_eq_left h']
      exact mass_swap _ _ _ _ _
  rw [e]
  change (bif Nat.beq x n then _ else _) = _
  by_cases hx : x = n
  · rw [Nat.beq_eq.mpr hx, cond_true, hx]
    exact ha y (by unfold x at hx; unfold y; omega)
  · rw [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hx), cond_false]
    exact hr x (by unfold x at *; omega) (by unfold x; omega) y (by unfold x y; omega)

lemma total_eq (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, sum_range_succ]

private lemma term_eq (w p : ℕ) :
    ((bif Nat.beq w 0 then 0 else w * p : ℕ) : ℤ) = (w:ℤ) * p := by
  by_cases h : w = 0
  · simp [h]
  · rw [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h), cond_false]
    push_cast
    rfl

private lemma trim {N : ℕ} (f : ℕ → ℤ) (h : ∀ i, N < i → f i = 0) :
    ∑ i ∈ range (min L N + 1), f i = ∑ i ∈ range (L + 1), f i := by
  apply sum_subset (range_subset_range.mpr (by omega))
  intro i hi hx
  simp only [mem_range] at hi hx
  exact h i (by omega)

lemma parts_eq (hr : Valid L c bits K n r) (ha : Partial L c bits K n m a)
    (hm : m ≤ n) (hB : c^(n+m) < 2^bits) :
    (part L c bits K n m r a true : ℤ) - part L c bits K n m r a false =
      ((n:ℤ)+m) * packed L c (2^bits) K n m := by
  rw [packed_signed hB]
  symm
  rw [← trim (N := n) _ (by
    intro i hi
    simp [Nat.choose_eq_zero_of_lt hi])]
  simp only [part, total_eq, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← trim (N := m) _ (by
    intro j hj
    simp [Nat.choose_eq_zero_of_lt hj])]
  refine sum_congr rfl fun j hj => ?_
  have hi' : i ≤ n := by simp only [mem_range] at hi; omega
  have hj' : j ≤ m := by simp only [mem_range] at hj; omega
  by_cases h : i+j = 0
  · simp [h]
  rw [if_neg h]
  simp only [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h), Bool.false_or,
    cond_true, cond_false]
  by_cases hk : K ≤ i*j
  · have e := Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (pow_dvd_pow (2^bits) hk)
        (packed L c (2^bits) K (n-i) (m-j)))
    simp only [Nat.ble_eq.mpr hk, Bool.or_true, cond_true, e, Nat.cast_zero, mul_zero, sub_zero]
  have shift (x y : ℕ) : Nat.shiftLeft x y = x * 2^y := Nat.shiftLeft_eq x y
  simp only [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hk), Bool.or_false,
    prior_eq hr ha hm (by simp only [mem_range] at hi; omega : i ≤ L) hi' hj' h, lowD_eq (s := bits) rfl, shift,
    pow_mul, mul_comm (packed L c (2^bits) K (n-i) (m-j)), binom,
    ← Nat.choose_eq_factorial_div_factorial hi', ← Nat.choose_eq_factorial_div_factorial hj']
  simp only [mul_assoc]
  rw [term_eq, term_eq, ← sub_mul]
  have hw (x y : ℕ) : ((x-y:ℕ):ℤ) - (y-x:ℕ) = (x:ℤ) - y := by omega
  rw [hw]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem cell_eq (hr : Valid L c bits K n r) (ha : Partial L c bits K n m a)
    (hm : m ≤ n) (hB : c^(n+m) < 2^bits) (hK : 0 < K) :
    cell L c bits K n m r a = packed L c (2^bits) K n m := by
  unfold cell
  by_cases hz : n+m = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
    simp [packed, mass_origin, hK]
  rw [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hz), cond_false]
  have h := parts_eq hr ha hm hB
  have e : part L c bits K n m r a true =
      (n+m) * packed L c (2^bits) K n m + part L c bits K n m r a false := by
    exact_mod_cast sub_eq_iff_eq_add.mp h
  rw [e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hz)]

theorem line_valid (hr : Valid L c bits K n r) (hc : 0 < c)
    (hB : c^(n+n) < 2^bits) (hK : 0 < K) (hm : m ≤ n+1) :
    Partial L c bits K n m (line L c bits K n r m) := by
  induction m with
  | zero => intro y hy; omega
  | succ m ih =>
    have ha := ih (by omega)
    intro y hy
    rw [line]
    by_cases h : y = m
    · subst y
      simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
      exact cell_eq hr ha (by omega)
        ((Nat.pow_le_pow_right hc (by omega : n+m ≤ n+n)).trans_lt hB) hK
    rw [show m+1-1-y = m-1-y+1 by omega, List.getD_cons_succ]
    exact ha y (by omega)

theorem chunk_valid {h : ℕ} (hr : Valid L c bits K n r) (hc : 0 < c)
    (hB : c^((n+h-1)+(n+h-1)) < 2^bits) (hK : 0 < K) :
    Valid L c bits K (n+h) (chunk L c bits K n r h) := by
  induction h with
  | zero => exact hr
  | succ h ih =>
    have b : c^((n+h)+(n+h)) < 2^bits := by simpa [← Nat.add_assoc] using hB
    have old := ih ((Nat.pow_le_pow_right hc (by omega : n+h-1+(n+h-1) ≤ n+h+(n+h))).trans_lt b)
    intro x hx hl y hy
    rw [chunk]
    by_cases e : x = n+h
    · subst x
      rw [show n+(h+1)-1-(n+h) = 0 by omega, List.getD_cons_zero]
      exact line_valid old hc b hK le_rfl y (by omega)
    rw [show n+(h+1)-1-x = n+h-1-x+1 by omega, List.getD_cons_succ]
    exact old x (by omega) (by omega) y hy

/-- At each chunk boundary it suffices to retain the last L+1 lines. -/
theorem Valid.take (hr : Valid L c bits K n r) : Valid L c bits K n (r.take (L+1)) := by
  intro x hx hl y hy
  rw [List.getD_eq_getElem?_getD (l := r.take _), List.getElem?_take_of_lt (by omega),
    ← List.getD_eq_getElem?_getD]
  exact hr x hx hl y hy

theorem start_valid (L c bits K : ℕ) : Valid L c bits K 0 [] := by
  intro x hx
  omega

lemma packed_side (hK : 0 < K) :
    packed L c (2^bits) K n 0 = side L c n := by
  unfold packed side
  induction c generalizing n with
  | zero => simp [mass, hK]
  | succ c ih =>
    simp only [mass_succ, bucketStep]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : j = 0
    · subst j; simpa using congrArg (fun x => n.choose i * x) (ih (n := n-i))
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]

lemma Valid.read {d : ℕ} (hr : Valid L c bits K (n+1) r)
    (hd : d ≤ n) (hl : d ≤ L) (hK : 0 < K) :
    (r.getD 0 []).getD d 0 = packed L c (2^bits) K n (n-d) ∧
    (r.getD 0 []).getD n 0 * (r.getD d []).getD (n-d) 0 =
      mass L c n (n-d) (fun _ => 1) := by
  have e := hr n (by omega) (by omega) (n-d) (by omega)
  have f := hr n (by omega) (by omega) 0 (by omega)
  have g := hr (n-d) (by omega) (by omega) 0 (by omega)
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, Nat.sub_sub_self hd] at e f g
  rw [packed_side hK] at f g
  rw [mass_factor, f, g]
  exact ⟨e, rfl⟩

theorem test_sound {d T scale upper : ℕ} (hr : Valid L c bits K (n+1) r)
    (hc : 0 < c) (hs : 0 < scale) (hB : c^(n+(n-d))+1 < 2^bits)
    (hd : d ≤ n) (hl : d ≤ L) (hK : 0 < K) (hT : T ≤ K)
    (ok : test c bits n d T scale upper r = true) :
    pT (Fin c) n (n-d) T ≤ (upper:ℝ) / scale := by
  apply cdfBound_sound (L := L) hc hs hB hT
  obtain ⟨e, f⟩ := hr.read hd hl hK
  rw [← e, ← f]
  exact ok

lemma scan32_sound (bits den : ℕ) : ∀ k p a row, scan32 bits den k p a row = true →
    ∀ i < k, (a + ∑ j ∈ range (i+1), p / (2^bits)^j % 2^bits) * 2^32 ≤
      entry row i * den
  | 0, _, _, _, _, _, h => by omega
  | k+1, p, a, row, h, i, hi => by
    rw [scan32, Bool.and_eq_true] at h
    have land : Nat.land p (2^bits-1) = p % 2^bits := Nat.and_two_pow_sub_one_eq_mod p _
    have shift (x y : ℕ) : Nat.shiftRight x y = x / 2^y := Nat.shiftRight_eq_div_pow x y
    cases i with
    | zero => simpa [land, entry] using Nat.le_of_ble_eq_true h.1
    | succ i =>
      have e := scan32_sound bits den k _ _ _ h.2 i (by omega)
      simp only [entry, shift, land, Nat.div_div_eq_div_mul, ← pow_succ'] at e
      rw [sum_range_succ']
      rw [pow_zero, Nat.div_one, add_comm _ (p % 2^bits), ← add_assoc]
      exact e

/-- All thresholds of a supplied 33-bit-digit row, in a single pass. -/
theorem check32_sound {d row : ℕ} (hr : Valid L c bits K (n+1) r)
    (hc : 0 < c) (hB : c^(n+(n-d)) < 2^bits)
    (hd : d ≤ n) (hl : d ≤ L) (hK : 0 < K)
    (ok : check32 c bits K n d row r = true) (i : ℕ) (hi : i < K) :
    pT (Fin c) n (n-d) (i+1) ≤ (entry row i : ℝ) / 2^32 := by
  obtain ⟨e,f⟩ := hr.read hd hl hK
  unfold check32 at ok
  simp only [e,f] at ok
  have h := scan32_sound _ _ _ _ _ _ ok i hi
  rw [add_comm] at h
  refine (pT_packed hB hi L).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- The CDF contract is independent of the recurrence, the load cap and the radix. -/
def Upper32 (c K n h : ℕ) (rows : List ℕ) : Prop :=
  ∀ t, 2*n < t → t ≤ 2*(n+h) → ∀ i < K,
    pT (Fin c) ((t+1)/2) (t/2) (i+1) ≤ (entry (rows.getD (t-2*n-1) 0) i : ℝ) / 2^32

theorem block_sound {h : ℕ} {rows : List ℕ} (hr : Valid L c bits K (n+1) r)
    (hc : 0 < c) (hB : c^(2*(n+h)) < 2^bits) (hL : 0 < L) (hK : 0 < K)
    (ok : block L c bits K n r rows h = true) : Upper32 c K n h rows := by
  induction h with
  | zero => intro t ht hb; omega
  | succ h ih =>
    simp only [block, Bool.and_eq_true] at ok
    have result : Valid L c bits K (n+h+1+1) (chunk L c bits K (n+1) r (h+1)) := by
      rw [show n+h+1+1 = n+1+(h+1) by omega]
      apply chunk_valid hr hc _ hK
      rwa [show n+1+(h+1)-1+(n+1+(h+1)-1) = 2*(n+(h+1)) by omega]
    intro t ht hb i hi
    by_cases h0 : t ≤ 2*(n+h)
    · apply ih _ ok.2 t ht h0 i hi
      exact (Nat.pow_le_pow_right hc (by omega : 2*(n+h) ≤ 2*(n+(h+1)))).trans_lt hB
    rw [show (t+1)/2 = n+h+1 by omega]
    by_cases ho : t = 2*(n+h)+1
    · rw [show t/2 = n+h+1-1 by omega, show t-2*n-1 = 2*h by omega]
      apply check32_sound result hc _ (by omega) hL hK ok.1.1 i hi
      exact (Nat.pow_le_pow_right hc (by omega : n+h+1+(n+h+1-1) ≤ 2*(n+(h+1)))).trans_lt hB
    rw [show t/2 = n+h+1-0 by omega, show t-2*n-1 = 2*h+1 by omega]
    apply check32_sound result hc _ (Nat.zero_le _) (Nat.zero_le _) hK ok.1.2 i hi
    rwa [show n+h+1+(n+h+1-0) = 2*(n+(h+1)) by omega]

theorem first_block {h : ℕ} {rows : List ℕ} (hc : 0 < c) (hB : c^(2*h) < 2^bits)
    (hL : 0 < L) (hK : 0 < K)
    (ok : block L c bits K 0 [[1]] rows h = true) : Upper32 c K 0 h rows := by
  refine block_sound ?_ hc (by simpa using hB) hL hK ok
  intro x hx _ y hy
  obtain rfl : x = 0 := by omega
  obtain rfl : y = 0 := by omega
  simp [packed, mass_origin, hK]

end Triangle

end ShrincsGolfCandidate.Match.Pair

namespace ShrincsGolfCandidate.Match.Pair.Cyclic
open Finset

lemma ones_eq {Y N : ℕ} (h : 1 < Y) :
    units Y N = ∑ i ∈ range N, Y^i := by
  have a : (∑ i ∈ range N, Y^i) * (Y-1) = Y^N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, Nat.mul_sub, mul_one, pow_succ]
      have h1 := Nat.pow_le_pow_right (by omega : 0 < Y) (Nat.le_succ n)
      rw [pow_succ] at h1
      have h2 := Nat.one_le_pow n Y h.le
      omega
  unfold units
  rw [← a,Nat.mul_div_cancel _ (by omega)]

lemma and_digit (x y b i : ℕ) :
    (x &&& y) / (2^b)^i % (2^b) =
      (x / (2^b)^i % (2^b)) &&& (y / (2^b)^i % (2^b)) := by
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

lemma read_mask {b N d i : ℕ} (hb : 0 < b) (hd : d ≤ b) (hi : i < N) :
    mask (2^b) N d / (2^b)^i % (2^b) = 2^d-1 := by
  have h : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  rw [mask, ones_eq h, mul_comm, mul_sum]
  exact dig_sum _ _ (fun _ => 2^d-1) (fun _ => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega) _ hi

lemma masked_digit (x f : ℕ) {b N d i : ℕ} (hb : 0 < b) (hd : d + f ≤ b) (hi : i < N) :
    ((x >>> f) &&& mask (2^b) N d) / (2^b)^i % (2^b) =
      x / (2^b)^i % (2^b) / 2^f % (2^d) := by
  rw [and_digit,read_mask hb (by omega) hi,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show d ≤ b by omega)),Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  have e : 2^f * 2^d ∣ 2^b := by rw [← pow_add]; apply pow_dvd_pow; omega
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x / (2^b)^i % (2^b)),
    Nat.mod_mod_of_dvd _ e]

lemma sum_digits (Y x : ℕ) (N : ℕ) :
    ∑ i ∈ range N, (x / Y^i % Y)*Y^i = x % Y^N := by
  induction N with
  | zero => simp [Nat.mod_one]
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    have h := Nat.mod_add_div (x % (Y^N * Y)) (Y^N)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self, mul_comm (Y^N)] at h
    exact h

theorem round_digit (x f : ℕ) {b N d i : ℕ} (hf : d + f ≤ b) (hd : d < b) (hi : i < N) :
    round (2^b) N d f x / (2^b)^i % (2^b) =
      x / (2^b)^i % (2^b) / 2^f % (2^d) + 1 := by
  have hb : 0 < b := by omega
  have hy : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  let a := (x >>> f) &&& mask (2^b) N d
  let v (k : ℕ) := x / (2^b)^k % (2^b) / 2^f % (2^d) + 1
  have hv (k : ℕ) : v k < 2^b :=
    lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.mod_lt _ (by positivity))) (Nat.pow_lt_pow_right (by decide) hd)
  have he : a % (2^b)^N + units (2^b) N = ∑ k ∈ range N, v k * (2^b)^k := by
    rw [← sum_digits _ _, ones_eq hy, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    unfold a v
    rw [masked_digit x f hb hf (mem_range.mp hk), add_mul,one_mul]
  change (a + _) / _ % _ = _
  rw [← dig_low _ _ _ _ hi, ← Nat.mod_add_mod, he,
      Nat.mod_eq_of_lt (sum_lt _ v hv _), dig_sum _ _ v hv _ hi]

def dig (Y x i : ℕ) := x / Y^i % Y

structure Small (Y N q x : ℕ) : Prop where
  size : x < Y^N
  val : ∀ i < N, dig Y x i ≤ q

variable {b f N x y q Y : ℕ}

lemma Small.expand (h : Small Y N q x) :
    x = ∑ i ∈ range N, dig Y x i * Y^i := by
  exact (Nat.mod_eq_of_lt h.size).symm.trans (sum_digits Y x N).symm

def coeff (N Y x y k : ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i+j=k then dig Y x i * dig Y y j else 0

lemma coeff_le (hx : Small Y N q x) (hy : Small Y N q y) (k : ℕ) :
    coeff N Y x y k ≤ N * (q*q) := by
  unfold coeff
  rw [show N * (q*q) = ∑ _i ∈ range N, q*q by simp]
  apply sum_le_sum
  intro i hi
  by_cases hk : k-i < N
  · rw [sum_eq_single (k-i) (fun j _ hj => if_neg (by omega)) (fun h => absurd (mem_range.mpr hk) h)]
    split
    · exact Nat.mul_le_mul (hx.val i (mem_range.mp hi)) (hy.val _ (by omega))
    · exact Nat.zero_le _
  · simp [sum_eq_zero (s:=range N) (f:=fun j => if i+j=k then dig Y x i * dig Y y j else 0) (by intro j hj; rw [mem_range] at hj; rw [if_neg (by omega)])]

lemma fold_eq (hx : Small (2^b) N q x) (hy : Small (2^b) N q y)
    (hb : 2*N*(q*q) < 2^b) :
    fold b N (x*y) = ∑ i ∈ range N,
      (coeff N (2^b) x y i + coeff N (2^b) x y (N+i)) * (2^b)^i := by
  have he : x*y = ∑ k ∈ range (2*N), coeff N (2^b) x y k * (2^b)^k := by
    conv_lhs => rw [hx.expand, hy.expand]
    exact mul_dig _ _ _ _
  have lt (i : ℕ) : coeff N (2^b) x y i < 2^b :=
    (coeff_le hx hy _).trans_lt (by rw [mul_assoc] at hb; omega)
  simp only [fold, lowD_eq (s:=b) rfl, highD_eq (s:=b) rfl, he, two_mul N,
    sum_range_add, pow_add, mul_left_comm (coeff _ _ _ _ _) ((2^b)^N), ← mul_sum,
    add_mul, sum_add_distrib]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity),
    Nat.mod_eq_of_lt (sum_lt _ _ lt _), Nat.div_eq_of_lt (sum_lt _ _ lt _), zero_add]

lemma safe_lt (h : safe b f N x y = true) (hf : f+f ≤ b) (hb : 0 < b) (i : ℕ) (hi : i < N) :
    dig (2^b) (fold b N (x*y)) i < 2^(f+f) := by
  have e := masked_digit (fold b N (x*y)) (f+f) (d:=b-(f+f)) hb (by omega) hi
  rw [show (fold b N (x*y) >>> (f+f)) &&& mask (2^b) N (b-(f+f)) = 0 from Nat.beq_eq.mp h,
    Nat.zero_div, Nat.zero_mod] at e
  have lt : dig (2^b) (fold b N (x*y)) i / 2^(f+f) < 2^(b-(f+f)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hf]
    exact Nat.mod_lt _ (by positivity)
  exact (Nat.div_eq_zero_iff.mp ((Nat.mod_eq_of_lt lt).symm.trans e.symm)).resolve_left (by positivity)

lemma small_mul (b f N x y : ℕ) (hf : f+f ≤ b) (hb : f < b) :
    Small (2^b) N (2^f) (mul b f N x y) := by
  constructor
  · have hy : 1 < 2^b := Nat.one_lt_two_pow (by omega)
    have h : ((fold b N (x*y)) >>> f) &&& mask (2^b) N f ≤ mask (2^b) N f := Nat.and_le_right
    refine lt_of_le_of_lt (Nat.add_le_add_right h _) ?_
    rw [mask, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by positivity : 0 < 2^f),
      ones_eq hy, mul_comm, mul_sum]
    exact sum_lt _ (fun _ => 2^f) (fun _ => Nat.pow_lt_pow_right (by decide) hb) _
  · intro i hi
    rw [mul, dig, round_digit _ _ hf hb hi]
    exact Nat.mod_lt _ (by positivity)

lemma product_le (hx : Small (2^b) N (2^f) x) (hy : Small (2^b) N (2^f) y)
    (hb : 2*N*(2^f*2^f) < 2^b) (hf : f+f ≤ b) (hlt : f < b)
    (ok : safe b f N x y = true) (i : ℕ) (hi : i < N) :
    coeff N (2^b) x y i + coeff N (2^b) x y (N+i) ≤
      dig (2^b) (mul b f N x y) i * 2^f := by
  have bound (j : ℕ) : coeff N (2^b) x y j + coeff N (2^b) x y (N+j) < 2^b := by
    have := coeff_le hx hy j
    have := coeff_le hx hy (N+j)
    rw [mul_assoc] at hb; omega
  have he : dig (2^b) (fold b N (x*y)) i =
      coeff N (2^b) x y i + coeff N (2^b) x y (N+i) := by
    rw [dig, fold_eq hx hy hb, dig_sum _ _ _ bound _ hi]
  rw [← he, mul]; conv_rhs => lhs; rw [dig,round_digit _ _ hf hlt hi]
  have lt : dig (2^b) (fold b N (x*y)) i / 2^f < 2^f := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact safe_lt ok hf (by omega) i hi
  unfold dig at *
  rw [Nat.mod_eq_of_lt lt]
  rw [mul_comm _ (2^f)]
  exact (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^f)).le

namespace Grid
variable (p : Grid)

noncomputable def wt (c i j : ℕ) : ℝ :=
  ((p.a:ℝ)^(i+j)*p.H^c) / ((p.d:ℝ)^(i+j)*p.D^c*i.factorial*j.factorial)

noncomputable section

/-- Weighted independent buckets, acting on a nonnegative test function.
The starting exponent u can include earlier buckets. -/
def walk : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, g, u => g u
  | c+1, g, u => ∑ i ∈ range (p.L+1), ∑ j ∈ range (p.L+1),
      p.wt 1 i j * walk c g (u+p.idx i j (i*j))

def pay (x : ℕ) (g : ℕ → ℝ) (u : ℕ) :=
  ∑ i ∈ range p.size, (dig (2^p.b) x i : ℝ) * g (u+i)

/-- Domination holds against every nonnegative periodic test, including
the result of any further number of steps. -/
structure Major (c x : ℕ) : Prop where
  small : Small (2^p.b) p.size (2^p.f) x
  upper : ∀ g : ℕ → ℝ, (∀ u, 0 ≤ g u) → (∀ u, g (u+p.size) = g u) →
    ∀ u, 2^p.f * p.walk c g u ≤ p.pay x g u

variable {p} {g : ℕ → ℝ} {a c : ℕ}

lemma walk_nonneg (hg : ∀ u, 0 ≤ g u) (c u : ℕ) : 0 ≤ p.walk c g u := by
  induction c generalizing u with
  | zero => exact hg u
  | succ c ih =>
    rw [walk]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (by unfold wt; positivity) (ih _)

lemma walk_period (hg : ∀ u, g (u+p.size) = g u) (c u : ℕ) :
    p.walk c g (u+p.size) = p.walk c g u := by
  induction c generalizing u with
  | zero => exact hg u
  | succ c ih =>
    rw [walk, walk]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [add_right_comm, ih]

lemma walk_add (p : Grid) (a c : ℕ) (g : ℕ → ℝ) : p.walk (a+c) g = p.walk c (p.walk a g) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    funext u
    rw [← add_assoc, walk, walk, ih]

lemma pay_pay (hp : ∀ u, g (u+p.size) = g u) (x y u : ℕ) :
    p.pay x (p.pay y g) u =
      ∑ i ∈ range p.size, ((coeff p.size (2^p.b) x y i + coeff p.size (2^p.b) x y (p.size+i) : ℕ) : ℝ) *
        g (u+i) := by
  let h (i : ℕ) := (coeff p.size (2^p.b) x y i : ℝ) * g (u+i)
  have he : p.pay x (p.pay y g) u = ∑ i ∈ range (2*p.size), h i := by
    simp only [pay, h, coeff, Nat.cast_sum, mul_sum, sum_mul]
    rw [sum_comm (s:=range (2*p.size))]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm (s:=range (2*p.size))]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    rw [sum_eq_single (i+j) (fun k _ hk => by simp [Ne.symm hk])
      (fun h => absurd (mem_range.mpr (by omega)) h), if_pos rfl, Nat.cast_mul, mul_assoc,
      add_assoc]
  rw [he, two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [h, Nat.cast_add, add_mul, ← add_assoc]
  rw [add_right_comm u p.size i, hp]

structure Fits (p : Grid) : Prop where
  space : 2*p.size*(2^p.f*2^p.f) < 2^p.b
  width : p.f+p.f ≤ p.b
  bits : p.f < p.b

theorem Major.mul (hx : p.Major c x) (hy : p.Major a y) (hf : p.Fits)
    (ok : safe p.b p.f p.size x y = true) :
    p.Major (a+c) (Cyclic.mul p.b p.f p.size x y) := by
  refine ⟨small_mul _ _ _ _ _ hf.width hf.bits, fun g hg hp u => ?_⟩
  have hh := hx.upper _ (walk_nonneg hg a) (walk_period hp a) u
  rw [walk_add]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^p.f)
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  calc
    _ ≤ p.pay x (p.pay y g) u := by
      rw [pay, mul_sum, pay]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hy.upper g hg hp _) (by positivity)
    _ ≤ _ := by
      rw [pay_pay hp, pay, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc, mul_comm ((2:ℝ)^p.f)]
      apply mul_le_mul_of_nonneg_right _ (hg _)
      exact_mod_cast product_le hx.small hy.small hf.space hf.width hf.bits ok i (mem_range.mp hi)

lemma wt_step (p : Grid) {i j n m : ℕ} (hi : i ≤ n) (hj : j ≤ m) (c : ℕ) :
    p.wt (c+1) n m * n.choose i * m.choose j =
      p.wt 1 i j * p.wt c (n-i) (m-j) := by
  have hc (n i : ℕ) (h : i ≤ n) : (n.choose i : ℝ) =
      (n.factorial:ℝ) / (i.factorial * ((n-i).factorial:ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  unfold wt
  rw [hc _ _ hi, hc _ _ hj, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    show (p.a:ℝ)^(i+j)*p.H^1*((p.a:ℝ)^(n-i+(m-j))*p.H^c) =
      (p.a:ℝ)^(n+m)*p.H^(c+1) by
        rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_comm 1 c,
          show i+j+(n-i+(m-j)) = n+m by omega]]
  have h : (p.d:ℝ)^(n+m) = (p.d:ℝ)^(i+j) * (p.d:ℝ)^(n-i+(m-j)) := by
    rw [← pow_add, show i+j+(n-i+(m-j)) = n+m by omega]
  rw [h, pow_succ (p.D:ℝ), pow_one (p.D:ℝ)]
  rw [show (p.a:ℝ)^(n+m)*p.H^(c+1)*n.factorial*m.factorial =
      (p.a:ℝ)^(n+m)*p.H^(c+1)*(n.factorial*m.factorial) by ring]
  conv_rhs => rw [← mul_div_mul_right _ _ (by positivity : (n.factorial:ℝ)*m.factorial ≠ 0)]
  congr 1; ring

lemma walk_lower (hg : ∀ u, 0 ≤ g u) (c n m k u : ℕ) :
    p.wt c n m * countAt p.L c n m k * g (u+p.idx n m k) ≤ p.walk c g u := by
  induction c generalizing n m k u with
  | zero =>
    by_cases h : n+m = 0 ∧ k = 0
    · obtain ⟨rfl,rfl,rfl⟩ : n = 0 ∧ m = 0 ∧ k = 0 := by omega
      simp [wt, countAt, mass, idx, walk]
    · have he : countAt p.L 0 n m k = 0 := by
        unfold countAt
        simp only [mass]
        split_ifs <;> first | rfl | omega
      simpa [he,walk] using hg u
  | succ c ih =>
    rw [walk, countAt, mass_succ, bucketStep]
    simp only [Nat.cast_sum, mul_sum, sum_mul, mul_one]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ p.wt 1 i j * p.walk c g (u+p.idx i j (i*j)) :=
      mul_nonneg (by unfold wt; positivity) (walk_nonneg hg _ _)
    by_cases hi : i ≤ n
    · by_cases hj : j ≤ m
      · by_cases hk : i*j ≤ k
        · have e : (fun d => if i*j+d=k then 1 else 0 : ℕ → ℕ) =
              (fun d => if d=k-i*j then 1 else 0) := by
            funext d; split_ifs <;> first | rfl | omega
          rw [e, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc, wt_step p hi hj,
            mul_assoc (p.wt 1 i j), mul_assoc (p.wt 1 i j),
            show u+p.idx n m k = u+p.idx i j (i*j)+p.idx (n-i) (m-j) (k-i*j) by
              unfold idx
              rw [add_assoc u, add_add_add_comm _ (i*j), ← add_mul,
                add_add_add_comm (p.M*i) j, ← mul_add, Nat.add_sub_of_le hi,
                Nat.add_sub_of_le hj, Nat.add_sub_of_le hk]]
          exact mul_le_mul_of_nonneg_left (ih _ _ _ _) (by unfold wt; positivity)
        · have e : (fun d => if i*j+d=k then 1 else 0 : ℕ → ℕ) = (fun _ => 0) := by
            funext d; rw [if_neg (by omega)]
          have hz := mass_cut p.L c (n-i) (m-j) 0 (fun _ => 0)
          simp at hz
          simpa only [e,hz,mul_zero,zero_mul,Nat.cast_zero] using h0
      · simpa [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)] using h0
    · simpa [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)] using h0

theorem Major.digit (hx : p.Major c x) (hN : 0 < p.size) (n m k : ℕ) :
    2^p.f * (p.wt c n m * countAt p.L c n m k) ≤
      (dig (2^p.b) x (p.idx n m k % p.size) : ℝ) := by
  let r := p.idx n m k % p.size
  let g (u : ℕ) : ℝ := if u % p.size = r then 1 else 0
  have hg (u : ℕ) : 0 ≤ g u := by unfold g; split <;> simp
  have hp (u : ℕ) : g (u+p.size) = g u := by simp [g]
  have h := (mul_le_mul_of_nonneg_left (walk_lower (p:=p) hg c n m k 0)
    (by positivity : (0:ℝ) ≤ 2^p.f)).trans (hx.upper g hg hp 0)
  rw [zero_add, show g (p.idx n m k) = 1 from if_pos rfl, mul_one, pay,
    sum_eq_single_of_mem r (mem_range.mpr (Nat.mod_lt _ hN)) (by
      intro i hi he
      simp [g, Nat.mod_eq_of_lt (mem_range.mp hi), he]), zero_add,
    show g r = 1 from if_pos (Nat.mod_eq_of_lt (Nat.mod_lt _ hN)), mul_one] at h
  exact h

end

structure Start (p : Grid) : Prop where
  fits : p.Fits
  len : p.L < p.M
  degree : p.L*p.L < p.K
  fuel : p.L+1 ≤ 2^6
  hd : 0 < p.d
  hD : 0 < p.D
  checks : p.checkBase = true

variable {p : Grid} {i j : ℕ}

lemma Start.lt (h : p.Start) (hi : i ≤ p.L) (hj : j ≤ p.L) :
    p.idx i j (i*j) < p.size := by
  have a : p.M*i+j < p.M*p.M := by
    have := h.len
    have hm := Nat.mul_le_mul_left p.M (by omega : i+1 ≤ p.M)
    rw [Nat.mul_succ] at hm; omega
  have hh := Nat.mul_le_mul_right p.K a
  rw [Nat.succ_mul] at hh
  have := (Nat.mul_le_mul hi hj).trans_lt h.degree
  unfold idx size; omega

lemma Start.unique {k : ℕ} (h : p.Start) (hi : i ≤ p.L) (hj : j ≤ p.L)
    (he : p.idx i j (i*j) = k) : i = k / p.K / p.M ∧ j = k / p.K % p.M := by
  have hK := (Nat.mul_le_mul hi hj).trans_lt h.degree
  have hM := h.len
  subst k
  rw [idx, add_comm, mul_comm _ p.K, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hK, zero_add, add_comm, Nat.add_mul_div_left _ _ (by omega),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega : j < p.M),
    Nat.mod_eq_of_lt (by omega : j < p.M), zero_add]
  exact ⟨rfl,rfl⟩

def seed (p : Grid) (k : ℕ) := ∑ i ∈ range (p.L+1), ∑ j ∈ range (p.L+1),
  if p.idx i j (i*j) = k then p.entry i j else 0

lemma Start.bound (h : p.Start) (k : ℕ) : p.seed k ≤ 2^p.f := by
  have ok := h.checks
  simp only [checkBase, List.all_eq_true, List.mem_range, Nat.ble_eq] at ok
  let a := k / p.K / p.M
  let b := k / p.K % p.M
  have out (i : ℕ) (hi : i ∈ range (p.L+1)) (hne : i ≠ a) :
      ∑ j ∈ range (p.L+1), (if p.idx i j (i*j) = k then p.entry i j else 0) = 0 := by
    refine sum_eq_zero fun j hj => if_neg fun he => hne (h.unique
      (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) he).1
  by_cases ha : a ∈ range (p.L+1)
  · rw [seed, sum_eq_single_of_mem a ha out]
    have rest (j : ℕ) (hj : j ∈ range (p.L+1)) (hne : j ≠ b) :
        (if p.idx a j (a*j) = k then p.entry a j else 0) = 0 :=
      if_neg fun he => hne (h.unique (Nat.le_of_lt_succ (mem_range.mp ha))
        (Nat.le_of_lt_succ (mem_range.mp hj)) he).2
    by_cases hb : b ∈ range (p.L+1)
    · rw [sum_eq_single_of_mem b hb rest]
      split
      · exact ok a (mem_range.mp ha) b (mem_range.mp hb)
      · exact Nat.zero_le _
    · rw [sum_eq_zero fun j hj => rest j hj (by rintro rfl; contradiction)]
      exact Nat.zero_le _
  · rw [seed, sum_eq_zero fun i hi => out i hi (by rintro rfl; contradiction)]
    exact Nat.zero_le _

lemma Start.sum (h : p.Start) {R : Type} [Semiring R] (g : ℕ → R) :
    ∑ k ∈ range p.size, (p.seed k : R) * g k =
      ∑ i ∈ range (p.L+1), ∑ j ∈ range (p.L+1), (p.entry i j : R) * g (p.idx i j (i*j)) := by
  simp only [seed, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem _ (mem_range.mpr (h.lt (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)))) (fun _ _ he => by simp [Ne.symm he]), if_pos rfl]

lemma Start.base_eq (h : p.Start) :
    p.base = ∑ k ∈ range p.size, p.seed k * (2^p.b)^k := by
  have hs := h.sum (fun k => (2^p.b)^k)
  simp only [Nat.cast_id] at hs
  rw [hs]
  simp only [base, bld_eq _ _ _ _ _ (Nat.succ_pos p.L) h.fuel, zero_add, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [idx, add_mul, pow_add, pow_add, ← pow_mul (2^p.b), ← pow_mul (2^p.b), mul_comm p.K j,
    show p.M*p.K*i = p.M*i*p.K by ring]
  ring

theorem Start.major (h : p.Start) : p.Major 1 p.base := by
  have hlt (k : ℕ) := (h.bound k).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h.fits.bits)
  have he (k : ℕ) (hk : k < p.size) : dig (2^p.b) p.base k = p.seed k := by
    rw [dig,h.base_eq,dig_sum _ _ _ hlt _ hk]
  refine ⟨⟨by rw [h.base_eq]; exact sum_lt _ _ hlt _, fun i hi => (he i hi).trans_le (h.bound i)⟩,
    fun g hg _ u => ?_⟩
  rw [pay,sum_congr rfl (g:=fun k => (p.seed k : ℝ)*g (u+k))
    (fun k hk => by rw [he k (mem_range.mp hk)]), h.sum (fun k => g (u+k)), walk, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [walk, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hg _)
  have hd := h.hd
  have hD := h.hD
  rw [wt,pow_one,pow_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold entry
  exact_mod_cast (Nat.lt_mul_div_succ (2^p.f*(p.a^(i+j)*p.H))
    (by positivity : 0 < p.d^(i+j)*p.D*i.factorial*j.factorial)).le.trans_eq (mul_comm _ _)

variable {c n m k : ℕ}

theorem Major.count_le (hx : p.Major c x) (hN : 0 < p.size) (n m k : ℕ) :
    p.den c n m * countAt p.L c n m k ≤
      dig (2^p.b) x (p.idx n m k % p.size) * c^(n+m) := by
  let r := p.d^(n+m)*p.D^c*n.factorial*m.factorial
  by_cases hr : r = 0
  · simp [den,show p.d^(n+m)*p.D^c*n.factorial*m.factorial = 0 from hr]
  have h := hx.digit hN n m k
  rw [wt, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by
    exact_mod_cast Nat.pos_of_ne_zero hr)] at h
  have he : 2^p.f * (p.a^(n+m)*p.H^c*countAt p.L c n m k) ≤
      dig (2^p.b) x (p.idx n m k % p.size) * r := by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hr)
  calc
    _ = p.den c n m * r * countAt p.L c n m k := by ring
    _ ≤ 2^p.f * (p.a^(n+m)*p.H^c) * c^(n+m) * countAt p.L c n m k :=
      Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = 2^p.f * (p.a^(n+m)*p.H^c*countAt p.L c n m k) * c^(n+m) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ he).trans_eq (by ring)

lemma window_digit (p : Grid) (x n m : ℕ) {K k : ℕ} (hk : k < K) (hK : K ≤ p.K)
    (hN : 0 < p.size) :
    p.window x K n m / (2^p.b)^k % (2^p.b) = dig (2^p.b) x (p.idx n m k % p.size) := by
  have hm : 0 < p.M*p.M := Nat.pos_of_mul_pos_right hN
  have lt : p.startAt n m + k < p.size := by
    have := Nat.mul_le_mul_right p.K (Nat.mod_lt (p.M*n+m) hm)
    rw [Nat.succ_mul] at this
    unfold startAt size; omega
  have he : p.idx n m k % p.size = p.startAt n m + k := by
    unfold idx size
    rw [← Nat.mod_add_mod, Nat.mul_mod_mul_right]
    exact Nat.mod_eq_of_lt lt
  let step := p.size / 8 + 1
  have hr : p.startAt n m % step + k < step + K := Nat.add_lt_add
    (Nat.mod_lt _ (Nat.succ_pos _)) hk
  unfold window slice
  dsimp only
  rw [lowD_eq (s:=p.b) rfl, highD_eq (s:=p.b) rfl, dig_low _ _ _ _ hk,
    dig_high, lowD_eq (s:=p.b) rfl, dig_low _ _ _ _ hr, highD_eq (s:=p.b) rfl,
    dig_high, ← add_assoc, Nat.div_add_mod, dig, he]

end Grid

variable {L c n m : ℕ}

lemma sideParts_eq {r : List ℕ} (hr : ∀ i ≤ n, r.getD i 0 = side L c (n-i)) :
    (sidePart L c (n+1) r true : ℤ) - sidePart L c (n+1) r false =
      ((n+1:ℕ):ℤ) * side L c (n+1) := by
  rw [side_signed, sum_range_succ']
  simp only [sidePart, Triangle.total_eq, Nat.cast_sum, ← sum_sub_distrib,
    Nat.succ_ne_zero, if_false, if_true, add_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ n
  · rw [hr i hi, Triangle.binom, ← Nat.choose_eq_factorial_div_factorial (Nat.succ_le_succ hi),
      Nat.add_sub_add_right]
    simp only [cond_true, cond_false, Nat.cast_mul, ← sub_mul]
    have hw (x y : ℕ) : ((x-y:ℕ):ℤ) - (y-x:ℕ) = (x:ℤ) - y := by omega
    rw [hw]; push_cast; ring
  · have hlt : n+1 < i+1 := by omega
    have e : Triangle.binom (n+1) (i+1) = 0 := by
      unfold Triangle.binom
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.factorial_zero, mul_one]
      exact Nat.div_eq_of_lt ((Nat.factorial_lt (by omega)).mpr hlt)
    simp [e, Nat.choose_eq_zero_of_lt hlt]

lemma sides_get (L c n : ℕ) : ∀ i ≤ n, (sides L c n).getD i 0 = side L c (n-i) := by
  induction n with
  | zero => intro i hi; simp [sides, Nat.eq_zero_of_le_zero hi, side, mass_origin]
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      have e : sidePart L c (n+1) (sides L c n) true =
          (n+1) * side L c (n+1) + sidePart L c (n+1) (sides L c n) false := by
        exact_mod_cast sub_eq_iff_eq_add.mp (sideParts_eq ih)
      rw [sides, List.getD_cons_zero, e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega),
        Nat.sub_zero]
    | succ i =>
      rw [sides, List.getD_cons_succ, Nat.add_sub_add_right]
      exact ih i (by omega)

namespace Grid

variable {p : Grid} {a : Tree} {K z h row : ℕ}

theorem value_major (start : p.Start) (ok : p.valid a = true) :
    p.Major a.count (p.value a) := by
  induction a with
  | one => exact start.major
  | add a b ia ib =>
    simp only [valid, Bool.and_eq_true] at ok
    exact (ia ok.1.1).mul (ib ok.1.2) start.fits ok.2

private lemma sum_bound {d t e u v l a : ℕ} (ht : 0 < t) (hd : 0 < d)
    (hu : d * u ≤ v * t) (hl : l*d/t+1 = a) (ha : (a+v)*2^32 ≤ e*d) :
    (u+l)*2^32 ≤ e*t := by
  have hh : l*d ≤ a*t := (Nat.lt_mul_div_succ _ ht).le.trans_eq (by rw [hl,mul_comm])
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (l*d+d*u)*2^32 := by ring
    _ ≤ (a*t+v*t)*2^32 := Nat.mul_le_mul_right _ (Nat.add_le_add hh hu)
    _ = (a+v)*2^32*t := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ha).trans_eq (by ring)

theorem check_sound (hx : p.Major c x) (hN : 0 < p.size) (hc : 0 < c)
    (hn : n ≤ z) (hm : m ≤ z) (hK : K ≤ p.K)
    (ok : p.check c x K z n m row (sides p.L c z) = true) (i : ℕ) (hi : i < K) :
    pT (Fin c) n m (i+1) ≤ (Triangle.entry row i : ℝ) / 2^32 := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, sides_get _ _ z _ (Nat.sub_le z n),
    sides_get _ _ z _ (Nat.sub_le z m), Nat.sub_sub_self hn, Nat.sub_sub_self hm,
    ← mass_factor] at ok
  have hh := Triangle.scan32_sound _ _ _ _ _ _ ok.2 i hi
  rw [pT_num, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := cdf_mass p.L c n m (i+1)
  suffices (∑ k ∈ range (i+1), num (Fin c) n m k) * 2^32 ≤
      Triangle.entry row i * c^(n+m) by exact_mod_cast this
  refine (Nat.mul_le_mul_right _ he).trans (sum_bound (by positivity) ok.1 ?_ rfl hh)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [window_digit _ _ _ _ ((mem_range.mp hj).trans_le hi) hK hN]
  exact hx.count_le hN _ _ _

theorem checks_sound {rows : List ℕ} (hx : p.Major c x) (hN : 0 < p.size)
    (hc : 0 < c) (hK : K ≤ p.K) (hz : n+h ≤ z)
    (ok : p.checks c x K z n (sides p.L c z) rows h = true) :
    Triangle.Upper32 c K n h rows := by
  induction h with
  | zero => intro t ht hb; omega
  | succ h ih =>
    simp only [checks, Bool.and_eq_true] at ok
    intro t ht hb i hi
    by_cases h0 : t ≤ 2*(n+h)
    · exact ih (by omega) ok.2 t ht h0 i hi
    rw [show (t+1)/2 = n+h+1 by omega]
    by_cases h1 : t = 2*(n+h)+1
    · rw [show t/2 = n+h by omega, show t-2*n-1 = 2*h by omega]
      exact check_sound hx hN hc (by omega) (by omega) hK ok.1.1 i hi
    rw [show t/2 = n+h+1 by omega, show t-2*n-1 = 2*h+1 by omega]
    exact check_sound hx hN hc (by omega) (by omega) hK ok.1.2 i hi

theorem block_sound {rows : List ℕ} (start : p.Start) (ha : a.count = c)
    (hN : 0 < p.size) (hc : 0 < c) (hK : K ≤ p.K)
    (ok : p.block a c K n h rows = true) : Triangle.Upper32 c K n h rows := by
  obtain ⟨hv,hr⟩ := Bool.and_eq_true_iff.mp ok
  have hx := value_major start hv
  rw [ha] at hx
  exact checks_sound hx hN hc hK le_rfl hr

end Grid
end ShrincsGolfCandidate.Match.Pair.Cyclic
