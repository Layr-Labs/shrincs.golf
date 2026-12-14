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

end ShrincsGolfCandidate.Match.Pair
