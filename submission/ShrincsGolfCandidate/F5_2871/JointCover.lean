import ShrincsGolfCandidate.F5_2871.JointNumerics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# S 2843 joint counter code: cover lemma, rank/unrank, per-unit exp bound ([joint])

- (ii) `rank` (through the sign table `jsWords`) and `unrank` (`jointList`, the verify table) with
  `unrank_rank`, `rank_unrank`, `rank_lt`, `unrank_ok`, and the byte/word views `juBytes_get`, `jsWords_get`.
- (i) `cover`: every counter vector outside `A` dominates an element of `minList`.
- (iii) `U_le_exp`: `U_l ≤ exp (2^18 * minAccept_l / 10^9)` for `U = [145, 209, 143, 430]`.
-/

namespace ShrincsGolfCandidate.F5_2871.JointCover

open ShrincsGolfCandidate.F5_2871.JointNumerics

/-! ### Generic prefix-sum / flatMap lemmas -/

/-- Prefix sums `c 0 + ... + c (n-1)`. -/
def pre (c : Nat → Nat) (n : Nat) : Nat := ((List.range n).map c).sum

theorem pre_succ (c : Nat → Nat) (n : Nat) : pre c (n + 1) = pre c n + c n := by
  simp [pre, List.range_succ, List.map_append, List.sum_append]

theorem pre_mono (c : Nat → Nat) {i j : Nat} (h : i ≤ j) : pre c i ≤ pre c j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [pre_succ]; omega
    · have : i = j + 1 := by omega
      subst this; exact Nat.le_refl _

theorem length_flat {α : Type} (f : Nat → List α) (c : Nat → Nat) (hlen : ∀ i, (f i).length = c i) (n : Nat) :
    ((List.range n).flatMap f).length = pre c n := by
  induction n with
  | zero => simp [pre]
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, pre_succ]; simp [hlen]

theorem getElem?_flat {α : Type} (f : Nat → List α) (c : Nat → Nat) (hlen : ∀ i, (f i).length = c i) :
    ∀ n i d, i < n → d < c i → ((List.range n).flatMap f)[pre c i + d]? = (f i)[d]? := by
  intro n
  induction n with
  | zero => intro i d hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i d hi hd
    rw [List.range_succ, List.flatMap_append]
    have hA := length_flat f c hlen n
    by_cases hin : i < n
    · have h1 : pre c i + d < pre c n := by
        have := pre_mono c (show i + 1 ≤ n by omega); rw [pre_succ] at this; omega
      have hlt : pre c i + d < ((List.range n).flatMap f).length := by rw [hA]; exact h1
      rw [List.getElem?_append_left hlt]
      exact ih i d hin hd
    · have : i = n := by omega
      subst this
      have hle : ((List.range i).flatMap f).length ≤ pre c i + d := by rw [hA]; omega
      rw [List.getElem?_append_right hle, hA]
      simp

theorem exists_of_lt_pre (c : Nat → Nat) :
    ∀ n j, j < pre c n → ∃ i, i < n ∧ ∃ d, d < c i ∧ j = pre c i + d := by
  intro n
  induction n with
  | zero => intro j hj; simp [pre] at hj
  | succ n ih =>
    intro j hj
    rw [pre_succ] at hj
    by_cases h : j < pre c n
    · obtain ⟨i, hi, d, hd, rfl⟩ := ih j h
      exact ⟨i, by omega, d, hd, rfl⟩
    · exact ⟨n, by omega, j - pre c n, by omega, by omega⟩

theorem foldl_scan (c : Nat → Nat) : ∀ n,
    (List.range n).foldl (fun (acc : List Nat × Nat) idx => ((acc.2 + c idx * 65536) :: acc.1, acc.2 + c idx)) ([], 0)
      = (((List.range n).map (fun i => pre c i + c i * 65536)).reverse, pre c n) := by
  intro n
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [pre_succ, List.map_append, List.reverse_append]

theorem getElem?_flatMap4 {α β : Type} (g : α → List β) (hg : ∀ x, (g x).length = 4) :
    ∀ (L : List α) (j r : Nat), r < 4 → (L.flatMap g)[4 * j + r]? = (L[j]?).bind (fun x => (g x)[r]?) := by
  intro L
  induction L with
  | nil => intro j r _; simp
  | cons x L ih =>
    intro j r hr
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      have hlt : 4 * 0 + r < (g x).length := by rw [hg]; omega
      rw [List.getElem?_append_left hlt]
      simp
    | succ j =>
      have hle : (g x).length ≤ 4 * (j + 1) + r := by rw [hg]; omega
      rw [List.getElem?_append_right hle, hg,
        show 4 * (j + 1) + r - 4 = 4 * j + r by omega, ih j r hr]
      simp

/-! ### `col` facts -/

theorem col_le (a b c : Nat) : col a b c ≤ 16 := by
  unfold col; split_ifs <;> omega

theorem col_pos (a b c : Nat) (h : 0 < col a b c) : a < 32 ∧ b < 32 ∧ c < 32 := by
  unfold col at h; split_ifs at h <;> omega

theorem col_out (a b c : Nat) (h : ¬ (a < 32 ∧ b < 32 ∧ c < 32)) : col a b c = 0 := by
  rcases Nat.eq_zero_or_pos (col a b c) with h0 | h0
  · exact h0
  · exact absurd (col_pos a b c h0) h

/-- Membership in `A` in the box, as a column condition. -/
theorem weight_iff_col (a b c d : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    (d < 16 ∧ W0 * a + W1 * b + W2 * c + W3 * d ≤ THETA) ↔ d < col a b c := by
  unfold col
  rw [if_pos ha, if_pos hb, if_pos hc]
  unfold W0 W1 W2 W3 THETA
  split_ifs with h
  · constructor
    · intro hh; omega
    · intro hh; omega
  · constructor
    · intro hh; omega
    · intro hh; omega

/-! ### The joint set, rank and unrank -/

/-- `JointOK` on the joint vector `k = (c0 >>> 18, c1 >>> 18, c2 >>> 18, c3 >>> 18)`. -/
def JointOK (k : Nat × Nat × Nat × Nat) : Prop :=
  k.1 < 32 ∧ k.2.1 < 32 ∧ k.2.2.1 < 32 ∧ k.2.2.2 < 16 ∧
    W0 * k.1 + W1 * k.2.1 + W2 * k.2.2.1 + W3 * k.2.2.2 ≤ THETA

instance (k : Nat × Nat × Nat × Nat) : Decidable (JointOK k) := by unfold JointOK; infer_instance

theorem jointOK_iff (k : Nat × Nat × Nat × Nat) :
    JointOK k ↔ k.1 < 32 ∧ k.2.1 < 32 ∧ k.2.2.1 < 32 ∧ k.2.2.2 < col k.1 k.2.1 k.2.2.1 := by
  obtain ⟨a, b, c, d⟩ := k
  unfold JointOK
  constructor
  · rintro ⟨ha, hb, hc, hd, hw⟩
    exact ⟨ha, hb, hc, (weight_iff_col a b c d ha hb hc).1 ⟨hd, hw⟩⟩
  · rintro ⟨ha, hb, hc, hd⟩
    obtain ⟨h1, h2⟩ := (weight_iff_col a b c d ha hb hc).2 hd
    exact ⟨ha, hb, hc, h1, h2⟩

/-- JS index of `(a, b, c)`: `a <<< 10 ||| b <<< 5 ||| c` (see `jsIndex_or`). -/
def jsIndex (a b c : Nat) : Nat := a * 1024 + b * 32 + c

def colI (i : Nat) : Nat := col (i / 1024) (i / 32 % 32) (i % 32)

def blk (i : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (colI i)).map fun d => (i / 1024, i / 32 % 32, i % 32, d)

theorem blk_length (i : Nat) : (blk i).length = colI i := by simp [blk]

def flatJL : List (Nat × Nat × Nat × Nat) := (List.range 32768).flatMap blk

/-- Checked with `List.beq` (iterative in the kernel; `DecidableEq` on a 15290-element list recurses too deep). -/
theorem jointList_eq : jointList = flatJL := by
  have h : (jointList == flatJL) = true := by decide +kernel
  exact eq_of_beq h

theorem pre_total : pre colI 32768 = NA := by
  rw [← length_flat blk colI blk_length, ← flatJL, ← jointList_eq]; exact jointList_length

theorem pre_le_NA (i : Nat) (hi : i ≤ 32768) : pre colI i ≤ NA := by
  have := pre_mono colI hi; rw [pre_total] at this; exact this

theorem jsWords_eq : jsWords = (List.range 32768).map (fun i => pre colI i + colI i * 65536) := by
  rw [show jsWords = ((List.range 32768).foldl (fun (acc : List Nat × Nat) idx =>
      ((acc.2 + colI idx * 65536) :: acc.1, acc.2 + colI idx)) ([], 0)).1.reverse from rfl, foldl_scan]
  simp

theorem colI_jsIndex (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    colI (jsIndex a b c) = col a b c := by
  unfold colI jsIndex
  rw [show (a * 1024 + b * 32 + c) / 1024 = a by omega, show (a * 1024 + b * 32 + c) / 32 % 32 = b by omega,
    show (a * 1024 + b * 32 + c) % 32 = c by omega]

/-- The JS word for `(a, b, c)`: `start + col * 2^16`, `start = pre colI (jsIndex a b c) < 2^16`. -/
theorem jsWords_get (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    jsWords[jsIndex a b c]? = some (pre colI (jsIndex a b c) + col a b c * 65536) := by
  have hi : jsIndex a b c < 32768 := by unfold jsIndex; omega
  rw [jsWords_eq, List.getElem?_map, List.getElem?_range hi]
  simp [colI_jsIndex a b c ha hb hc]

theorem js_start_lt (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    pre colI (jsIndex a b c) < 65536 := by
  have := pre_le_NA (jsIndex a b c) (by unfold jsIndex; omega)
  unfold NA at this; omega

theorem jsIndex_or : ∀ a, a < 32 → ∀ b, b < 32 → ∀ c, c < 32 →
    a <<< 10 ||| b <<< 5 ||| c = jsIndex a b c := by
  unfold jsIndex; decide +kernel

/-- Sign-side rank: low 16 bits of the JS word plus `k3`. -/
def rank (k : Nat × Nat × Nat × Nat) : Nat :=
  (jsWords.getD (jsIndex k.1 k.2.1 k.2.2.1) 0) % 65536 + k.2.2.2

/-- Verify-side unrank: entry `j` of JU. -/
def unrank (j : Nat) : Nat × Nat × Nat × Nat := jointList.getD j (0, 0, 0, 0)

theorem rank_eq (a b c d : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    rank (a, b, c, d) = pre colI (jsIndex a b c) + d := by
  unfold rank
  simp only [List.getD_eq_getElem?_getD, jsWords_get a b c ha hb hc, Option.getD_some]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (js_start_lt a b c ha hb hc)]

theorem flatJL_get (i d : Nat) (hi : i < 32768) (hd : d < colI i) :
    jointList[pre colI i + d]? = some (i / 1024, i / 32 % 32, i % 32, d) := by
  rw [jointList_eq, flatJL, getElem?_flat blk colI blk_length 32768 i d hi hd]
  simp [blk, hd]

theorem getElem?_rank (k : Nat × Nat × Nat × Nat) (hk : JointOK k) : jointList[rank k]? = some k := by
  obtain ⟨a, b, c, d⟩ := k
  have h := (jointOK_iff (a, b, c, d)).1 hk
  have ha : a < 32 := h.1
  have hb : b < 32 := h.2.1
  have hc : c < 32 := h.2.2.1
  have hd : d < col a b c := h.2.2.2
  rw [rank_eq a b c d ha hb hc,
    flatJL_get (jsIndex a b c) d (by unfold jsIndex; omega) (by rw [colI_jsIndex a b c ha hb hc]; exact hd)]
  unfold jsIndex
  rw [show (a * 1024 + b * 32 + c) / 1024 = a by omega, show (a * 1024 + b * 32 + c) / 32 % 32 = b by omega,
    show (a * 1024 + b * 32 + c) % 32 = c by omega]

theorem unrank_rank (k : Nat × Nat × Nat × Nat) (hk : JointOK k) : unrank (rank k) = k := by
  unfold unrank; rw [List.getD_eq_getElem?_getD, getElem?_rank k hk]; rfl

theorem rank_lt (k : Nat × Nat × Nat × Nat) (hk : JointOK k) : rank k < NA := by
  obtain ⟨a, b, c, d⟩ := k
  have h := (jointOK_iff (a, b, c, d)).1 hk
  have ha : a < 32 := h.1
  have hb : b < 32 := h.2.1
  have hc : c < 32 := h.2.2.1
  have hd : d < col a b c := h.2.2.2
  rw [rank_eq a b c d ha hb hc]
  have h1 := pre_succ colI (jsIndex a b c)
  have h2 := pre_le_NA (jsIndex a b c + 1) (by unfold jsIndex; omega)
  rw [colI_jsIndex a b c ha hb hc] at h1
  omega

theorem exists_unrank (j : Nat) (hj : j < NA) : ∃ k, jointList[j]? = some k ∧ JointOK k ∧ rank k = j := by
  rw [← pre_total] at hj
  obtain ⟨i, hi, d, hd, rfl⟩ := exists_of_lt_pre colI 32768 j hj
  have ha : i / 1024 < 32 := by omega
  have hb : i / 32 % 32 < 32 := by omega
  have hc : i % 32 < 32 := by omega
  have hidx : jsIndex (i / 1024) (i / 32 % 32) (i % 32) = i := by unfold jsIndex; omega
  refine ⟨(i / 1024, i / 32 % 32, i % 32, d), flatJL_get i d hi hd, ?_, ?_⟩
  · exact (jointOK_iff _).2 ⟨ha, hb, hc, hd⟩
  · rw [rank_eq _ _ _ _ ha hb hc, hidx]

theorem unrank_ok (j : Nat) (hj : j < NA) : JointOK (unrank j) := by
  obtain ⟨k, hk, hok, -⟩ := exists_unrank j hj
  unfold unrank; rw [List.getD_eq_getElem?_getD, hk]; exact hok

theorem rank_unrank (j : Nat) (hj : j < NA) : rank (unrank j) = j := by
  obtain ⟨k, hk, -, hr⟩ := exists_unrank j hj
  unfold unrank; rw [List.getD_eq_getElem?_getD, hk]; exact hr

theorem getElem?_unrank (j : Nat) (hj : j < NA) : jointList[j]? = some (unrank j) := by
  obtain ⟨k, hk, -, -⟩ := exists_unrank j hj
  unfold unrank; rw [List.getD_eq_getElem?_getD, hk]; rfl

/-- JU bytes: entry `j` is the 4 bytes `k0, k1, k2, k3` of `unrank j`. -/
theorem juBytes_get (j : Nat) (hj : j < NA) :
    juBytes[4 * j]? = some (unrank j).1 ∧ juBytes[4 * j + 1]? = some (unrank j).2.1 ∧
      juBytes[4 * j + 2]? = some (unrank j).2.2.1 ∧ juBytes[4 * j + 3]? = some (unrank j).2.2.2 := by
  have hg : ∀ m : Nat × Nat × Nat × Nat, [m.1, m.2.1, m.2.2.1, m.2.2.2].length = 4 := fun _ => rfl
  have e := getElem?_flatMap4 (fun m : Nat × Nat × Nat × Nat => [m.1, m.2.1, m.2.2.1, m.2.2.2]) hg jointList j
  have hu := getElem?_unrank j hj
  unfold juBytes
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := e 0 (by decide); rw [Nat.add_zero] at this; rw [this, hu]; rfl
  · rw [e 1 (by decide), hu]; rfl
  · rw [e 2 (by decide), hu]; rfl
  · rw [e 3 (by decide), hu]; rfl

/-! ### (i) Cover lemma -/

theorem mem_minList (a b c : Nat) (ha : a ≤ 32) (hb : b ≤ 32) (hc : c ≤ 32) (h : isMin a b c = true) :
    (a, b, c, col a b c) ∈ minList := by
  unfold minList
  refine List.mem_flatMap.2 ⟨a, List.mem_range.2 (by omega), ?_⟩
  refine List.mem_flatMap.2 ⟨b, List.mem_range.2 (by omega), ?_⟩
  refine List.mem_filterMap.2 ⟨c, List.mem_range.2 (by omega), ?_⟩
  rw [if_pos h]

theorem descend : ∀ s a b c d, a + b + c = s → a ≤ 32 → b ≤ 32 → c ≤ 32 → col a b c ≤ d →
    ∃ m ∈ minList, m.1 ≤ a ∧ m.2.1 ≤ b ∧ m.2.2.1 ≤ c ∧ m.2.2.2 ≤ d := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c d hs ha hb hc hd
    by_cases h1 : a ≠ 0 ∧ col (a - 1) b c ≤ col a b c
    · obtain ⟨m, hm, h⟩ := ih (a - 1 + b + c) (by omega) (a - 1) b c d rfl (by omega) hb hc (by omega)
      exact ⟨m, hm, by omega⟩
    by_cases h2 : b ≠ 0 ∧ col a (b - 1) c ≤ col a b c
    · obtain ⟨m, hm, h⟩ := ih (a + (b - 1) + c) (by omega) a (b - 1) c d rfl ha (by omega) hc (by omega)
      exact ⟨m, hm, by omega⟩
    by_cases h3 : c ≠ 0 ∧ col a b (c - 1) ≤ col a b c
    · obtain ⟨m, hm, h⟩ := ih (a + b + (c - 1)) (by omega) a b (c - 1) d rfl ha hb (by omega) (by omega)
      exact ⟨m, hm, by omega⟩
    have hmin : isMin a b c = true := by
      simp only [isMin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    exact ⟨(a, b, c, col a b c), mem_minList a b c ha hb hc hmin, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hd⟩

/-- Cover lemma: a joint vector outside `A` dominates an element of `minList`. -/
theorem cover (k : Nat × Nat × Nat × Nat) (hk : ¬ JointOK k) :
    ∃ m ∈ minList, m.1 ≤ k.1 ∧ m.2.1 ≤ k.2.1 ∧ m.2.2.1 ≤ k.2.2.1 ∧ m.2.2.2 ≤ k.2.2.2 := by
  obtain ⟨k0, k1, k2, k3⟩ := k
  show ∃ m ∈ minList, m.1 ≤ k0 ∧ m.2.1 ≤ k1 ∧ m.2.2.1 ≤ k2 ∧ m.2.2.2 ≤ k3
  have hcol : col (min k0 32) (min k1 32) (min k2 32) ≤ k3 := by
    by_contra hlt
    have hpos : 0 < col (min k0 32) (min k1 32) (min k2 32) := by omega
    obtain ⟨ha, hb, hc⟩ := col_pos _ _ _ hpos
    have e0 : min k0 32 = k0 := by omega
    have e1 : min k1 32 = k1 := by omega
    have e2 : min k2 32 = k2 := by omega
    rw [e0, e1, e2] at hlt
    exact hk ((jointOK_iff (k0, k1, k2, k3)).2
      ⟨show k0 < 32 by omega, show k1 < 32 by omega, show k2 < 32 by omega, show k3 < col k0 k1 k2 by omega⟩)
  obtain ⟨m, hm, h⟩ := descend _ (min k0 32) (min k1 32) (min k2 32) k3 rfl (by omega) (by omega) (by omega) hcol
  exact ⟨m, hm, by omega⟩

/-! ### (iii) Per-unit exponential bound -/

private theorem e5_le : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
  pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5

private theorem e6_le : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
  pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6

/-- `exp x ≥ e^5 (1 + (x - 5))` (used for `x ≥ 4`). -/
private theorem exp_ge_b (x : ℝ) (hx : 4 ≤ x) : (2.7182818283 : ℝ) ^ 5 * (x - 5 + 1) ≤ Real.exp x := by
  have h1 : Real.exp x = Real.exp 1 ^ 5 * Real.exp (x - 5) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [h1]
  exact mul_le_mul e5_le (Real.add_one_le_exp _) (by linarith) (by positivity)

/-- `exp x ≥ e^n (1 + (x - n)/8)^8`. -/
private theorem exp_ge_a (n : ℕ) (x : ℝ) (hx : (n : ℝ) ≤ x) :
    (2.7182818283 : ℝ) ^ n * ((x - n) / 8 + 1) ^ 8 ≤ Real.exp x := by
  have h1 : Real.exp x = Real.exp 1 ^ n * Real.exp ((x - n) / 8) ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [h1]
  have hen : (2.7182818283 : ℝ) ^ n ≤ Real.exp 1 ^ n :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have h8 : ((x - n) / 8 + 1) ^ 8 ≤ Real.exp ((x - n) / 8) ^ 8 :=
    pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) 8
  exact mul_le_mul hen h8 (by positivity) (by positivity)

theorem U0_le : (145 : ℝ) ≤ Real.exp (2 ^ 18 * 18996 / 10 ^ 9) :=
  le_trans (by norm_num) (exp_ge_b _ (by norm_num))

theorem U1_le : (209 : ℝ) ≤ Real.exp (2 ^ 18 * 20424 / 10 ^ 9) :=
  le_trans (by norm_num) (exp_ge_a 5 _ (by norm_num))

theorem U2_le : (143 : ℝ) ≤ Real.exp (2 ^ 18 * 18956 / 10 ^ 9) :=
  le_trans (by norm_num) (exp_ge_b _ (by norm_num))

theorem U3_le : (430 : ℝ) ≤ Real.exp (2 ^ 18 * 23135 / 10 ^ 9) :=
  le_trans (by norm_num) (exp_ge_a 6 _ (by norm_num))

/-- `U_l ≤ exp (2^18 * minAccept_l / 10^9)`, `U = [145, 209, 143, 430]`, `minAccept = [18996, 20424, 18956, 23135]`. -/
theorem U_le_exp (l : Fin 4) :
    ((![145, 209, 143, 430] l : ℕ) : ℝ) ≤
      Real.exp (2 ^ 18 * ((![18996, 20424, 18956, 23135] l : ℕ) : ℝ) / 10 ^ 9) := by
  fin_cases l
  · simpa using U0_le
  · simpa using U1_le
  · simpa using U2_le
  · simpa using U3_le

end ShrincsGolfCandidate.F5_2871.JointCover
