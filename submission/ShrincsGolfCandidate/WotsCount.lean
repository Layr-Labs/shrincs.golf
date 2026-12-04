import ShrincsGolfCandidate.Params
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ENNReal.Basic

/-!
# Exact Count and Uniform Probability of WOTS+C Target Sum 830

Proves that over a uniform 128-bit digest `d : Node`, the number of digests with
`wotsDigitSum d = WOTS_TARGET` (`830`) satisfies `2^128 ≤ 431 * card`, so
`Pr_{d ~ U(Node)}[wotsDigitSum d = 830] ≥ 1 / 431`.

Uses a verified O(831)-per-digit sliding-window dynamic program in `List Nat`
so the Lean kernel verifies the exact count in milliseconds without any `Array`
indexing overhead or `Int` arithmetic.
-/

namespace ShrincsGolfCandidate.WotsCount

open ShrincsGolf ShrincsGolfCandidate.Params
open scoped ENNReal

/-- Bit-widths of the 21 WOTS+C digits from LSB to MSB: two 7-bit digits then nineteen 6-bit digits. -/
def wotsWidths : List Nat := [7, 7] ++ List.replicate 19 6

/-- Sum of mixed-radix digits extracted sequentially from `n` according to bit-widths `ws`. -/
def digitSumList : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, n => n % 2 ^ w + digitSumList ws (n / 2 ^ w)

/-- Exact count of `n < 2 ^ ws.sum` whose `digitSumList ws n = s`. -/
def countExact (ws : List Nat) (s : Nat) : Nat :=
  ((Finset.range (2 ^ ws.sum)).filter fun n => digitSumList ws n = s).card

theorem countExact_nil (s : Nat) :
    countExact [] s = if s = 0 then 1 else 0 := by
  unfold countExact
  simp only [List.sum_nil, Nat.pow_zero, Finset.range_one, digitSumList]
  split_ifs with h
  · subst h; simp
  · have hne : (0 : Nat) ≠ s := Ne.symm h
    simp [hne]

theorem countExact_cons (w : Nat) (ws : List Nat) (s : Nat) :
    countExact (w :: ws) s =
      ∑ d ∈ Finset.range (2 ^ w), if d ≤ s then countExact ws (s - d) else 0 := by
  unfold countExact
  have hpow : 2 ^ (w :: ws).sum = 2 ^ w * 2 ^ ws.sum := by
    simp only [List.sum_cons, Nat.pow_add]
  rw [hpow]
  -- Partition `Finset.range (2^w * 2^ws.sum)` by `n % 2^w = d`
  have hbi :
      ((Finset.range (2 ^ w * 2 ^ ws.sum)).filter fun n => digitSumList (w :: ws) n = s).card =
      (((Finset.range (2 ^ w)).sigma fun d =>
        (Finset.range (2 ^ ws.sum)).filter fun q => d + digitSumList ws q = s)).card := by
    refine Finset.card_bij (fun n _ => ⟨n % 2 ^ w, n / 2 ^ w⟩) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sigma] at hn ⊢
      have hpos : 0 < 2 ^ w := Nat.pow_pos (by decide)
      refine ⟨Nat.mod_lt n hpos, ⟨Nat.div_lt_of_lt_mul hn.1, ?_⟩⟩
      simpa [digitSumList] using hn.2
    · intro a _ b _ hab
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
      have ha := Nat.div_add_mod a (2 ^ w)
      have hb := Nat.div_add_mod b (2 ^ w)
      rw [hab.1, hab.2] at ha
      omega
    · intro ⟨d, q⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with ⟨hd, hq, hsum⟩
      refine ⟨d + 2 ^ w * q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hpos : 0 < 2 ^ w := Nat.pow_pos (by decide)
        have hmod : (d + 2 ^ w * q) % 2 ^ w = d := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hdiv : (d + 2 ^ w * q) / 2 ^ w = q := by
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hd, Nat.zero_add]
        refine ⟨?_, ?_⟩
        · calc d + 2 ^ w * q
              < 2 ^ w + 2 ^ w * q := Nat.add_lt_add_right hd _
            _ = 2 ^ w * (q + 1) := by ring
            _ ≤ 2 ^ w * 2 ^ ws.sum := Nat.mul_le_mul_left _ hq
        · simp [digitSumList, hmod, hdiv, hsum]
      · have hpos : 0 < 2 ^ w := Nat.pow_pos (by decide)
        have hmod : (d + 2 ^ w * q) % 2 ^ w = d := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hdiv : (d + 2 ^ w * q) / 2 ^ w = q := by
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hd, Nat.zero_add]
        simp [hmod, hdiv]
  rw [hbi, Finset.card_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hle
  · congr 1; ext q
    simp only [Finset.mem_filter]
    constructor <;> intro ⟨hq, he⟩ <;> exact ⟨hq, by omega⟩
  · apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro q _; omega

/-- Connect `digitSumList wotsWidths d.toNat` to `wotsDigitSum d`. -/
theorem digitSumList_wotsWidths (d : Node) :
    digitSumList wotsWidths d.toNat = wotsDigitSum d := by
  have hdiv : ∀ (n a b : Nat), (n / 2 ^ a) / 2 ^ b = n / 2 ^ (a + b) := by
    intro n a b; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  unfold wotsWidths wotsDigitSum WOTS_LEN
  simp only [List.replicate, List.cons_append, List.nil_append, digitSumList,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.add_zero,
    wotsDigit, wotsBitOffset, wotsWidth, Nat.shiftRight_eq_div_pow, hdiv,
    Nat.reduceLT, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Nat.pow_zero, Nat.div_one]
  ring

/-- Bijection between `Node` (`BitVec 128`) and `Finset.range (2 ^ 128)` preserves the target-sum count. -/
theorem wotsTarget_card_eq_countExact :
    (Finset.univ.filter fun d : Node => wotsDigitSum d = WOTS_TARGET).card =
      countExact wotsWidths WOTS_TARGET := by
  unfold countExact
  have hsum : wotsWidths.sum = 128 := by decide
  rw [hsum]
  refine Finset.card_bij (fun (d : Node) _ => d.toNat) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hd ⊢
    exact ⟨d.isLt, by rw [digitSumList_wotsWidths, hd]⟩
  · intro a _ b _ hab
    exact BitVec.eq_of_toNat_eq hab
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨BitVec.ofNat 128 n, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← digitSumList_wotsWidths, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.1]
      exact hn.2
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.1]

/-! ### Verified O(831)-per-digit sliding-window DP in `List Nat` -/

/-- Sliding-window convolution step: given `prev = [f 0, ..., f (M-1)]` and radix `R ≥ 1`,
computes `[g 0, ..., g (M-1)]` where `g s = ∑_{d=0}^{min(s, R-1)} f (s - d)`. -/
def slideGo (R : Nat) (win : Nat) (len : Nat) (lo : List Nat) : List Nat → List Nat
  | [] => []
  | x :: hi =>
    if len < R then
      let win' := win + x
      win' :: slideGo R win' (len + 1) lo hi
    else
      match lo with
      | [] => []
      | y :: lo' =>
        let win' := win + x - y
        win' :: slideGo R win' len lo' hi

def dpStep (w : Nat) (prev : List Nat) : List Nat :=
  slideGo (2 ^ w) 0 0 prev prev

def dpInit : List Nat := 1 :: List.replicate WOTS_TARGET 0

def dpRun : List Nat → List Nat
  | [] => dpInit
  | w :: ws => dpStep w (dpRun ws)

private theorem list_getD_drop (xs : List Nat) (k j : Nat) :
    (xs.drop k).getD j 0 = xs.getD (k + j) 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons a tl ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, Nat.succ_add]
      exact ih k

private theorem slideGo_spec (prev : List Nat) (R : Nat) (_hR : 0 < R) :
    ∀ (hi lo : List Nat) (l r win : Nat),
      lo = prev.drop l →
      hi = prev.drop r →
      r ≤ prev.length →
      l ≤ r →
      r - l ≤ R →
      (r - l < R → l = 0) →
      win = ∑ k ∈ Finset.Ico l r, prev.getD k 0 →
      (slideGo R win (r - l) lo hi).length = hi.length ∧
      ∀ j < hi.length,
        (slideGo R win (r - l) lo hi).getD j 0 =
          ∑ d ∈ Finset.range R, if d ≤ r + j then prev.getD (r + j - d) 0 else 0 := by
  intro hi
  induction hi with
  | nil =>
    intro lo l r win _ _ _ _ _ _ _
    simp [slideGo]
  | cons x hi ih =>
    intro lo l r win hlo hhi hr hlr hdiff hzero hwin
    have hrlt : r < prev.length := by
      have : (prev.drop r).length = (x :: hi).length := by rw [← hhi]
      simp only [List.length_drop, List.length_cons] at this
      omega
    have hx : x = prev.getD r 0 := by
      have h0 := congrArg (fun xs => xs.getD 0 0) hhi
      simpa [list_getD_drop] using h0
    have hhi' : hi = prev.drop (r + 1) := by
      have := congrArg List.tail hhi
      simpa [List.tail_drop] using this
    unfold slideGo
    by_cases hlt : r - l < R
    · simp only [hlt, ↓reduceIte]
      have hl0 : l = 0 := hzero hlt
      subst hl0
      have hwin' : win + x = ∑ k ∈ Finset.Ico 0 (r + 1), prev.getD k 0 := by
        rw [hwin, hx, Finset.sum_Ico_succ_top (Nat.zero_le r)]
      have hrec := ih lo 0 (r + 1) (win + x) hlo hhi' (by omega) (Nat.zero_le _)
        (by omega) (fun _ => rfl) hwin'
      simp only [Nat.sub_zero] at hrec ⊢
      refine ⟨by simp [hrec.1], fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero, hwin']
        -- Rewrite `∑ k ∈ Ico 0 (r+1), f k` as `∑ d ∈ range R, if d ≤ r then f (r - d) else 0`
        have hsub : Finset.Ico 0 (r + 1) = Finset.range (r + 1) := by ext a; simp
        rw [hsub, ← Finset.sum_range_reflect (fun k => prev.getD k 0) (r + 1)]
        have hsum_eq :
            ∑ d ∈ Finset.range R, (if d ≤ r then prev.getD (r - d) 0 else 0) =
            ∑ d ∈ (Finset.range R).filter (· ≤ r), prev.getD (r - d) 0 := by
          rw [Finset.sum_filter]
        rw [hsum_eq]
        have hf : (Finset.range R).filter (· ≤ r) = Finset.range (r + 1) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
        refine Finset.sum_congr rfl fun d _ => rfl
      | succ j =>
        simp only [List.getD_cons_succ]
        have hj' : j < hi.length := by simp at hj; omega
        rw [hrec.2 j hj']
        refine Finset.sum_congr rfl fun d _ => ?_
        have : r + 1 + j = r + (j + 1) := by omega
        rw [this]
    · simp only [hlt, ↓reduceIte]
      have hrlR : r - l = R := by omega
      have hllt : l < prev.length := by omega
      cases hlo_eq : lo with
      | nil =>
        have : (prev.drop l).length = 0 := by rw [← hlo, hlo_eq]; rfl
        simp only [List.length_drop] at this; omega
      | cons y lo' =>
        have hy : y = prev.getD l 0 := by
          have h0 := congrArg (fun xs => xs.getD 0 0) (hlo_eq.symm.trans hlo)
          simpa [list_getD_drop] using h0
        have hlo' : lo' = prev.drop (l + 1) := by
          have := congrArg List.tail (hlo_eq.symm.trans hlo)
          simpa [List.tail_drop] using this
        have hwin' : win + x - y = ∑ k ∈ Finset.Ico (l + 1) (r + 1), prev.getD k 0 := by
          have h1 : win + x = ∑ k ∈ Finset.Ico l (r + 1), prev.getD k 0 := by
            rw [hwin, hx, Finset.sum_Ico_succ_top hlr]
          have h2 : ∑ k ∈ Finset.Ico l (r + 1), prev.getD k 0 =
              prev.getD l 0 + ∑ k ∈ Finset.Ico (l + 1) (r + 1), prev.getD k 0 := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
          rw [h1, h2, hy, Nat.add_sub_cancel_left]
        have hsub_eq : r - l = (r + 1) - (l + 1) := by omega
        have hrec := ih lo' (l + 1) (r + 1) (win + x - y) hlo' hhi' (by omega) (by omega)
          (by omega) (fun h => by omega) hwin'
        rw [← hsub_eq] at hrec
        refine ⟨by simp [hrec.1], fun j hj => ?_⟩
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero, hwin']
          have hbij : ∑ k ∈ Finset.Ico (l + 1) (r + 1), prev.getD k 0 =
              ∑ d ∈ Finset.range R, prev.getD (r - d) 0 := by
            refine Finset.sum_bij (fun k _ => r - k) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
            · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
            · intro d hd; simp only [Finset.mem_range] at hd
              refine ⟨r - d, by simp only [Finset.mem_Ico]; omega, by omega⟩
            · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
          rw [hbij]
          refine Finset.sum_congr rfl fun d hd => ?_
          have := Finset.mem_range.mp hd
          rw [if_pos (by omega)]
        | succ j =>
          simp only [List.getD_cons_succ]
          have hj' : j < hi.length := by simp at hj; omega
          rw [hrec.2 j hj']
          refine Finset.sum_congr rfl fun d _ => ?_
          have : r + 1 + j = r + (j + 1) := by omega
          rw [this]

theorem dpRun_spec (ws : List Nat) :
    (dpRun ws).length = WOTS_TARGET + 1 ∧
    ∀ s ≤ WOTS_TARGET, (dpRun ws).getD s 0 = countExact ws s := by
  induction ws with
  | nil =>
    refine ⟨by simp [dpRun, dpInit], fun s hs => ?_⟩
    rw [countExact_nil]
    cases s with
    | zero => simp [dpRun, dpInit]
    | succ s =>
      simp only [dpRun, dpInit, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hlt : s < WOTS_TARGET := by omega
      simp [List.getD_eq_getElem?_getD, hlt]
  | cons w ws ih =>
    rcases ih with ⟨hlen, hval⟩
    unfold dpRun dpStep
    have hsp := slideGo_spec (dpRun ws) (2 ^ w) (Nat.pow_pos (by decide))
      (dpRun ws) (dpRun ws) 0 0 0 rfl rfl (Nat.zero_le _) (le_refl 0)
      (by simp) (fun _ => rfl) (by simp)
    simp only [Nat.sub_zero, Nat.zero_add] at hsp
    refine ⟨by rw [hsp.1, hlen], fun s hs => ?_⟩
    rw [hsp.2 s (by omega), countExact_cons]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hds
    · exact hval (s - d) (by omega)
    · rfl

/-- Kernel-verified lower bound: `2^128 ≤ 431 * (dpRun wotsWidths).getD 830 0`. -/
theorem dpRun_wotsWidths_ge :
    2 ^ 128 ≤ 431 * (dpRun wotsWidths).getD WOTS_TARGET 0 := by
  decide +kernel

/-- Exact count of `d : Node` with `wotsDigitSum d = 830` satisfies `2^128 ≤ 431 * card`. -/
theorem wotsTarget_card_ge :
    2 ^ 128 ≤ 431 * (Finset.univ.filter fun d : Node => wotsDigitSum d = WOTS_TARGET).card := by
  rw [wotsTarget_card_eq_countExact, ← (dpRun_spec wotsWidths).2 WOTS_TARGET (le_refl _)]
  exact dpRun_wotsWidths_ge

/-- Probability lower bound in `ENNReal`: `Pr[wotsDigitSum d = 830] ≥ 1 / 431`. -/
theorem wotsTarget_prob_ge :
    (1 : ENNReal) / 431 ≤
      ((Finset.univ.filter fun d : Node => wotsDigitSum d = WOTS_TARGET).card : ENNReal) /
        (2 ^ 128 : ENNReal) := by
  have h1 : (2 ^ 128 : ENNReal) ≤
      (431 : ENNReal) * ((Finset.univ.filter fun d : Node => wotsDigitSum d = WOTS_TARGET).card : ENNReal) := by
    have hc := Nat.cast_le (α := ENNReal).mpr wotsTarget_card_ge
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have h2128_ne0 : (2 ^ 128 : ENNReal) ≠ 0 := pow_ne_zero 128 (by norm_num)
  have h2128_top : (2 ^ 128 : ENNReal) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2128_ne0) (Or.inl h2128_top),
      one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm]
  exact h1

end ShrincsGolfCandidate.WotsCount
