-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54F.Correct

namespace ShrincsGolfCandidate.S54F

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery)

namespace Row

open Finset

/-! Pack the generating function in base B. At most 54^22 words
contribute to any slot, including under arbitrary coverage filters. -/
def B : Nat := 2^144
def slot (k x : Nat) := x / B^k % B

theorem extract {α : Type} (s : Finset α) (hs : s.card < B) (k : Nat) (f : α → Nat) :
    slot k (∑ i ∈ s, B^(f i)) = (s.filter fun i => f i = k).card := by
  have decomp (s : Finset α) (f : α → Nat) :
    ∑ i ∈ s, B^(f i) = (s.filter fun i => f i = 0).card +
      B * ∑ i ∈ s.filter (fun i => ¬ f i = 0), B^(f i - 1) := by
      rw [← sum_filter_add_sum_filter_not s (fun i => f i = 0), mul_sum]
      congr 1
      · simpa using sum_congr (s₁ := s.filter fun i => f i = 0) rfl
          (f := fun i => B^(f i)) (g := fun _ => 1)
          (fun i hi => by rw [(mem_filter.mp hi).2, pow_zero])
      · exact sum_congr rfl fun i hi => by
          have := (mem_filter.mp hi).2
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  induction k generalizing s f with
  | zero =>
    have hcard : (s.filter fun i => f i = 0).card < B := (card_filter_le _ _).trans_lt hs
    rw [slot, decomp s f, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcard]
  | succ k ih =>
    let t := s.filter fun i => ¬ f i = 0
    have hcard : (s.filter fun i => f i = 0).card < B := (card_filter_le _ _).trans_lt hs
    rw [slot, decomp s f, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : B > 0),
      Nat.div_eq_of_lt hcard, zero_add]
    refine (ih t ((card_filter_le _ _).trans_lt hs) (fun i => f i - 1)).trans ?_
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [t,hi]; omega

def geom (n : Nat) := (B^n-1)/(B-1)
theorem geom_eq (n : Nat) : geom n = ∑ i ∈ range n, B^i := by
  rw [geom, ← geom_sum_mul_of_one_le (by decide : 1 ≤ B), Nat.mul_div_cancel _ (by decide : B-1 > 0)]

def series (b : Digits) : Nat → Nat
  | 0 => 1
  | i+1 => series b i * geom (b i)

theorem series_eq (b : Digits) (n : Nat) :
    series b n = ∏ i ∈ range n, geom (b i) := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih, prod_range_succ]

variable (r : Row)
abbrev Vec := Fin r.size → Nat
def vec (w : r.Vec) : Digits := fun i => if h : i < r.size then w ⟨i,h⟩ else 0
def weight (w : r.Vec) := ∑ i ∈ range r.size, r.vec w i
def box (b : Digits) : Finset r.Vec :=
  Fintype.piFinset (fun i : Fin r.size => range (b i))

theorem mem_box (b : Digits) (w : r.Vec) :
    w ∈ r.box b ↔ ∀ i < r.size, r.vec w i < b i := by
  simp only [box, Fintype.mem_piFinset, mem_range, vec]
  exact ⟨fun h i hi => by rw [dif_pos hi]; exact h ⟨i,hi⟩,
    fun h i => by simpa [i.isLt] using h i i.isLt⟩

theorem box_small : (r.box r.width).card < B := by
  rw [box, Fintype.card_piFinset]
  have hw := r.shape
  calc
    _ ≤ ∏ _i : Fin r.size, (54 : Nat) := by
      apply prod_le_prod (by intros; omega)
      intro i _
      rw [card_range]
      unfold width
      omega
    _ = 54^r.size := by simp
    _ ≤ 54^22 := Nat.pow_le_pow_right (by decide) (by unfold size; omega)
    _ < B := by decide

theorem box_series (b : Digits) :
    (∑ w ∈ r.box b, B^(r.weight w)) = series b r.size := by
  rw [series_eq, ← Fin.prod_univ_eq_prod_range (fun i => geom (b i))]
  simp only [geom_eq]
  rw [prod_univ_sum (κ := fun _ => Nat) (fun i : Fin r.size => range (b i)) (fun _ j => B^j)]
  exact sum_congr rfl fun w _ => by
    rw [weight, ← Fin.sum_univ_eq_sum_range (r.vec w), ← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by simp [vec, i.isLt]

def Hit (w : r.Vec) (p : Nat) := ∃ i < r.size, r.cap i p ≤ r.vec w i
instance (w : r.Vec) (p : Nat) : Decidable (r.Hit w p) := by unfold Hit; infer_instance

/-- Count the last k constraints. Missing a pair intersects the current
box with one more box, because every digit has its own first hit. -/
def keep (k : Nat) (b : Digits) : Finset r.Vec :=
  (r.box b).filter (fun w => ∀ j < k, r.Hit w (r.m+3-1-j))
def trim (b : Digits) (p : Nat) : Digits := fun i => min (b i) (r.cap i p)

def count : Nat → Digits → Nat
  | 0, b => series (fun i => b (r.plain+i)) 9
  | k+1, b => count k b - count k (r.trim b (r.m+3-1-k))

def low := series r.width r.plain

theorem keep_eq (k : Nat) (b : Digits) (hb : ∀ i < r.plain, b i = r.width i) :
    (∑ w ∈ r.keep k b, B^(r.weight w)) = r.low * r.count k b := by
  induction k generalizing b with
  | zero =>
    have he : r.keep 0 b = r.box b := by simp [keep]
    rw [he, box_series, count, low, series_eq, series_eq, series_eq, size, prod_range_add]
    congr 1
    exact prod_congr rfl fun i hi => congrArg geom (hb i (mem_range.mp hi))
  | succ k ih =>
    let p := r.m+3-1-k
    have ey : r.keep (k+1) b = (r.keep k b).filter (fun w => r.Hit w p) := by
      ext w
      simp only [keep, mem_filter, Nat.forall_lt_succ_right, p, and_assoc]
    have en : r.keep k (r.trim b p) = (r.keep k b).filter (fun w => ¬ r.Hit w p) := by
      ext w
      simp only [keep, mem_filter, mem_box, trim, lt_min_iff, forall_and]
      simp only [Hit, not_exists,
        not_and, not_le]
      tauto
    have ht (i : Nat) (hi : i < r.plain) : r.trim b p i = r.width i := by
      simp [trim, hb i hi, cap, hi]
    have eq := sum_filter_add_sum_filter_not (r.keep k b) (fun w => r.Hit w p)
      (fun w => B^r.weight w)
    rw [← ey, ← en, ih b hb, ih _ ht] at eq
    rw [count, Nat.mul_sub]
    exact Nat.eq_sub_of_add_eq eq

def totalWords := (r.box r.width).filter (fun w => r.weight w = r.target)
def goodWords := (r.box r.width).filter (fun w => r.Admissible (r.vec w))

theorem mem_good (w : r.Vec) : w ∈ r.goodWords ↔ r.Admissible (r.vec w) := by
  rw [goodWords, mem_filter, mem_box]
  exact ⟨And.right, fun h => ⟨h.1.1,h⟩⟩

theorem total_eq : r.totalWords.card = slot r.target (series r.width r.size) := by
  rw [← box_series, extract _ r.box_small]; rfl

theorem good_eq : r.goodWords.card = slot r.target (r.low * r.count (r.m+3) r.width) := by
  have sm : (r.keep (r.m+3) r.width).card < B :=
    (card_filter_le _ _).trans_lt r.box_small
  rw [← keep_eq _ _ _ (fun _ _ => rfl), extract _ sm]
  congr 1
  ext w
  simp only [mem_good, keep, mem_filter, mem_box]
  simp only [Admissible, Valid, Covers, Hit, weight]
  constructor
  · rintro ⟨⟨hw,hs⟩,hp⟩
    exact ⟨⟨hw,fun j hj => hp _ (by omega)⟩,hs⟩
  · rintro ⟨⟨hw,hp⟩,hs⟩
    refine ⟨⟨hw,hs⟩,fun p h => ?_⟩
    have hx := hp (r.m+3-1-p) (by omega)
    rwa [show r.m+3-1-(r.m+3-1-p) = p by omega] at hx

/-- Plain-width cuts and the target sum have no effect on the packed
nine-chain factor. The two leaf sizes therefore need just two checks. -/
theorem reuse (s : Row) (hp : r.plain = s.plain)
    (hw : htW r.layer = htW s.layer) (hr : r.cuts ≤ r.plain) (hs : s.cuts ≤ s.plain) :
    r.count (r.m+3) r.width = s.count (s.m+3) s.width := by
  have hm : r.m = s.m := by rw [m,m,hp]
  have hw' (c : Nat) (hc : r.plain ≤ c) : r.width c = s.width c := by
    unfold width
    rw [if_neg (by omega), if_neg (by omega), hw]
  have hh (c p : Nat) (hc : r.plain ≤ c) : r.cap c p = s.cap c p := by
    have sc (j : Nat) : r.schedule c j = s.schedule c j := by
      simp only [schedule, offset, hp, hm]
    have ef (n j : Nat) : r.first c p n j = s.first c p n j := by
      induction n generalizing j with
      | zero => rfl
      | succ n ih => rw [first,first,sc,ih]
    simp only [cap, if_neg (show ¬c < r.plain by omega), if_neg (show ¬c < s.plain by omega),
      top, hw' c hc, ef]
  have same (k : Nat) (b t : Digits) (hb : ∀ i, r.plain ≤ i → b i = t i) :
      r.count k b = s.count k t := by
    induction k generalizing b t with
    | zero =>
      rw [count,count, ← hp]
      exact congrArg (fun f => series f 9) (funext fun i => hb (r.plain+i) (by omega))
    | succ k ih =>
      rw [count,count,hm,ih b t hb,ih _ (s.trim t (s.m+3-1-k)) (fun i hi => by
        unfold trim; rw [hb i hi, hh i _ hi])]
  rw [hm]
  exact same _ _ _ hw'

theorem mem_total (w : r.Vec) : w ∈ r.totalWords ↔ r.Valid (r.vec w) := by
  rw [totalWords, mem_filter, mem_box]; rfl




end Row
end ShrincsGolfCandidate.S54F
