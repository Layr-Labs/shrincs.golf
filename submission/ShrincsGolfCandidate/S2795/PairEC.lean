-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairEB
import Lean
/-! # Checked tables, codes, literals (`PairEC.lean`) -/
/-! # Totals by rows: the two marked leaves are added after all other leaves -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
/-- `[x₁ + m x₀, x₂ + m x₁, ...]`. -/
def nx (m : ℕ) (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun x xs ih => List.rec (motive := fun _ => List ℕ) [] (fun y _ _ => Nat.add y (Nat.mul m x) :: ih) xs) l
/-- `n` values of the binomial convolution of `l` and the powers of `m`. -/
def itr (m n : ℕ) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => []) (fun _ _ ih l => get 0 l 0 :: fL (nx m l) ih) (List.range n)
/-- `acc + o * F`, at most `n` entries. -/
def zA (o n : ℕ) : List ℕ → List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
  (fun _ _ ih F acc => Nat.add (get 0 acc 0) (Nat.mul o (get 0 F 0)) :: ih (List.tail F) (List.tail acc)) (List.range n)
theorem nx_cons (m x y : ℕ) (l : List ℕ) : nx m (x :: y :: l) = (y + m * x) :: nx m (y :: l) := rfl
theorem nx_get (m : ℕ) (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length) : get 0 (nx m l) i = get 0 l (i + 1) + m * get 0 l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih => cases l with
    | nil => simp at hi
    | cons y l => rw [nx_cons]; cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)
theorem nx_len (m : ℕ) (l : List ℕ) : (nx m l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => cases l with
    | nil => rfl
    | cons y l => rw [nx_cons, List.length_cons, ih]; simp
theorem itr_get (m n : ℕ) (l : List ℕ) (hl : n ≤ l.length) (b : ℕ) (hb : b < n) : get 0 (itr m n l) b = ∑ k ∈ range (b + 1), b.choose k * (get 0 l k * m ^ (b - k)) := by
  have gen : ∀ (F l : List ℕ), F.length ≤ l.length → ∀ b < F.length, get 0 ((List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => []) (fun _ _ ih l => get 0 l 0 :: fL (nx m l) ih) F : List ℕ → List ℕ) l) b =
      ∑ k ∈ range (b + 1), b.choose k * (get 0 l k * m ^ (b - k)) := fun F => by
    induction F with
    | nil => intro l _ b hb; simp at hb
    | cons a F ih =>
      intro l hl b hb
      simp only [List.length_cons] at hl hb
      change get 0 (get 0 l 0 :: fL (nx m l) _) b = _
      rw [fL_eq]
      cases b with
      | zero => simp [get_eq]
      | succ b =>
        refine (ih (nx m l) (by rw [nx_len]; omega) b (by omega)).trans ?_
        have e : ∀ k ∈ range (b + 1), b.choose k * (get 0 (nx m l) k * m ^ (b - k)) = b.choose k * (get 0 l (k + 1) * m ^ (b + 1 - (k + 1))) + b.choose k * (get 0 l k * m ^ (b + 1 - k)) := fun k hk => by
          have hk := mem_range.mp hk
          rw [nx_get m l k (by omega), show b + 1 - k = (b - k) + 1 by omega, show b + 1 - (k + 1) = b - k by omega, pow_succ]; ring
        rw [sum_congr rfl e, sum_add_distrib, sum_range_succ' (fun k => (b + 1).choose k * (get 0 l k * m ^ (b + 1 - k))) (b + 1)]
        simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib]
        rw [add_assoc]
        congr 1
        rw [sum_range_succ', sum_range_succ (fun k => b.choose (k + 1) * (get 0 l (k + 1) * m ^ (b + 1 - (k + 1)))) b, Nat.choose_succ_self]
        simp
  exact gen (List.range n) l (by simpa using hl) b (by simpa using hb)
theorem tail_get (l : List ℕ) (i : ℕ) : get 0 l.tail i = get 0 l (i + 1) := by cases l <;> rfl
theorem zA_get (o n : ℕ) (F acc : List ℕ) (i : ℕ) (hi : i < n) : get 0 (zA o n F acc) i = get 0 acc i + o * get 0 F i := by
  have gen : ∀ (R F acc : List ℕ) (i : ℕ), i < R.length → get 0 ((List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
      (fun _ _ ih F acc => Nat.add (get 0 acc 0) (Nat.mul o (get 0 F 0)) :: ih (List.tail F) (List.tail acc)) R : List ℕ → List ℕ → List ℕ) F acc) i = get 0 acc i + o * get 0 F i := fun R => by
    induction R with
    | nil => intro _ _ i hi; simp at hi
    | cons a R ih => intro F acc i hi; cases i with
      | zero => rfl
      | succ i => exact (ih F.tail acc.tail i (by simpa using hi)).trans (by rw [tail_get, tail_get])
  exact gen (List.range n) F acc i (by simpa using hi)
theorem zA_len (o n : ℕ) (F acc : List ℕ) : (zA o n F acc).length = n := by
  have gen : ∀ (R F acc : List ℕ), ((List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
      (fun _ _ ih F acc => Nat.add (get 0 acc 0) (Nat.mul o (get 0 F 0)) :: ih (List.tail F) (List.tail acc)) R : List ℕ → List ℕ → List ℕ) F acc).length = R.length := fun R => by
    induction R with
    | nil => intro _ _; rfl
    | cons a R ih => intro F acc; exact congrArg Nat.succ (ih _ _)
  exact (gen (List.range n) F acc).trans (by simp)

/-! ### Terms with a class: which marked leaves are free -/
/-- One term: sign and class, own signatures, other signatures outside the marked leaves. -/
def kyC (s c : ℕ) (o F : List ℕ) : List (List ℕ) := [[Nat.mod s 2, c], o, F]
/-- Sum of the terms of one sign and class, for `a` own signatures. -/
def hA (n a s c : ℕ) (K : List (List (List ℕ))) : List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => cond (Nat.beq (get 0 (get [] r 0) 0) s) (cond (Nat.beq (get 0 (get [] r 0) 1) c) (fN (get 0 (get [] r 1) a) fun o => fL (zA o n (get [] r 2) acc) ih) (ih acc)) (ih acc)) K (tab n fun _ => 0)
/-- Row of totals of one sign; `ms`: weight of the free marked leaves by class. -/
def rwS (n a s : ℕ) (ms : List ℕ) (K : List (List (List ℕ))) : List ℕ := List.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ acc => acc)
  (fun m _ ih c acc => fL (hA n a s c K) fun h => fL (itr m n h) fun g => fL (zA 1 n g acc) fun acc => ih (Nat.succ c) acc) ms 0 (tab n fun _ => 0)
def rowT (n a : ℕ) (ms : List ℕ) (K : List (List (List ℕ))) : List ℕ := sbL n (rwS n a 0 ms K) (rwS n a 1 ms K)
/-- Value of one term. -/
noncomputable def kw (ms : List ℕ) (a b : ℕ) (r : List (List ℕ)) : ℕ := get 0 (get [] r 1) a * ∑ k ∈ range (b + 1), b.choose k * (get 0 (get [] r 2) k * get 0 ms (get 0 (get [] r 0) 1) ^ (b - k))

theorem hA_get (n a s c : ℕ) (K : List (List (List ℕ))) (i : ℕ) (hi : i < n) : get 0 (hA n a s c K) i = (K.map fun r => if get 0 (get [] r 0) 0 = s ∧ get 0 (get [] r 0) 1 = c then get 0 (get [] r 1) a * get 0 (get [] r 2) i else 0).sum ∧ (hA n a s c K).length = n := by
  have gen : ∀ (K : List (List (List ℕ))) (acc : List ℕ), acc.length = n → get 0 ((List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
      (fun r _ ih acc => cond (Nat.beq (get 0 (get [] r 0) 0) s) (cond (Nat.beq (get 0 (get [] r 0) 1) c) (fN (get 0 (get [] r 1) a) fun o => fL (zA o n (get [] r 2) acc) ih) (ih acc)) (ih acc)) K : List ℕ → List ℕ) acc) i =
      get 0 acc i + (K.map fun r => if get 0 (get [] r 0) 0 = s ∧ get 0 (get [] r 0) 1 = c then get 0 (get [] r 1) a * get 0 (get [] r 2) i else 0).sum ∧ ((List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
      (fun r _ ih acc => cond (Nat.beq (get 0 (get [] r 0) 0) s) (cond (Nat.beq (get 0 (get [] r 0) 1) c) (fN (get 0 (get [] r 1) a) fun o => fL (zA o n (get [] r 2) acc) ih) (ih acc)) (ih acc)) K : List ℕ → List ℕ) acc).length = n := fun K => by
    induction K with
    | nil => intro acc h; exact ⟨by simp, h⟩
    | cons r K ih =>
      intro acc h
      rw [List.map_cons, List.sum_cons]
      simp only [cond_beq, fN_eq, fL_eq] at ih ⊢
      by_cases h1 : get 0 (get [] r 0) 0 = s
      · by_cases h2 : get 0 (get [] r 0) 1 = c
        · obtain ⟨e1, e2⟩ := ih (zA (get 0 (get [] r 1) a) n (get [] r 2) acc) (zA_len _ _ _ _)
          rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
          exact ⟨by rw [e1, zA_get _ _ _ _ _ hi, add_assoc], e2⟩
        · rw [if_pos h1, if_neg h2, if_neg fun h => h2 h.2, zero_add]; exact ih acc h
      · rw [if_neg h1, if_neg fun h => h1 h.1, zero_add]; exact ih acc h
  obtain ⟨e1, e2⟩ := gen K (tab n fun _ => 0) (by simp [tab, mp_eq])
  exact ⟨e1.trans (by rw [get_tab 0 _ hi, zero_add]), e2⟩
theorem rwS_get (n a s : ℕ) (ms : List ℕ) (K : List (List (List ℕ))) (hc : ∀ r ∈ K, get 0 (get [] r 0) 1 < ms.length) (b : ℕ) (hb : b < n) :
    get 0 (rwS n a s ms K) b = (K.map fun r => if get 0 (get [] r 0) 0 = s then kw ms a b r else 0).sum := by
  have one : ∀ m c, get 0 (itr m n (hA n a s c K)) b = (K.map fun r => if get 0 (get [] r 0) 0 = s ∧ get 0 (get [] r 0) 1 = c then get 0 (get [] r 1) a * ∑ k ∈ range (b + 1), b.choose k * (get 0 (get [] r 2) k * m ^ (b - k)) else 0).sum := fun m c => by
    rw [itr_get m n _ (hA_get n a s c K b hb).2.ge b hb]
    have : ∀ L : List (List (List ℕ)), ∑ k ∈ range (b + 1), b.choose k * ((L.map fun r => if get 0 (get [] r 0) 0 = s ∧ get 0 (get [] r 0) 1 = c then get 0 (get [] r 1) a * get 0 (get [] r 2) k else 0).sum * m ^ (b - k)) =
        (L.map fun r => if get 0 (get [] r 0) 0 = s ∧ get 0 (get [] r 0) 1 = c then get 0 (get [] r 1) a * ∑ k ∈ range (b + 1), b.choose k * (get 0 (get [] r 2) k * m ^ (b - k)) else 0).sum := fun L => by
      induction L with
      | nil => simp
      | cons r L ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ih]
        split_ifs
        · rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
        · simp only [zero_add]
    rw [← this]
    exact sum_congr rfl fun k hk => by rw [(hA_get n a s c K k (by have := mem_range.mp hk; omega)).1]
  have gen : ∀ (l : List ℕ) (c : ℕ) (acc : List ℕ), get 0 ((List.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ acc => acc)
      (fun m _ ih c acc => fL (hA n a s c K) fun h => fL (itr m n h) fun g => fL (zA 1 n g acc) fun acc => ih (Nat.succ c) acc) l : ℕ → List ℕ → List ℕ) c acc) b =
      get 0 acc b + ∑ i ∈ range l.length, get 0 (itr (get 0 l i) n (hA n a s (c + i) K)) b := fun l => by
    induction l with
    | nil => intro c acc; simp
    | cons m l ih =>
      intro c acc
      simp only [fL_eq] at ih ⊢
      rw [ih, zA_get _ _ _ _ _ hb, List.length_cons, sum_range_succ', one_mul, add_assoc]
      congr 1
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun i _ => by rw [show Nat.succ c + i = c + (i + 1) by omega]; rfl
  refine (gen ms 0 _).trans ?_
  rw [get_tab 0 _ hb, zero_add]
  simp only [one, zero_add]
  clear one gen
  induction K with
  | nil => simp
  | cons r K ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_add_distrib, ih fun r hr => hc r (List.mem_cons_of_mem _ hr)]
    congr 1
    by_cases h : get 0 (get [] r 0) 0 = s
    · simp only [h, true_and, if_true]
      rw [sum_ite_eq, if_pos (mem_range.mpr (hc r List.mem_cons_self))]; rfl
    · simp [h]
/-- **Row of totals.** -/
theorem row_get (n a : ℕ) (ms : List ℕ) (K : List (List (List ℕ))) (hc : ∀ r ∈ K, get 0 (get [] r 0) 0 < 2 ∧ get 0 (get [] r 0) 1 < ms.length) (b : ℕ) (hb : b < n)
    (h0 : 0 ≤ (K.map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw ms a b r).sum) : ((get 0 (rowT n a ms K) b : ℕ) : ℤ) = (K.map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw ms a b r).sum := by
  have e : ((get 0 (rwS n a 0 ms K) b : ℕ) : ℤ) - (get 0 (rwS n a 1 ms K) b : ℕ) = (K.map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw ms a b r).sum := by
    rw [rwS_get n a 0 ms K (fun r hr => (hc r hr).2) b hb, rwS_get n a 1 ms K (fun r hr => (hc r hr).2) b hb, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map, map_sub_sum]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    have := (hc r hr).1
    have : get 0 (get [] r 0) 0 = 0 ∨ get 0 (get [] r 0) 0 = 1 := by omega
    simp only [Function.comp]
    rcases this with h | h <;> rw [h] <;> simp
  unfold rowT sbL
  rw [fL_eq, fL_eq, get_tab 0 _ hb, Nat.sub_eq]
  omega
end P512G
/-! # Packed totals against table entries -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
/-! ### Programs -/
def al {α : Type} (f : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => cond (f a) ih false) l
theorem al_ok {α : Type} {f : α → Bool} {l : List α} (h : al f l = true) : ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    change cond (f b) (al f l) false = true at h
    cases c : f b with
    | false => rw [c] at h; exact absurd h Bool.false_ne_true
    | true => rw [c] at h; intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exacts [c, ih h a ha]
/-- `n` slots: total times `Q * 1024 ^ z` is at most entry times `D`. -/
def ck1 (B P D n : ℕ) : ℕ → ℕ → ℕ → Bool := List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
  (fun _ _ ih Q N E => cond (Nat.ble (Nat.mul (Nat.mod N B) Q) (Nat.mul (Nat.mod E P) D)) (fN (Nat.mul Q 1024) fun Q => fN (Nat.div N B) fun N => fN (Nat.div E P) fun E => ih Q N E) false) (List.range n)
/-- Rows of 29 slots, `s + 1 - x` of them in row `x`. -/
def ck2 (B P D R S s : ℕ) : ℕ → ℕ → ℕ → Bool := List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
  (fun x _ ih Q N E => cond (fN (Nat.mod N R) fun n => fN (Nat.mod E S) fun m => ck1 B P D (Nat.sub (Nat.succ s) x) Q n m) (fN (Nat.mul Q 1024) fun Q => fN (Nat.div N R) fun N => fN (Nat.div E S) fun E => ih Q N E) false) (List.range (Nat.succ s))
theorem ck1_ok {B P D Q n N E : ℕ} (h : ck1 B P D n Q N E = true) : ∀ z < n, N / B ^ z % B * (Q * 1024 ^ z) ≤ E / P ^ z % P * D := by
  have gen : ∀ (l : List ℕ) (Q N E : ℕ), (List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
      (fun _ _ ih Q N E => cond (Nat.ble (Nat.mul (Nat.mod N B) Q) (Nat.mul (Nat.mod E P) D)) (fN (Nat.mul Q 1024) fun Q => fN (Nat.div N B) fun N => fN (Nat.div E P) fun E => ih Q N E) false) l : ℕ → ℕ → ℕ → Bool) Q N E = true →
      ∀ z < l.length, N / B ^ z % B * (Q * 1024 ^ z) ≤ E / P ^ z % P * D := fun l => by
    induction l with
    | nil => intro Q N E _ z hz; simp at hz
    | cons a l ih =>
      intro Q N E h z hz
      change cond (Nat.ble (N % B * Q) (E % P * D)) (List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) _ _ l (Q * 1024) (N / B) (E / P)) false = true at h
      cases c : Nat.ble (N % B * Q) (E % P * D) with
      | false => rw [c] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [c] at h
        rcases z with _ | z
        · simpa using Nat.le_of_ble_eq_true c
        · have := ih _ _ _ h z (by simpa using hz)
          rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_succ', mul_assoc Q, ← pow_succ'] at this
  exact fun z hz => gen (List.range n) Q N E h z (by simpa using hz)
theorem mod_dig {B : ℕ} (N : ℕ) {z w : ℕ} (hz : z < w) : N % B ^ w / B ^ z % B = N / B ^ z % B := by
  rw [show w = z + (1 + (w - z - 1)) by omega, pow_add, Nat.mod_mul_right_div_self, pow_add, pow_one, Nat.mod_mul_right_mod]
theorem ck2_ok {B P D Q s N E : ℕ} (hs : s < 29) (h : ck2 B P D (B ^ 29) (P ^ 29) s Q N E = true) : ∀ x z, x + z ≤ s → N / B ^ (29 * x + z) % B * (Q * 1024 ^ (x + z)) ≤ E / P ^ (29 * x + z) % P * D := by
  have gen : ∀ (n a Q N E : ℕ), (List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
      (fun x _ ih Q N E => cond (fN (Nat.mod N (B ^ 29)) fun n => fN (Nat.mod E (P ^ 29)) fun m => ck1 B P D (Nat.sub (Nat.succ s) x) Q n m)
        (fN (Nat.mul Q 1024) fun Q => fN (Nat.div N (B ^ 29)) fun N => fN (Nat.div E (P ^ 29)) fun E => ih Q N E) false) (List.range' a n) : ℕ → ℕ → ℕ → Bool) Q N E = true →
      ∀ x < n, ∀ z, a + x + z ≤ s → N / B ^ (29 * x + z) % B * (Q * 1024 ^ (x + z)) ≤ E / P ^ (29 * x + z) % P * D := fun n => by
    induction n with
    | zero => intro a Q N E _ x hx; omega
    | succ n ih =>
      intro a Q N E h x hx z hz
      change cond (ck1 B P D (s + 1 - a) Q (N % B ^ 29) (E % P ^ 29)) (List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) _ _ (List.range' (a + 1) n) (Q * 1024) (N / B ^ 29) (E / P ^ 29)) false = true at h
      cases c : ck1 B P D (s + 1 - a) Q (N % B ^ 29) (E % P ^ 29) with
      | false => rw [c] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [c] at h
        rcases x with _ | x
        · have := ck1_ok c z (by omega)
          rwa [mod_dig N (by omega), mod_dig E (by omega), show z = 29 * 0 + z by omega, show 1024 ^ (29 * 0 + z) = 1024 ^ (0 + z) by norm_num] at this
        · have := ih (a + 1) _ _ _ h x (by omega) z (by omega)
          rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show 29 + (29 * x + z) = 29 * (x + 1) + z by ring, mul_assoc Q, ← pow_succ', show x + z + 1 = x + 1 + z by ring] at this
  refine fun x z hx => gen (s + 1) 0 Q N E ?_ x (by omega) z (by omega)
  rw [← List.range_eq_range']; exact h

/-! ### Marked weights -/
/-- Leaf 0 gets weight `Y` and leaf `e` gets `V`. -/
def mk (W : List ℕ) (e Y V : ℕ) : List ℕ := tab 16 fun i => cond (Nat.beq i 0) Y (cond (Nat.beq i e) V (get 0 W i))
def sm (W : List ℕ) : ℕ := an (fun i => get 0 W i) (List.range 16) 0
theorem sm_eq (W : List ℕ) : sm W = ∑ x : Lf, wf W x := by
  unfold sm wf; rw [an_eq, zero_add, sumR, ← Fin.sum_univ_eq_sum_range (fun i => get 0 W i) 16]
/-- Hits of one leaf. -/
def ht {Z : Type} [Fintype Z] (l : Lf) (r : Z → Lf) : ℕ := (univ.filter fun i => r i = l).card
theorem ht_prod {Z : Type} [Fintype Z] (l : Lf) (r : Z → Lf) (Y : ℕ) : (∏ i, if r i = l then Y else 1) = Y ^ ht l r := by rw [prod_ite, prod_const, prod_const_one, mul_one]; rfl
theorem mk_prod (W : List ℕ) {e : Lf} (he : e ≠ 0) (Y V : ℕ) {Z : Type} [Fintype Z] (r : Z → Lf) : ∏ i, wf (mk W e.val Y V) (r i) = (∏ i, wf (mk W e.val 1 1) (r i)) * (Y ^ ht 0 r * V ^ ht e r) := by
  rw [← ht_prod, ← ht_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  generalize r i = x
  unfold wf mk
  rw [get_tab 0 _ x.2, get_tab 0 _ x.2]
  simp only [cond_beq]
  by_cases h0 : x = 0
  · subst h0; simp [he.symm]
  · have h0' : x.val ≠ 0 := fun h => h0 (Fin.ext h)
    by_cases h1 : x = e
    · subst h1; simp [h0, h0']
    · have h1' : x.val ≠ e.val := fun h => h1 (Fin.ext h)
      simp [h0, h0', h1, h1']
/-- Only leaf 0 marked. -/
theorem mk_prod1 (W : List ℕ) (Y : ℕ) {Z : Type} [Fintype Z] (r : Z → Lf) : ∏ i, wf (mk W 16 Y 1) (r i) = (∏ i, wf (mk W 16 1 1) (r i)) * Y ^ ht 0 r := by
  rw [← ht_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  generalize r i = x
  unfold wf mk
  rw [get_tab 0 _ x.2, get_tab 0 _ x.2]
  simp only [cond_beq]
  by_cases h0 : x = 0
  · subst h0; simp
  · have h0' : x.val ≠ 0 := fun h => h0 (Fin.ext h)
    have := x.2
    simp [h0, h0', this.ne]
theorem ht_le {Z : Type} [Fintype Z] (l : Lf) (r : Z → Lf) : ht l r ≤ Fintype.card Z := card_filter_le _ _
theorem all_sum (W : List ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] : ∑ r : Z → Lf, ∏ i, wf W (r i) = sm W ^ Fintype.card Z := by
  rw [sm_eq, ← Fintype.prod_sum fun (_ : Z) x => wf W x, prod_const]; rfl

/-- Weight 1024 at the marked leaves. -/
theorem mk_one (W : List ℕ) {e : Lf} (he : e ≠ 0) (h0 : get 0 W 0 = 1024) (h1 : get 0 W e.val = 1024) {Z : Type} [Fintype Z] (r : Z → Lf) : ∏ i, wf W (r i) = (∏ i, wf (mk W e.val 1 1) (r i)) * 1024 ^ (ht 0 r + ht e r) := by
  have : W.length ≤ W.length := le_rfl
  rw [pow_add, ← mk_prod W he 1024 1024]
  refine prod_congr rfl fun i _ => ?_
  generalize r i = x
  unfold wf mk
  rw [get_tab 0 _ x.2, cond_beq, cond_beq]
  split_ifs with a b
  · rw [a, h0]
  · rw [b, h1]
  · rfl
theorem mk_one1 (W : List ℕ) (h0 : get 0 W 0 = 1024) {Z : Type} [Fintype Z] (r : Z → Lf) : ∏ i, wf W (r i) = (∏ i, wf (mk W 16 1 1) (r i)) * 1024 ^ ht 0 r := by
  rw [← mk_prod1 W 1024]
  refine prod_congr rfl fun i _ => ?_
  generalize r i = x
  unfold wf mk
  rw [get_tab 0 _ x.2, cond_beq, cond_beq, if_neg x.2.ne]
  split_ifs with a
  · rw [a, h0]
  · rfl
theorem mk_le {M : Type} [Fintype M] (W : List ℕ) (e : ℕ) (h0 : get 0 W 0 = 1024) (h1 : e < 16 → get 0 W e = 1024) (r : M → Lf) : ∏ i, wf (mk W e 1 1) (r i) ≤ ∏ i, wf W (r i) := prod_le_prod' fun i _ => by
  generalize r i = x
  unfold wf mk
  rw [get_tab 0 _ x.2, cond_beq, cond_beq]
  split_ifs with a b
  · rw [a, h0]; norm_num
  · rw [b, h1 (b ▸ x.2)]; norm_num
  · rfl
/-- Total over the outcomes with given hits. -/
theorem slot2 {Z : Type} [Fintype Z] [DecidableEq Z] (W : List ℕ) {e : Lf} (he : e ≠ 0) (h0 : get 0 W 0 = 1024) (h1 : get 0 W e.val = 1024) {B G N : ℕ} (g : (Z → Lf) → ℕ) (hg : ∀ r, g r ≤ G) (hB : G * sm W ^ Fintype.card Z < B) (hs : Fintype.card Z < 29)
    (hN : N = ∑ r : Z → Lf, g r * ∏ i, wf (mk W e.val (B ^ 29) B) (r i)) {x z : ℕ} (hz : z ≤ 28) : N / B ^ (29 * x + z) % B * 1024 ^ (x + z) = ∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then g r * ∏ i, wf W (r i) else 0 := by
  have e1 : N = ∑ r : Z → Lf, (g r * ∏ i, wf (mk W e.val 1 1) (r i)) * B ^ (29 * ht 0 r + ht e r) := hN.trans (sum_congr rfl fun r _ => by rw [mk_prod W he, pow_add, pow_mul, mul_assoc])
  rw [e1, dig _ _ (lt_of_le_of_lt ?_ hB), sum_mul]
  · refine sum_congr rfl fun r _ => ?_
    have := ht_le e r
    by_cases c : ht 0 r = x ∧ ht e r = z
    · rw [if_pos c, if_pos (by rw [c.1, c.2]), mk_one W he h0 h1 r, c.1, c.2, mul_assoc]
    · rw [if_neg c, if_neg fun h => c (by constructor <;> omega), zero_mul]
  · rw [← all_sum, mul_sum]; exact sum_le_sum fun r _ => Nat.mul_le_mul (hg r) (mk_le W e.val h0 (fun _ => h1) r)
theorem slot1 {Z : Type} [Fintype Z] [DecidableEq Z] (W : List ℕ) (h0 : get 0 W 0 = 1024) {B G N : ℕ} (g : (Z → Lf) → ℕ) (hg : ∀ r, g r ≤ G) (hB : G * sm W ^ Fintype.card Z < B)
    (hN : N = ∑ r : Z → Lf, g r * ∏ i, wf (mk W 16 B 1) (r i)) (x : ℕ) : N / B ^ x % B * 1024 ^ x = ∑ r : Z → Lf, if ht 0 r = x then g r * ∏ i, wf W (r i) else 0 := by
  rw [hN.trans (sum_congr rfl fun r _ => by rw [mk_prod1 W, ← mul_assoc]), dig _ _ (lt_of_le_of_lt ?_ hB), sum_mul]
  · refine sum_congr rfl fun r _ => ?_
    split_ifs with c
    · rw [mk_one1 W h0 r, c, mul_assoc]
    · exact zero_mul _
  · rw [← all_sum, mul_sum]; exact sum_le_sum fun r _ => Nat.mul_le_mul (hg r) (mk_le W 16 h0 (fun h => absurd h (lt_irrefl _)) r)
end P512G
/-! # The programs with the marked leaves added last -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
/-- `U`: weights of the other signatures, 0 at the marked leaves. -/
def kyBU (A n : ℕ) (U : List ℕ) (e d : ℕ) (S R As : List ℕ) (G : T4) (C : List T4) : List (List (List ℕ)) :=
  app (fm (fun i => mp (fun j => fL (get [] (sbs (lvs d)) i) fun K => fL (get [] (sbs (lvs d)) j) fun L => kyC (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) 0 (p0 A d i j S R G C) (bcP n (bcP n (shL n U d As) (sdL n U d 0 K)) (sdL n U d e L))) (nsb d)) (nsb d))
  (kyC (lnL As) 3 (xT A (gc d S) (get [] (get [] G 0) 0)) (bcP n (bcP n (shL n U d As) (sxL n U d 0)) (sxL n U d e)) ::
  app (mp (fun i => fL (get [] (sbs (lvs d)) i) fun K => kyC (Nat.succ (Nat.add (lnL As) (lnL K))) 1 (xT A (g1 d S S) (get [] (get [] G 1) i)) (bcP n (bcP n (shL n U d As) (sdL n U d 0 K)) (sxL n U d e))) (nsb d))
    (mp (fun i => fL (get [] (sbs (lvs d)) i) fun K => kyC (Nat.succ (Nat.add (lnL As) (lnL K))) 2 (xT A (g1 d S R) (get [] (get [] G 1) i)) (bcP n (bcP n (shL n U d As) (sxL n U d 0)) (sdL n U d e K))) (nsb d)))
def kyU (A n : ℕ) (W U : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (swL W e) fun R =>
  fm (fun i => fL (get [] (sbs (List.range d)) i) fun As => kyBU A n U e d S R As (get [] G i) (get [] C i)) (List.range (Nat.pow 2 d))
def msW (W : List ℕ) (e : ℕ) : List ℕ := [Nat.add (get 0 W 0) (get 0 W e), get 0 W 0, get 0 W e, 0]
/-- One target leaf. -/
def kyOU (A n : ℕ) (G : List (List (List ℕ))) (W U : List ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S =>
  tab 16 fun i => kyC (lnL (get [] (sbs (List.range 4)) i)) 0 (owG A S (get [] G i)) (shL n U 4 (get [] (sbs (List.range 4)) i))

section
attribute [local instance 10] Classical.propDecidable
theorem kw_C (ms : List ℕ) (a b s c : ℕ) (o F : List ℕ) : (-1 : ℤ) ^ get 0 (get [] (kyC s c o F) 0) 0 * kw ms a b (kyC s c o F) = (-1) ^ s * (get 0 o a * ∑ k ∈ range (b + 1), (b.choose k : ℤ) * ((get 0 F k : ℕ) * ((get 0 ms c : ℕ) : ℤ) ^ (b - k))) := by
  change (-1 : ℤ) ^ (s % 2) * ((_ : ℕ) : ℤ) = _
  rw [← neg_one_pow_eq_pow_mod_two]
  unfold kw; push_cast; rfl
theorem HP_e {n : ℕ} {F : List ℕ} {P Q : ℤ[X]} (h : HP n F P) (e : P = Q) : HP n F Q := e ▸ h
/-- A term with a free marked leaf. -/
theorem kw_kv {n : ℕ} {ms F F' : List ℕ} {P : ℤ[X]} {c : ℕ} (h : HP n F P) (h' : HP n F' (P * X ^ get 0 ms c)) {b : ℕ} (hb : b < n) (a s : ℕ) (o : List ℕ) :
    (-1 : ℤ) ^ get 0 (get [] (kyC s c o F) 0) 0 * kw ms a b (kyC s c o F) = kv a b (kyE s o F') := by
  rw [kw_C, kv_E, h' b hb]
  beta_reduce
  rw [ev_mul]
  congr 2
  exact sum_congr rfl fun k hk => by have := h k (by have := mem_range.mp hk; omega); beta_reduce at this; rw [this, ev_X]
variable {W U : List ℕ} {e : Lf} (he : e ≠ 0) (hU : ∀ x : Lf, x ≠ 0 → x ≠ e → wf U x = wf W x) (U0 : wf U 0 = 0) (Ue : wf U e = 0)
include he hU
theorem ap_out {l : Lf} {k : ℕ} (h0 : lv l 0 ≠ k) (h1 : lv l e ≠ k) : aP (wf U) (Dk l k) = aP (wf W) (Dk l k) ∧ uP (wf U) (Dk l k) = uP (wf W) (Dk l k) := by
  have e1 : ∀ x ∈ Dk l k, wf U x = wf W x := fun x hx => hU x (fun c => h0 (c ▸ mem_Dk.mp hx)) fun c => h1 (c ▸ mem_Dk.mp hx)
  unfold aP uP
  exact ⟨prod_congr rfl fun x hx => by rw [e1 x hx], prod_congr rfl fun x hx => by rw [e1 x hx]⟩
theorem sh_out (As : Finset ℕ) : shP (wf U) (lv 0 e) As = shP (wf W) (lv 0 e) As := prod_congr rfl fun k hk => by
  have hk := mem_range.mp hk
  have := d_lt e he
  obtain ⟨a, b⟩ := ap_out he hU (l := 0) (k := k) (by have : lv 0 0 = 4 := rfl; omega) (by omega)
  rw [a, b]
omit hU in
theorem lv_out {l : Lf} (hl : l = 0 ∨ l = e) {k : ℕ} (hk : k ∈ Ioo (lv 0 e) 4) : lv l 0 ≠ k ∧ lv l e ≠ k := by
  have hk := mem_Ioo.mp hk
  have s : ∀ e : Lf, lv e 0 = lv 0 e ∧ lv e e = 4 := by decide
  rcases hl with rfl | rfl
  · have := (s 0).2; constructor <;> omega
  · have := s l; constructor <;> omega
theorem sx_out {l : Lf} (hl : l = 0 ∨ l = e) : sxP (wf U) (lv 0 e) l = sxP (wf W) (lv 0 e) l := prod_congr rfl fun k hk => by
  obtain ⟨a, b⟩ := lv_out he hl hk
  exact (ap_out he hU a b).2
theorem sd_out {l : Lf} (hl : l = 0 ∨ l = e) (Ul : wf U l = 0) (A : Finset ℕ) : sdP (wf W) (lv 0 e) l A = sdP (wf U) (lv 0 e) l A * X ^ wf W l := by
  unfold sdP
  have q : ∀ w : Lf → ℕ, aP w (Dk l 4) = X ^ w l := fun w => by rw [lf4, aP, prod_singleton]
  rw [q, q, Ul, pow_zero, mul_one]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  obtain ⟨a, b⟩ := lv_out he hl hk
  obtain ⟨a, b⟩ := ap_out he hU a b
  rw [a, b]
include U0 Ue
theorem kyU_sum {A n : ℕ} (hn : n ≤ 30) (G : List T4) (C : List (List T4)) {a b : ℕ} (hb : b < n) :
    ((kyU A n W U e.val (lv 0 e) G C).map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw (msW W e.val) a b r).sum = ((kyG A n W e.val (lv 0 e) G C).map (kv a b)).sum := by
  have hd := d_lt e he
  have sh := fun W As => HP_sh hn W (by omega : lv 0 e < 5) As
  have m0 : get 0 (msW W e.val) 0 = wf W 0 + wf W e := rfl
  unfold kyU kyG
  simp only [fL_eq, fm_eq, flat_sum]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  generalize get [] (sbs (List.range (lv 0 e))) i = As
  unfold kyBU kyB
  simp only [app_eq, fm_eq, mp_eq, List.map_append, List.sum_append, flat_sum, List.map_cons, List.sum_cons, List.map_map]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun i _ => congrArg List.sum (List.map_congr_left fun j _ => ?_))
    simp only [Function.comp, fL_eq]
    generalize get [] (sbs (lvs (lv 0 e))) i = K
    generalize get [] (sbs (lvs (lv 0 e))) j = L
    refine kw_kv (HP3 hn (sh U As) (HP_sd hn U (lv 0 e) 0 K) (HP_sd hn U (lv 0 e) e L)) ?_ hb a _ _
    have := HP3 hn (sh W As) (HP_sd hn W (lv 0 e) 0 K) (HP_sd hn W (lv 0 e) e L)
    rw [sd_out he hU (Or.inl rfl) U0, sd_out he hU (Or.inr rfl) Ue, ← sh_out he hU] at this
    rw [m0, pow_add]; exact HP_e this (by ring)
  congr 1
  · refine kw_kv (HP3 hn (sh U As) (HP_sx hn U (lv 0 e) 0) (HP_sx hn U (lv 0 e) e)) ?_ hb a _ _
    have := HP3 hn (sh W As) (HP_sx hn W (lv 0 e) 0) (HP_sx hn W (lv 0 e) e)
    rw [← sx_out he hU (Or.inl rfl), ← sx_out he hU (Or.inr rfl), ← sh_out he hU] at this
    rw [show get 0 (msW W e.val) 3 = 0 from rfl, pow_zero, mul_one]; exact this
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, fL_eq]
    generalize get [] (sbs (lvs (lv 0 e))) i = K
    refine kw_kv (HP3 hn (sh U As) (HP_sd hn U (lv 0 e) 0 K) (HP_sx hn U (lv 0 e) e)) ?_ hb a _ _
    have := HP3 hn (sh W As) (HP_sd hn W (lv 0 e) 0 K) (HP_sx hn W (lv 0 e) e)
    rw [sd_out he hU (Or.inl rfl) U0, ← sx_out he hU (Or.inr rfl), ← sh_out he hU] at this
    rw [show get 0 (msW W e.val) 1 = wf W 0 from rfl]; exact HP_e this (by ring)
  · refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, fL_eq]
    generalize get [] (sbs (lvs (lv 0 e))) i = K
    refine kw_kv (HP3 hn (sh U As) (HP_sx hn U (lv 0 e) 0) (HP_sd hn U (lv 0 e) e K)) ?_ hb a _ _
    have := HP3 hn (sh W As) (HP_sx hn W (lv 0 e) 0) (HP_sd hn W (lv 0 e) e K)
    rw [sd_out he hU (Or.inr rfl) Ue, ← sx_out he hU (Or.inl rfl), ← sh_out he hU] at this
    rw [show get 0 (msW W e.val) 2 = wf W e from rfl]; exact HP_e this (by ring)
omit he hU U0 Ue
theorem kyU_sg (A n : ℕ) (W U : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : ∀ r ∈ kyU A n W U e d G C, get 0 (get [] r 0) 0 < 2 ∧ get 0 (get [] r 0) 1 < (msW W e).length := by
  have k : ∀ s c o F, c < 4 → get 0 (get [] (kyC s c o F) 0) 0 < 2 ∧ get 0 (get [] (kyC s c o F) 0) 1 < (msW W e).length := fun s c o F hc => ⟨Nat.mod_lt s (by norm_num), hc⟩
  unfold kyU
  simp only [fL_eq, fm_eq]
  intro r hr
  obtain ⟨As, _, hr⟩ := List.mem_flatMap.mp hr
  simp only [kyBU, app_eq, fm_eq, mp_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, fL_eq] at hr
  rcases hr with ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact k _ _ _ _ (by norm_num)
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
/-- **Two leaves: the row program.** -/
theorem rowU_ok {A n : ℕ} (hA : A ≤ 30) (hn : n ≤ 30) {W U : List ℕ} {e : Lf} (he : e ≠ 0) (hU : ∀ x : Lf, x ≠ 0 → x ≠ e → wf U x = wf W x) (U0 : wf U 0 = 0) (Ue : wf U e = 0)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) {n' : ℕ} (hn' : n' ≤ n) (hb' : Fintype.card Z - M.card < n') :
    ((get 0 (rowT n' M.card (msW W e.val) (kyU A n W U e.val (lv 0 e) (gTB NT cp (lv 0 e)) (gTC NT cp (lv 0 e)))) (Fintype.card Z - M.card) : ℕ) : ℤ) = ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) := by
  have e1 : ((kyU A n W U e.val (lv 0 e) (gTB NT cp (lv 0 e)) (gTC NT cp (lv 0 e))).map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw (msW W e.val) M.card (Fintype.card Z - M.card) r).sum = ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) := by
    rw [kyU_sum he hU U0 Ue hn _ _ hb, kyG_eq NT cp W e.val (d_lt e he) ha, kyT_sum h hA hn W he M ha hb]
  rw [row_get n' M.card _ _ (kyU_sg A n W U e.val (lv 0 e) _ _) _ hb' ?_, e1]
  rw [e1]; exact sum_nonneg fun r _ => mul_nonneg (cn2_nonneg M 0 e r) (prod_nonneg fun i _ => by positivity)
variable {T : Type} [Fintype T] {m : ℕ} {z : T → ℕ → ℕ} (hT : Tg cp NT m z)
include hT
/-- **One leaf: the row program.** -/
theorem rowO_ok {A n : ℕ} (hn : n ≤ 30) {W U : List ℕ} (hU : ∀ x : Lf, x ≠ 0 → wf U x = wf W x)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) {n' : ℕ} (hn' : n' ≤ n) (hb' : Fintype.card Z - M.card < n') :
    ((get 0 (rowT n' M.card [get 0 W 0] (kyOU A n (grT NT cp m) W U)) (Fintype.card Z - M.card) : ℕ) : ℤ) = ∑ r : Z → Lf, (∑ τ, ∑ v : M → V, ind (cov dg M (z τ) 0 r v)) * ∏ i, (wf W (r i) : ℤ) := by
  have e1 : ((kyOU A n (grT NT cp m) W U).map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw [get 0 W 0] M.card (Fintype.card Z - M.card) r).sum = ∑ r : Z → Lf, (∑ τ, ∑ v : M → V, ind (cov dg M (z τ) 0 r v)) * ∏ i, (wf W (r i) : ℤ) := by
    rw [← kyO_sum h hT hn W M ha hb]
    unfold kyOU kyO
    simp only [fL_eq, tab, mp_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp]
    generalize get [] (sbs (List.range 4)) i = K
    refine kw_kv (HP_sh hn U (d := 4) (by norm_num) K) ?_ hb _ _ _
    have f := Hd_bc hn (HP_sh hn W (d := 4) (by norm_num) K) (HP_a hn W 0 (k := 4) (by norm_num))
    rw [bcZ_ev] at f
    have s : shP (wf U) 4 K.toFinset = shP (wf W) 4 K.toFinset := prod_congr rfl fun k hk => by
      have e1 : ∀ x ∈ Dk 0 k, wf U x = wf W x := fun x hx => hU x fun c => by
        have := mem_Dk.mp hx; rw [c] at this; have := mem_range.mp hk; have : lv 0 0 = 4 := rfl; omega
      unfold aP uP
      rw [prod_congr rfl fun x hx => by rw [e1 x hx], prod_congr (s₁ := Dk 0 k) (f := fun x => (X ^ wf U x - 1 : ℤ[X])) rfl fun x hx => by rw [e1 x hx]]
    rw [lf4, aP, prod_singleton, ← s] at f
    exact f
  rw [row_get n' M.card _ _ (fun r hr => ?_) _ hb' ?_, e1]
  · rw [e1]; exact sum_nonneg fun r _ => mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) (prod_nonneg fun i _ => by positivity)
  · unfold kyOU at hr
    rw [fL_eq, tab, mp_eq] at hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.mod_lt _ (by norm_num), by norm_num [kyC, get]⟩
end
end P512G
/-! # Checked tables -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
def fLL {β : Type} (l : List (List ℕ)) : (List (List ℕ) → β) → β :=
  List.rec (motive := fun _ => (List (List ℕ) → β) → β) (fun k => k []) (fun a _ ih k => fL a fun a => ih fun l => k (a :: l)) l
def fL3 {β : Type} (l : List (List (List ℕ))) : (List (List (List ℕ)) → β) → β :=
  List.rec (motive := fun _ => (List (List (List ℕ)) → β) → β) (fun k => k []) (fun a _ ih k => fLL a fun a => ih fun l => k (a :: l)) l
theorem fLL_eq {β : Type} (l : List (List ℕ)) (k : List (List ℕ) → β) : fLL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (fL_eq _ _).trans (ih _)
theorem fL3_eq {β : Type} (l : List (List (List ℕ))) (k : List (List (List ℕ)) → β) : fL3 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (fLL_eq _ _).trans (ih _)
/-- Column range of row `a`. -/
def cc (n q a : ℕ) : ℕ := cond (Nat.ble n (Nat.sub (Nat.succ q) a)) n (Nat.sub (Nat.succ q) a)
def cols (n q a : ℕ) : List ℕ := List.range (cc n q a)
def ok1 (A c q B : ℕ) (W : List ℕ) : Bool := cond (Nat.ble 1 (sm W)) (cond (Nat.ble 1 c) (Nat.ble (Nat.succ (Nat.mul (Nat.pow c (Nat.succ A)) (Nat.pow (sm W) q))) B) false) false
/-- Wide slots; weight 1024 at the marked leaves 0 and `e`. -/
def ok0 (A c q B e : ℕ) (W : List ℕ) : Bool := cond (cond (Nat.beq (get 0 W 0) 1024) (Nat.beq (get 0 W e) 1024) false) (ok1 A c q B W) false
/-- Two leaves: `T[a][b]` for `a < A` own and `b` other signatures, `T[A][s]` for more own signatures; slot `29 x + z` of base `P`, scale `Q`. -/
def chT (A n q c B P Q : ℕ) (W : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) (T : List (List ℕ)) : Bool := fN (Nat.pow B 29) fun R => fN (Nat.pow P 29) fun S => fL (mk W e R B) fun W' =>
  cond (ok0 A c q B e W) (cond (fL3 (kyU A n W' (mk W e 0 0) e d G C) fun K => fL (msW W' e) fun ms => al (fun a => fL (rowT (cc n q a) a ms K) fun l => al (fun b => fN (Nat.mul (Nat.pow c (Nat.add a 2)) (Nat.pow 16384 (Nat.add a b))) fun D => fN (get 0 l b) fun N =>
    ck2 B P D R S (Nat.add a b) Q N (get 0 (get [] T a) b)) (cols n q a)) (List.range A))
    (al (fun s => fN (Nat.pow 16384 s) fun D => fN (Nat.pow (sm W') s) fun N => ck2 B P D R S s Q N (get 0 (get [] T A) s)) (List.range (Nat.succ q))) false) false
/-- One leaf: slot `x`; `m` target words. -/
def chO (A n q c m B P Q : ℕ) (W : List ℕ) (G : List (List (List ℕ))) (T : List (List ℕ)) : Bool := fL (mk W 16 B 1) fun W' =>
  cond (ok0 A c q B 0 W) (cond (fL3 (kyOU A n G W' (mk W 16 0 0)) fun K => fL [get 0 W' 0] fun ms => al (fun a => fL (rowT (cc n q a) a ms K) fun l => al (fun b => fN (Nat.mul (Nat.pow c (Nat.add a m)) (Nat.pow 16384 (Nat.add a b))) fun D => fN (get 0 l b) fun N =>
    ck1 B P D (Nat.succ (Nat.add a b)) Q N (get 0 (get [] T a) b)) (cols n q a)) (List.range A))
    (al (fun s => fN (Nat.pow 16384 s) fun D => fN (Nat.pow (sm W') s) fun N => ck1 B P D (Nat.succ s) Q N (get 0 (get [] T A) s)) (List.range (Nat.succ q))) false) false
/-- Table entry. -/
def rd (A P : ℕ) (T : List (List ℕ)) (a b k : ℕ) : ℕ := (if a < A then get 0 (get [] T a) b else get 0 (get [] T A) (a + b)) / P ^ k % P

/-! Generators (compiled only). -/
def cdv (n d : ℕ) : ℕ := (n + (d - 1)) / d
def pk1 (B P D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, Q, N => cdv (N % B * Q) D + P * pk1 B P D n (Q * 1024) (N / B)
def pk2 (B P D R S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, Q, N => pk1 B P D (n + 1) Q (N % R) + S * pk2 B P D R S n (Q * 1024) (N / R)
def gnT (A n q c B P Q : ℕ) (W : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : List (List ℕ) :=
  let R := B ^ 29; let S := P ^ 29; let W' := mk W e R B; let K := kyU A n W' (mk W e 0 0) e d G C; let ms := msW W' e
  ((List.range A).map fun a => let l := rowT (cc n q a) a ms K; (cols n q a).map fun b => pk2 B P (c ^ (a + 2) * 16384 ^ (a + b)) R S (a + b + 1) Q (get 0 l b)) ++ [(List.range (q + 1)).map fun s => pk2 B P (16384 ^ s) R S (s + 1) Q (sm W' ^ s)]
def gnO (A n q c m B P Q : ℕ) (W : List ℕ) (G : List (List (List ℕ))) : List (List ℕ) :=
  let W' := mk W 16 B 1; let K := kyOU A n G W' (mk W 16 0 0); let ms := [get 0 W' 0]
  ((List.range A).map fun a => let l := rowT (cc n q a) a ms K; (cols n q a).map fun b => pk1 B P (c ^ (a + m) * 16384 ^ (a + b)) (a + b + 1) Q (get 0 l b)) ++ [(List.range (q + 1)).map fun s => pk1 B P (16384 ^ s) (s + 1) Q (sm W' ^ s)]

theorem cnd {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> simp_all
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
theorem ind_le1 (p : Prop) : ind p ≤ 1 := by by_cases h : p; · rw [ind_t h]
                                             · rw [ind_f h]; exact zero_le_one
theorem cn2_le {Z : Type} [DecidableEq Z] (M : Finset Z) (l m : Lf) (r : Z → Lf) : cn2 dg M l m r ≤ (Fintype.card V : ℤ) ^ (M.card + 2) := by
  unfold cn2
  calc _ ≤ ∑ v : M → V, ∑ w : V, ∑ y : V, (1 : ℤ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
        rw [← ind_and]; exact ind_le1 _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_coe]; push_cast; ring
theorem cc_ok {n q a b : ℕ} (hb : b < n) (hq : a + b ≤ q) : b < cc n q a ∧ cc n q a ≤ n := by
  unfold cc; rw [cond_ble, Nat.sub_eq]; split_ifs <;> omega
theorem cols_mem {n q a b : ℕ} (hb : b < n) (hq : a + b ≤ q) : b ∈ cols n q a := List.mem_range.mpr (cc_ok hb hq).1
theorem ok0_w {A c q B e : ℕ} {W : List ℕ} (h : ok0 A c q B e W = true) : get 0 W 0 = 1024 ∧ get 0 W e = 1024 ∧ ok1 A c q B W = true := by
  obtain ⟨h1, h2⟩ := cnd h
  obtain ⟨h1, h3⟩ := cnd h1
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h3, h2⟩
theorem ok0_ok {A c q B : ℕ} {W : List ℕ} (h : ok1 A c q B W = true) {g s : ℕ} (hg : g ≤ c ^ (A + 1)) (hs : s ≤ q) : g * sm W ^ s < B := by
  obtain ⟨h1, h2⟩ := cnd h
  obtain ⟨h2, h3⟩ := cnd h2
  exact lt_of_le_of_lt (Nat.mul_le_mul hg (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true h1) hs)) (Nat.le_of_ble_eq_true h3)
include h
/-- **Two leaves**: a table that passes the check bounds the sum. -/
theorem law2 {A n q B P Q d : ℕ} {W : List ℕ} {T : List (List ℕ)} {G : List T4} {C : List (List T4)} {e : Lf} (he : e ≠ 0) (hd : lv 0 e = d) (hG : gTB NT cp d = G) (hC : gTC NT cp d = C) (hA : A ≤ 30) (hn : n ≤ 30) (hq : q < 29)
    (ck : chT A n q (Fintype.card V) B P Q W e.val d G C T = true) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (hs : Fintype.card Z ≤ q) (hb : M.card < A → Fintype.card Z - M.card < n) {x z : ℕ} (hx : x + z ≤ Fintype.card Z) :
    (∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) else 0) * Q ≤ rd A P T M.card (Fintype.card Z - M.card) (29 * x + z) * ((Fintype.card V : ℤ) ^ (M.card + 2) * 16384 ^ Fintype.card Z) := by
  subst hd; subst hG; subst hC
  have Ms : M.card ≤ Fintype.card Z := card_le_univ M
  unfold chT at ck
  rw [fN_eq, fN_eq, fL_eq] at ck
  obtain ⟨c0, ck⟩ := cnd ck
  obtain ⟨w0, w1, c0⟩ := ok0_w c0
  obtain ⟨c1, c2⟩ := cnd ck
  by_cases c : M.card < A
  · rw [fL3_eq, fL_eq] at c1
    have c3 := al_ok c1 M.card (List.mem_range.mpr c)
    rw [fL_eq] at c3
    have c3 := al_ok c3 (Fintype.card Z - M.card) (cols_mem (hb c) (by omega))
    rw [fN_eq, fN_eq] at c3
    obtain ⟨d1, d2⟩ := cc_ok (hb c) (show M.card + (Fintype.card Z - M.card) ≤ q by omega)
    have wU : ∀ Y V' : ℕ, ∀ x : Lf, wf (mk W e.val Y V') x = if x = 0 then Y else if x = e then V' else wf W x := fun Y V' x => by
      unfold wf mk; rw [get_tab 0 _ x.2, cond_beq, cond_beq]
      exact if_congr (by rw [Fin.ext_iff]; rfl) rfl (if_congr (by rw [Fin.ext_iff]) rfl rfl)
    have t := rowU_ok h hA hn (W := mk W e.val (Nat.pow B 29) B) (U := mk W e.val 0 0) he (fun x h0 h1 => by rw [wU, wU, if_neg h0, if_neg h1, if_neg h0, if_neg h1]) (by rw [wU, if_pos rfl])
      (by rw [wU, if_neg he, if_pos rfl]) M c (hb c) d2 d1
    generalize get 0 (rowT (cc n q M.card) M.card (msW (mk W e.val (Nat.pow B 29) B) e.val) (kyU A n (mk W e.val (Nat.pow B 29) B) (mk W e.val 0 0) e.val (lv 0 e) (gTB NT cp (lv 0 e)) (gTC NT cp (lv 0 e)))) (Fintype.card Z - M.card) = N at t c3
    have ms : Nat.add M.card (Fintype.card Z - M.card) = Fintype.card Z := by simp only [Nat.add_eq]; omega
    rw [ms] at c3
    have k := ck2_ok (by omega) c3 x z hx
    have g : ∀ r : Z → Lf, (((cn2 dg M 0 e r).toNat : ℕ) : ℤ) = cn2 dg M 0 e r := fun r => Int.toNat_of_nonneg (cn2_nonneg M 0 e r)
    rw [mul_comm Q, ← mul_assoc, slot2 W he w0 w1 (G := Fintype.card V ^ (M.card + 2)) (fun r => (cn2 dg M 0 e r).toNat) (fun r => by have := cn2_le (dg := dg) M 0 e r; zify; rw [g]; exact this)
      (ok0_ok c0 (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1) (by omega)) hs) (by omega) (by zify; rw [t]; exact sum_congr rfl fun r _ => by rw [g]; push_cast; rfl) (by omega)] at k
    unfold rd; rw [if_pos c]
    have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
    refine Eq.trans_le ?_ (k.trans_eq ?_)
    · push_cast; congr 1; exact sum_congr rfl fun r _ => by split_ifs; exacts [by rw [g], rfl]
    · simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; push_cast; rfl
  · have c3 := al_ok c2 (Fintype.card Z) (List.mem_range.mpr (by omega))
    rw [fN_eq, fN_eq] at c3
    have k := ck2_ok (by omega) c3 x z hx
    rw [mul_comm Q, ← mul_assoc, slot2 W he w0 w1 (G := 1) (fun _ => 1) (fun _ => le_rfl) (ok0_ok c0 (Nat.one_le_pow _ _ (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1)) hs) (by omega)
      (by simp only [Nat.pow_eq]; rw [← all_sum]; exact sum_congr rfl fun r _ => (one_mul _).symm) (by omega)] at k
    unfold rd; rw [if_neg c, Nat.add_sub_cancel' Ms]
    have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
    push_cast at k
    have l : (∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) else 0) ≤ (Fintype.card V : ℤ) ^ (M.card + 2) * ∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then 1 * ∏ i, (wf W (r i) : ℤ) else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · rw [one_mul]; exact mul_le_mul_of_nonneg_right (cn2_le M 0 e r) (prod_nonneg fun i _ => by positivity)
      · simp
    calc _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
      _ = (Fintype.card V : ℤ) ^ (M.card + 2) * ((∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then 1 * ∏ i, (wf W (r i) : ℤ) else 0) * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by simp only [Nat.pow_eq]; push_cast; ring
variable {Tt : Type} [Fintype Tt] {m : ℕ} {zt : Tt → ℕ → ℕ} (hT : Tg cp NT m zt)
include hT
/-- **One leaf.** -/
theorem law1 {A n q B P Q : ℕ} {W : List ℕ} {T : List (List ℕ)} {G : List (List (List ℕ))} (hG : grT NT cp m = G) (hm : m ≤ 2) (hc : Fintype.card Tt = Fintype.card V ^ m) (hn : n ≤ 30)
    (ck : chO A n q (Fintype.card V) m B P Q W G T = true) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (hs : Fintype.card Z ≤ q) (hb : M.card < A → Fintype.card Z - M.card < n) {x : ℕ} (hx : x ≤ Fintype.card Z) (hA : 2 ≤ A) :
    (∑ r : Z → Lf, if ht 0 r = x then (∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v)) * ∏ i, (wf W (r i) : ℤ) else 0) * Q ≤ rd A P T M.card (Fintype.card Z - M.card) x * ((Fintype.card V : ℤ) ^ (M.card + m) * 16384 ^ Fintype.card Z) := by
  subst hG
  have Ms : M.card ≤ Fintype.card Z := card_le_univ M
  have n0 : ∀ r : Z → Lf, 0 ≤ ∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v) := fun r => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have le : ∀ r : Z → Lf, ∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v) ≤ (Fintype.card V : ℤ) ^ (M.card + m) := fun r =>
    calc _ ≤ ∑ τ : Tt, ∑ v : M → V, (1 : ℤ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => ind_le1 _
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_coe, hc]; push_cast; ring
  unfold chO at ck
  rw [fL_eq] at ck
  obtain ⟨c0, ck⟩ := cnd ck
  obtain ⟨w0, w1, c0⟩ := ok0_w c0
  obtain ⟨c1, c2⟩ := cnd ck
  by_cases c : M.card < A
  · rw [fL3_eq, fL_eq] at c1
    have c3 := al_ok c1 M.card (List.mem_range.mpr c)
    rw [fL_eq] at c3
    have c3 := al_ok c3 (Fintype.card Z - M.card) (cols_mem (hb c) (by omega))
    rw [fN_eq, fN_eq] at c3
    obtain ⟨d1, d2⟩ := cc_ok (hb c) (show M.card + (Fintype.card Z - M.card) ≤ q by omega)
    have wU : ∀ Y V' : ℕ, ∀ x : Lf, x ≠ 0 → wf (mk W 16 Y V') x = wf W x := fun Y V' x hx => by
      unfold wf mk; rw [get_tab 0 _ x.2, cond_beq, cond_beq, if_neg (show ¬x.val = 0 from fun h => hx (Fin.ext h)), if_neg x.2.ne]
    have t := rowO_ok h hT (A := A) hn (W := mk W 16 B 1) (U := mk W 16 0 0) (fun x h0 => by rw [wU _ _ x h0, wU _ _ x h0]) M c (hb c) d2 d1
    generalize get 0 (rowT (cc n q M.card) M.card [get 0 (mk W 16 B 1) 0] (kyOU A n (grT NT cp m) (mk W 16 B 1) (mk W 16 0 0))) (Fintype.card Z - M.card) = N at t c3
    have ms : Nat.add M.card (Fintype.card Z - M.card) = Fintype.card Z := by simp only [Nat.add_eq]; omega
    rw [ms] at c3
    have k := ck1_ok c3 x (Nat.lt_succ_of_le hx)
    have g : ∀ r : Z → Lf, (((∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v)).toNat : ℕ) : ℤ) = ∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v) := fun r => Int.toNat_of_nonneg (n0 r)
    rw [mul_comm Q, ← mul_assoc, slot1 W w0 (G := Fintype.card V ^ (M.card + m)) (fun r => (∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v)).toNat) (fun r => by have := le r; zify; rw [g]; exact this)
      (ok0_ok c0 (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1) (by omega)) hs) (by zify; rw [t]; exact sum_congr rfl fun r _ => by rw [g])] at k
    unfold rd; rw [if_pos c]
    have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
    refine Eq.trans_le ?_ (k.trans_eq ?_)
    · push_cast; congr 1; exact sum_congr rfl fun r _ => by split_ifs; exacts [by rw [g], rfl]
    · simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; push_cast; rfl
  · have c3 := al_ok c2 (Fintype.card Z) (List.mem_range.mpr (by omega))
    rw [fN_eq, fN_eq] at c3
    have k := ck1_ok c3 x (Nat.lt_succ_of_le hx)
    rw [mul_comm Q, ← mul_assoc, slot1 W w0 (G := 1) (fun _ => 1) (fun _ => le_rfl) (ok0_ok c0 (Nat.one_le_pow _ _ (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1)) hs)
      (by simp only [Nat.pow_eq]; rw [← all_sum]; exact sum_congr rfl fun r _ => (one_mul _).symm)] at k
    unfold rd; rw [if_neg c, Nat.add_sub_cancel' Ms]
    have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
    push_cast at k
    have l : (∑ r : Z → Lf, if ht 0 r = x then (∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v)) * ∏ i, (wf W (r i) : ℤ) else 0) ≤ (Fintype.card V : ℤ) ^ (M.card + m) * ∑ r : Z → Lf, if ht 0 r = x then 1 * ∏ i, (wf W (r i) : ℤ) else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · rw [one_mul]; exact mul_le_mul_of_nonneg_right (le r) (prod_nonneg fun i _ => by positivity)
      · simp
    calc _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
      _ = (Fintype.card V : ℤ) ^ (M.card + m) * ((∑ r : Z → Lf, if ht 0 r = x then 1 * ∏ i, (wf W (r i) : ℤ) else 0) * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by simp only [Nat.pow_eq]; push_cast; ring
end
end P512G
/-! # Codes with digit sum 9 -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset
section
attribute [local instance 10] Classical.propDecidable
abbrev W4 (a b c d : ℕ) := {w : Fin a × Fin b × Fin c × Fin d // w.1.val + w.2.1.val + w.2.2.1.val + w.2.2.2.val = 9}
def dgN {a b c d : ℕ} (w : W4 a b c d) (k : ℕ) : ℕ := if k = 0 then w.1.1.val else if k = 1 then w.1.2.1.val else if k = 2 then w.1.2.2.1.val else if k = 3 then w.1.2.2.2.val else 0
/-- `s2 s k l`: pairs of digits below `k`, `l` with sum `s`. -/
def s2 (s k l : ℕ) : ℕ := an (fun z => cond (Nat.ble z s) (cond (Nat.ble (Nat.succ (Nat.sub s z)) l) 1 0) 0) (List.range k) 0
def S2T : List (List (List ℕ)) := tab 10 fun s => tab 11 fun k => tab 11 fun l => s2 s k l
def nt4 (T : List (List (List ℕ))) (i j k l : ℕ) : ℕ := an (fun x => an (fun y => cond (Nat.ble (Nat.add x y) 9) (get 0 (get [] (get [] T (Nat.sub 9 (Nat.add x y))) k) l) 0) (List.range j) 0) (List.range i) 0
def ntT (T : List (List (List ℕ))) (a b c d : ℕ) : T4 := tab (Nat.succ a) fun i => tab (Nat.succ b) fun j => tab (Nat.succ c) fun k => tab (Nat.succ d) fun l => nt4 T i j k l

theorem s2_eq (s k l : ℕ) : s2 s k l = ∑ z ∈ range k, ∑ u ∈ range l, if z + u = s then 1 else 0 := by
  unfold s2; rw [an_eq, zero_add, sumR]
  refine sum_congr rfl fun z _ => ?_
  rw [cond_ble, cond_ble, Nat.sub_eq]
  by_cases h : z ≤ s
  · rw [if_pos h]
    simp_rw [show ∀ u, (z + u = s) ↔ (s - z = u) from fun u => by omega]
    rw [sum_ite_eq]; simp only [mem_range]; rfl
  · rw [if_neg h]; exact (sum_eq_zero fun u _ => if_neg (by omega)).symm
theorem nt4_eq {i j k l : ℕ} (hk : k < 11) (hl : l < 11) : nt4 S2T i j k l = ∑ x ∈ range i, ∑ y ∈ range j, ∑ z ∈ range k, ∑ u ∈ range l, if x + y + z + u = 9 then 1 else 0 := by
  unfold nt4; rw [an_eq, zero_add, sumR]
  refine sum_congr rfl fun x _ => ?_
  rw [an_eq, zero_add, sumR]
  refine sum_congr rfl fun y _ => ?_
  rw [cond_ble, Nat.add_eq, Nat.sub_eq]
  by_cases h : x + y ≤ 9
  · rw [if_pos h, S2T, get_tab [] _ (by omega), get_tab [] _ hk, get_tab 0 _ hl, s2_eq]
    exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => if_congr (by omega) rfl rfl
  · rw [if_neg h]; exact (sum_eq_zero fun z _ => sum_eq_zero fun u _ => if_neg (by omega)).symm
theorem fin_rg {n t : ℕ} (ht : t ≤ n) (f : ℕ → ℤ) : ∑ x : Fin n, ind (x.val < t) * f x.val = ∑ x ∈ range t, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun x => ind (x < t) * f x) n, ← sum_subset (range_subset_range.mpr ht)]
  · exact sum_congr rfl fun x hx => by rw [ind_t (mem_range.mp hx), one_mul]
  · intro x _ hx; rw [ind_f fun h => hx (mem_range.mpr h), zero_mul]
theorem NN_w4 {a b c d : ℕ} {t : ℕ → ℕ} (h0 : t 0 ≤ a) (h1 : t 1 ≤ b) (h2 : t 2 ≤ c) (h3 : t 3 ≤ d) :
    NN (dgN (a := a) (b := b) (c := c) (d := d)) t = ((∑ x ∈ range (t 0), ∑ y ∈ range (t 1), ∑ z ∈ range (t 2), ∑ u ∈ range (t 3), if x + y + z + u = 9 then 1 else 0 : ℕ) : ℤ) := by
  unfold NN
  have e : ∀ w : W4 a b c d, ind (∀ k < 4, dgN w k < t k) = (fun p : Fin a × Fin b × Fin c × Fin d => ind (p.1.val < t 0) * (ind (p.2.1.val < t 1) * (ind (p.2.2.1.val < t 2) * ind (p.2.2.2.val < t 3)))) w.1 := fun w => by
    beta_reduce
    rw [← ind_and, ← ind_and, ← ind_and]
    refine ind_iff ⟨fun H => ⟨H 0 (by norm_num), H 1 (by norm_num), H 2 (by norm_num), H 3 (by norm_num)⟩, fun H k hk => ?_⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [H.1, H.2.1, H.2.2.1, H.2.2.2]
  have q := sum_subtype (F := inferInstance) (univ.filter fun p : Fin a × Fin b × Fin c × Fin d => p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = 9) (p := fun p => p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = 9) (by simp)
    fun p : Fin a × Fin b × Fin c × Fin d => ind (p.1.val < t 0) * (ind (p.2.1.val < t 1) * (ind (p.2.2.1.val < t 2) * ind (p.2.2.2.val < t 3)))
  refine (sum_congr rfl fun w _ => e w).trans (Eq.trans ?_ (q.symm.trans ?_))
  · rfl
  rw [sum_filter]
  push_cast
  rw [← fin_rg h0, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← fin_rg h1, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← fin_rg h2, Fintype.sum_prod_type, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← fin_rg h3, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  beta_reduce
  split_ifs <;> ring
theorem cd_ok {a b c d : ℕ} (hc : c ≤ 9) (hd : d ≤ 9) : CdOk (dgN (a := a + 1) (b := b + 1) (c := c + 1) (d := d + 1)) [a, b, c, d] (ntT S2T (a + 1) (b + 1) (c + 1) (d + 1)) where
  le w k hk := by
    obtain ⟨⟨x, y, z, u⟩, hw⟩ := w
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [Nat.lt_succ_iff.mp x.2, Nat.lt_succ_iff.mp y.2, Nat.lt_succ_iff.mp z.2, Nat.lt_succ_iff.mp u.2]
  N t ht := by
    have h0 : t 0 ≤ a + 1 := ht 0 (by norm_num)
    have h1 : t 1 ≤ b + 1 := ht 1 (by norm_num)
    have h2 : t 2 ≤ c + 1 := ht 2 (by norm_num)
    have h3 : t 3 ≤ d + 1 := ht 3 (by norm_num)
    rw [NN_w4 h0 h1 h2 h3, ← nt4_eq (by omega) (by omega)]
    unfold g4 ntT
    rw [get_tab [] _ (by omega), get_tab [] _ (by omega), get_tab [] _ (by omega), get_tab 0 _ (by omega)]
end

/-! ### Literals by kernel evaluation -/
open Lean Meta Elab Term in
/-- `nlit% t`: the closed list `t : List ℕ`, `List (List ℕ)`, ... or number, evaluated by the kernel. -/
partial def evL (env : Environment) (e : Expr) : MetaM Expr := do
  let w ← ofExceptKernelException (Lean.Kernel.whnf env {} e)
  match w.getAppFnArgs with
  | (``List.cons, #[α, a, l]) => return mkApp3 (mkConst ``List.cons [Level.zero]) α (← evL env a) (← evL env l)
  | (``List.nil, #[α]) => return mkApp (mkConst ``List.nil [Level.zero]) α
  | _ => match w with
    | .lit (.natVal n) => return mkRawNatLit n
    | _ => if w.isConstOf ``Nat.zero then return mkRawNatLit 0 else throwError "no literal: {w}"
open Lean Meta Elab Term in
elab "nlit% " t:term : term => do
  let e ← instantiateMVars (← withSynthesize (elabTerm t none))
  evL (← getEnv) e
def S2L : List (List (List ℕ)) := nlit% S2T
theorem S2L_eq : S2T = S2L := by decide +kernel
/-- Weighted Round 0: (5,6,8,8)/8 -> 255; weighted Round 1: (6,7,7,4)/9 -> 255. -/
def N0 : T4 := [[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,5,17],[0,0,0,0,0,0,0,3,8,20],[0,0,0,0,0,0,2,5,10,22],[0,0,0,0,0,2,4,7,12,24],[0,0,0,0,2,4,6,9,14,26],[0,0,0,3,5,7,9,12,17,29],[0,0,5,8,10,12,14,17,22,34],[0,8,13,16,18,20,22,25,30,42]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,5,17],[0,0,0,0,0,0,0,3,13,25],[0,0,0,0,0,0,2,8,18,30],[0,0,0,0,0,2,6,12,22,34],[0,0,0,0,2,6,10,16,26,38],[0,0,0,2,6,10,14,20,30,42],[0,0,3,8,12,16,20,26,36,48],[0,4,12,17,21,25,29,35,45,57],[0,12,20,25,29,33,37,43,53,65]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,3,8,20],[0,0,0,0,0,0,2,8,18,30],[0,0,0,0,0,2,6,15,25,37],[0,0,0,0,1,5,11,20,30,42],[0,0,0,1,4,10,16,25,35,47],[0,0,2,5,10,16,22,31,41,53],[0,3,8,14,19,25,31,40,50,62],[0,7,17,23,28,34,40,49,59,71],[0,15,25,31,36,42,48,57,67,79]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,5,10,22],[0,0,0,0,0,2,6,12,22,34],[0,0,0,0,1,5,11,20,30,42],[0,0,0,1,3,9,17,26,36,48],[0,0,1,3,7,15,23,32,42,54],[0,2,5,9,15,23,31,40,50,62],[0,5,11,18,24,32,40,49,59,71],[0,9,20,27,33,41,49,58,68,80],[0,17,28,35,41,49,57,66,76,88]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,2,4,7,12,24],[0,0,0,0,2,6,10,16,26,38],[0,0,0,1,4,10,16,25,35,47],[0,0,2,4,8,16,24,33,43,55],[0,2,5,8,14,24,32,41,51,63],[0,4,9,14,22,32,40,49,59,71],[0,7,15,23,31,41,49,58,68,80],[0,11,24,32,40,50,58,67,77,89],[0,19,32,40,48,58,66,75,85,97]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,2,4,6,9,14,26],[0,0,0,2,6,10,14,20,30,42],[0,0,1,4,9,15,21,30,40,52],[0,3,6,10,16,24,32,41,51,63],[0,5,9,14,22,32,40,49,59,71],[0,7,13,20,30,40,48,57,67,79],[0,10,19,29,39,49,57,66,76,88],[0,14,28,38,48,58,66,75,85,97],[0,22,36,46,56,66,74,83,93,105]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,3,5,7,9,12,17,29],[0,0,3,8,12,16,20,26,36,48],[0,3,7,13,18,24,30,39,49,61],[0,6,12,19,25,33,41,50,60,72],[0,8,15,23,31,41,49,58,68,80],[0,10,19,29,39,49,57,66,76,88],[0,13,25,38,48,58,66,75,85,97],[0,17,34,47,57,67,75,84,94,106],[0,25,42,55,65,75,83,92,102,114]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,5,17],[0,0,0,0,0,0,0,2,12,24],[0,0,0,0,0,0,2,7,17,29],[0,0,0,0,0,1,5,10,20,32],[0,0,0,0,1,4,8,13,23,35],[0,0,0,2,5,8,12,17,27,39],[0,0,2,7,10,13,17,22,32,44],[0,5,12,17,20,23,27,32,42,54],[0,13,20,25,28,31,35,40,50,62]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,3,13,25],[0,0,0,0,0,0,1,9,24,36],[0,0,0,0,0,1,6,17,32,44],[0,0,0,0,1,5,12,23,38,50],[0,0,0,1,5,11,18,29,44,56],[0,0,1,6,12,18,25,36,51,63],[0,2,8,16,22,28,35,46,61,73],[0,11,22,30,36,42,49,60,75,87],[0,19,30,38,44,50,57,68,83,95]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,8,18,30],[0,0,0,0,0,1,6,17,32,44],[0,0,0,0,1,5,14,28,43,55],[0,0,0,1,4,11,22,36,51,63],[0,0,1,4,10,19,30,44,59,71],[0,1,5,12,20,29,40,54,69,81],[0,6,15,25,33,42,53,67,82,94],[0,15,29,39,47,56,67,81,96,108],[0,23,37,47,55,64,75,89,104,116]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,5,11,21,33],[0,0,0,0,1,5,12,23,38,50],[0,0,0,1,4,11,22,36,51,63],[0,0,1,4,9,19,32,46,61,73],[0,1,4,9,17,29,42,56,71,83],[0,4,10,19,29,41,54,68,83,95],[0,9,20,32,42,54,67,81,96,108],[0,18,34,46,56,68,81,95,110,122],[0,26,42,54,64,76,89,103,118,130]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,4,8,14,24,36],[0,0,0,1,5,11,18,29,44,56],[0,0,1,4,10,19,30,44,59,71],[0,1,5,10,18,30,43,57,72,84],[0,4,10,17,28,42,55,69,84,96],[0,7,16,27,40,54,67,81,96,108],[0,12,26,40,53,67,80,94,109,121],[0,21,40,54,67,81,94,108,123,135],[0,29,48,62,75,89,102,116,131,143]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,4,7,11,17,27,39],[0,0,1,5,11,17,24,35,50,62],[0,1,4,10,18,27,38,52,67,79],[0,5,11,19,29,41,54,68,83,95],[0,8,16,26,39,53,66,80,95,107],[0,11,22,36,51,65,78,92,107,119],[0,16,32,49,64,78,91,105,120,132],[0,25,46,63,78,92,105,119,134,146],[0,33,54,71,86,100,113,127,142,154]],[[0,0,0,0,0,0,0,0,0,0],[0,0,2,6,9,12,16,22,32,44],[0,3,9,16,22,28,35,46,61,73],[0,7,15,24,32,41,52,66,81,93],[0,11,22,33,43,55,68,82,97,109],[0,14,27,40,53,67,80,94,109,121],[0,17,33,50,65,79,92,106,121,133],[0,22,43,63,78,92,105,119,134,146],[0,31,57,77,92,106,119,133,148,160],[0,39,65,85,100,114,127,141,156,168]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,3,8,20],[0,0,0,0,0,0,1,6,16,28],[0,0,0,0,0,1,4,12,22,34],[0,0,0,0,1,3,8,16,26,38],[0,0,0,1,3,7,12,20,30,42],[0,0,2,5,9,13,18,26,36,48],[0,2,6,12,16,20,25,33,43,55],[0,7,16,22,26,30,35,43,53,65],[0,15,24,30,34,38,43,51,61,73]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,8,18,30],[0,0,0,0,0,1,5,16,31,43],[0,0,0,0,1,4,12,26,41,53],[0,0,0,1,4,10,20,34,49,61],[0,0,1,4,10,18,28,42,57,69],[0,1,5,12,20,28,38,52,67,79],[0,5,14,24,32,40,50,64,79,91],[0,14,28,38,46,54,64,78,93,105],[0,22,36,46,54,62,72,86,101,113]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,5,14,24,36],[0,0,0,0,0,3,11,25,40,52],[0,0,0,0,2,9,21,38,53,65],[0,0,0,2,7,17,31,48,63,75],[0,1,3,8,16,28,42,59,74,86],[0,3,10,19,29,41,55,72,87,99],[0,10,22,34,44,56,70,87,102,114],[0,19,36,48,58,70,84,101,116,128],[0,27,44,56,66,78,92,109,124,136]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,3,9,18,28,40],[0,0,0,1,3,9,19,33,48,60],[0,0,1,3,8,18,32,49,64,76],[0,1,3,8,16,29,45,62,77,89],[0,3,8,16,27,42,58,75,90,102],[0,7,17,29,42,57,73,90,105,117],[0,14,29,44,57,72,88,105,120,132],[0,23,43,58,71,86,102,119,134,146],[0,31,51,66,79,94,110,127,142,154]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,3,7,13,22,32,44],[0,0,1,4,9,17,27,41,56,68],[0,1,4,9,17,29,43,60,75,87],[0,3,9,17,28,43,59,76,91,103],[0,7,16,27,41,58,74,91,106,118],[0,11,25,40,56,73,89,106,121,133],[0,18,37,55,71,88,104,121,136,148],[0,27,51,69,85,102,118,135,150,162],[0,35,59,77,93,110,126,143,158,170]],[[0,0,0,0,0,0,0,0,0,0],[0,0,1,3,7,11,17,26,36,48],[0,2,5,11,18,26,36,50,65,77],[0,4,10,18,28,40,54,71,86,98],[0,9,18,29,42,57,73,90,105,117],[0,13,25,39,55,72,88,105,120,132],[0,17,34,52,70,87,103,120,135,147],[0,24,46,67,85,102,118,135,150,162],[0,33,60,81,99,116,132,149,164,176],[0,41,68,89,107,124,140,157,172,184]],[[0,0,0,0,0,0,0,0,0,0],[0,2,5,10,14,18,24,33,43,55],[0,7,15,24,31,39,49,63,78,90],[0,12,23,34,44,56,70,87,102,114],[0,17,31,45,58,73,89,106,121,133],[0,21,38,55,71,88,104,121,136,148],[0,25,47,68,86,103,119,136,151,163],[0,32,59,83,101,118,134,151,166,178],[0,41,73,97,115,132,148,165,180,192],[0,49,81,105,123,140,156,173,188,200]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,5,10,22],[0,0,0,0,0,1,4,9,19,31],[0,0,0,0,1,3,8,16,26,38],[0,0,0,1,3,6,13,21,31,43],[0,0,1,3,6,11,18,26,36,48],[0,2,5,9,14,19,26,34,44,56],[0,4,9,16,21,26,33,41,51,63],[0,9,19,26,31,36,43,51,61,73],[0,17,27,34,39,44,51,59,69,81]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,5,11,21,33],[0,0,0,0,1,4,10,21,36,48],[0,0,0,1,4,9,19,33,48,60],[0,0,1,4,9,17,29,43,58,70],[0,1,4,9,17,27,39,53,68,80],[0,4,10,19,29,39,51,65,80,92],[0,8,19,31,41,51,63,77,92,104],[0,17,33,45,55,65,77,91,106,118],[0,25,41,53,63,73,85,99,114,126]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,3,9,18,28,40],[0,0,0,1,3,8,18,32,47,59],[0,0,1,3,8,17,31,48,63,75],[0,1,3,8,16,28,44,61,76,88],[0,3,8,16,27,41,57,74,89,101],[0,7,17,29,42,56,72,89,104,116],[0,14,29,44,57,71,87,104,119,131],[0,23,43,58,71,85,101,118,133,145],[0,31,51,66,79,93,109,126,141,153]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,3,6,14,23,33,45],[0,0,1,4,8,16,28,42,57,69],[0,1,4,9,17,29,45,62,77,89],[0,3,8,17,28,43,61,78,93,105],[0,6,15,27,41,58,76,93,108,120],[0,12,26,42,58,75,93,110,125,137],[0,19,38,57,73,90,108,125,140,152],[0,28,52,71,87,104,122,139,154,166],[0,36,60,79,95,112,130,147,162,174]],[[0,0,0,0,0,0,0,0,0,0],[0,0,1,3,6,11,19,28,38,50],[0,1,4,9,16,26,38,52,67,79],[0,3,9,17,28,42,58,75,90,102],[0,6,16,28,42,59,77,94,109,121],[0,11,25,40,57,76,94,111,126,138],[0,17,36,55,74,93,111,128,143,155],[0,24,48,70,89,108,126,143,158,170],[0,33,62,84,103,122,140,157,172,184],[0,41,70,92,111,130,148,165,180,192]],[[0,0,0,0,0,0,0,0,0,0],[0,2,4,7,12,17,25,34,44,56],[0,5,10,18,27,37,49,63,78,90],[0,8,17,28,41,55,71,88,103,115],[0,14,27,42,58,75,93,110,125,137],[0,19,36,54,73,92,110,127,142,154],[0,25,47,69,90,109,127,144,159,171],[0,32,59,84,105,124,142,159,174,186],[0,41,73,98,119,138,156,173,188,200],[0,49,81,106,127,146,164,181,196,208]],[[0,0,0,0,0,0,0,0,0,0],[0,4,8,14,19,24,32,41,51,63],[0,10,20,31,40,50,62,76,91,103],[0,16,30,44,57,71,87,104,119,131],[0,22,40,58,74,91,109,126,141,153],[0,27,49,70,89,108,126,143,158,170],[0,33,60,85,106,125,143,160,175,187],[0,40,72,100,121,140,158,175,190,202],[0,49,86,114,135,154,172,189,204,216],[0,57,94,122,143,162,180,197,212,224]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,2,4,7,12,24],[0,0,0,0,1,4,7,12,22,34],[0,0,0,1,3,7,12,20,30,42],[0,0,1,3,6,11,18,26,36,48],[0,2,4,7,11,18,25,33,43,55],[0,4,8,13,19,26,33,41,51,63],[0,6,12,20,26,33,40,48,58,70],[0,11,22,30,36,43,50,58,68,80],[0,19,30,38,44,51,58,66,76,88]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,4,8,14,24,36],[0,0,0,1,4,9,15,26,41,53],[0,0,1,4,9,16,26,40,55,67],[0,1,4,9,16,26,38,52,67,79],[0,4,9,16,26,38,50,64,79,91],[0,7,15,26,38,50,62,76,91,103],[0,11,24,38,50,62,74,88,103,115],[0,20,38,52,64,76,88,102,117,129],[0,28,46,60,72,84,96,110,125,137]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,3,7,13,22,32,44],[0,0,1,4,8,15,25,39,54,66],[0,1,4,9,16,27,41,58,73,85],[0,3,8,16,26,40,56,73,88,100],[0,7,15,26,39,55,71,88,103,115],[0,11,24,39,54,70,86,103,118,130],[0,18,36,54,69,85,101,118,133,145],[0,27,50,68,83,99,115,132,147,159],[0,35,58,76,91,107,123,140,155,167]],[[0,0,0,0,0,0,0,0,0,0],[0,0,1,3,6,11,19,28,38,50],[0,1,4,9,15,25,37,51,66,78],[0,3,9,17,27,41,57,74,89,101],[0,6,15,27,40,57,75,92,107,119],[0,11,24,39,55,74,92,109,124,136],[0,17,35,54,72,91,109,126,141,153],[0,24,47,69,87,106,124,141,156,168],[0,33,61,83,101,120,138,155,170,182],[0,41,69,91,109,128,146,163,178,190]],[[0,0,0,0,0,0,0,0,0,0],[0,2,4,7,11,18,26,35,45,57],[0,4,9,16,25,37,49,63,78,90],[0,7,16,27,40,56,72,89,104,116],[0,11,25,40,56,75,93,110,125,137],[0,18,36,54,73,94,112,129,144,156],[0,24,47,69,90,111,129,146,161,173],[0,31,59,84,105,126,144,161,176,188],[0,40,73,98,119,140,158,175,190,202],[0,48,81,106,127,148,166,183,198,210]],[[0,0,0,0,0,0,0,0,0,0],[0,4,7,11,17,24,32,41,51,63],[0,8,15,25,36,48,60,74,89,101],[0,12,24,38,53,69,85,102,117,129],[0,19,36,54,72,91,109,126,141,153],[0,26,47,68,89,110,128,145,160,172],[0,32,58,83,106,127,145,162,177,189],[0,39,70,98,121,142,160,177,192,204],[0,48,84,112,135,156,174,191,206,218],[0,56,92,120,143,164,182,199,214,226]],[[0,0,0,0,0,0,0,0,0,0],[0,6,11,18,24,31,39,48,58,70],[0,13,25,38,49,61,73,87,102,114],[0,20,37,54,69,85,101,118,133,145],[0,27,49,70,88,107,125,142,157,169],[0,34,60,84,105,126,144,161,176,188],[0,40,71,99,122,143,161,178,193,205],[0,47,83,114,137,158,176,193,208,220],[0,56,97,128,151,172,190,207,222,234],[0,64,105,136,159,180,198,215,230,242]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,2,4,6,9,14,26],[0,0,0,1,4,7,10,15,25,37],[0,0,1,3,7,11,16,24,34,46],[0,2,4,7,12,17,24,32,42,54],[0,4,7,11,17,24,31,39,49,61],[0,6,11,17,25,32,39,47,57,69],[0,8,15,24,32,39,46,54,64,76],[0,13,25,34,42,49,56,64,74,86],[0,21,33,42,50,57,64,72,82,94]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,4,7,11,17,27,39],[0,0,1,4,9,14,20,31,46,58],[0,1,4,9,16,23,33,47,62,74],[0,4,9,16,25,35,47,61,76,88],[0,7,14,23,35,47,59,73,88,100],[0,10,20,33,47,59,71,85,100,112],[0,14,29,45,59,71,83,97,112,124],[0,23,43,59,73,85,97,111,126,138],[0,31,51,67,81,93,105,119,134,146]],[[0,0,0,0,0,0,0,0,0,0],[0,0,1,3,7,11,17,26,36,48],[0,1,4,9,15,22,32,46,61,73],[0,3,9,16,25,36,50,67,82,94],[0,7,15,25,37,51,67,84,99,111],[0,11,22,35,50,66,82,99,114,126],[0,15,31,48,65,81,97,114,129,141],[0,22,43,63,80,96,112,129,144,156],[0,31,57,77,94,110,126,143,158,170],[0,39,65,85,102,118,134,151,166,178]],[[0,0,0,0,0,0,0,0,0,0],[0,2,4,7,12,17,25,34,44,56],[0,4,9,16,24,34,46,60,75,87],[0,7,16,26,38,52,68,85,100,112],[0,12,24,38,53,70,88,105,120,132],[0,17,33,50,68,87,105,122,137,149],[0,23,44,65,85,104,122,139,154,166],[0,30,56,80,100,119,137,154,169,181],[0,39,70,94,114,133,151,168,183,195],[0,47,78,102,122,141,159,176,191,203]],[[0,0,0,0,0,0,0,0,0,0],[0,4,7,11,17,24,32,41,51,63],[0,7,14,23,34,46,58,72,87,99],[0,11,23,36,51,67,83,100,115,127],[0,17,34,51,69,88,106,123,138,150],[0,24,45,65,86,107,125,142,157,169],[0,30,56,80,103,124,142,159,174,186],[0,37,68,95,118,139,157,174,189,201],[0,46,82,109,132,153,171,188,203,215],[0,54,90,117,140,161,179,196,211,223]],[[0,0,0,0,0,0,0,0,0,0],[0,6,10,15,23,30,38,47,57,69],[0,11,20,32,45,57,69,83,98,110],[0,16,31,47,64,80,96,113,128,140],[0,25,45,65,85,104,122,139,154,166],[0,32,56,79,102,123,141,158,173,185],[0,38,67,94,119,140,158,175,190,202],[0,45,79,109,134,155,173,190,205,217],[0,54,93,123,148,169,187,204,219,231],[0,62,101,131,156,177,195,212,227,239]],[[0,0,0,0,0,0,0,0,0,0],[0,8,14,22,30,37,45,54,64,76],[0,16,30,45,58,70,82,96,111,123],[0,24,44,63,80,96,112,129,144,156],[0,33,58,81,101,120,138,155,170,182],[0,40,69,95,118,139,157,174,189,201],[0,46,80,110,135,156,174,191,206,218],[0,53,92,125,150,171,189,206,221,233],[0,62,106,139,164,185,203,220,235,247],[0,70,114,147,172,193,211,228,243,255]]]]
def N1 : T4 := [[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,2,3],[0,0,0,3,5,6]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,3],[0,0,0,2,5,7],[0,0,3,8,11,13]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,3],[0,0,0,1,3,6],[0,0,2,5,9,12],[0,3,8,14,18,21]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,3],[0,0,0,1,3,6],[0,0,1,3,6,10],[0,2,5,9,14,18],[0,5,11,18,23,27]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,4],[0,0,0,1,3,7],[0,0,2,4,7,12],[0,2,5,8,12,18],[0,4,9,14,20,26],[0,7,15,23,29,35]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,1,4,9],[0,0,2,4,8,14],[0,2,6,9,14,21],[0,4,9,13,19,27],[0,6,13,19,27,35],[0,9,19,28,36,44]],[[0,0,0,0,0,0],[0,0,0,0,2,4],[0,0,0,2,6,10],[0,0,2,5,10,15],[0,2,6,10,16,22],[0,4,10,15,22,29],[0,6,13,19,27,35],[0,8,17,25,35,43],[0,11,23,34,44,52]],[[0,0,0,0,0,0],[0,0,0,3,5,7],[0,0,3,8,12,16],[0,3,8,14,19,24],[0,5,12,19,25,31],[0,7,16,24,31,38],[0,9,19,28,36,44],[0,11,23,34,44,52],[0,14,29,43,53,61]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,5],[0,0,0,2,6,9],[0,0,3,8,12,15]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,6],[0,0,0,2,6,12],[0,0,2,8,14,20],[0,3,11,20,26,32]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,5],[0,0,0,1,4,11],[0,0,1,5,11,19],[0,2,7,15,23,31],[0,8,19,30,38,46]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,4,11],[0,0,1,4,9,19],[0,2,5,11,19,30],[0,6,13,23,33,44],[0,12,25,38,48,59]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,12],[0,0,1,4,9,20],[0,2,6,11,18,32],[0,6,12,20,30,45],[0,10,20,32,44,59],[0,16,32,47,59,74]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,6,14],[0,0,1,4,11,21],[0,2,6,11,20,33],[0,6,13,20,31,47],[0,10,19,29,43,60],[0,14,27,41,57,74],[0,20,39,56,72,89]],[[0,0,0,0,0,0],[0,0,0,2,6,10],[0,0,2,7,14,22],[0,2,7,14,23,33],[0,6,14,23,34,47],[0,10,21,32,45,61],[0,14,27,41,57,74],[0,18,35,53,71,88],[0,24,47,68,86,103]],[[0,0,0,0,0,0],[0,0,2,7,11,15],[0,2,9,17,24,32],[0,7,17,27,36,46],[0,11,24,36,47,60],[0,15,31,45,58,74],[0,19,37,54,70,87],[0,23,45,66,84,101],[0,29,57,81,99,116]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,2,6,11],[0,0,2,6,12,17],[0,3,8,15,21,26]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,5,14],[0,0,1,6,13,23],[0,2,7,16,25,35],[0,8,19,31,40,50]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,6],[0,0,0,1,4,14],[0,0,1,4,11,24],[0,2,5,13,23,37],[0,6,15,27,39,53],[0,15,30,45,57,71]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,14],[0,0,1,4,10,25],[0,1,4,10,20,38],[0,5,11,22,35,54],[0,11,23,38,53,72],[0,20,38,56,71,90]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,5,15],[0,0,1,4,11,25],[0,1,4,10,20,39],[0,4,11,20,34,56],[0,10,20,34,51,74],[0,16,32,50,69,92],[0,25,47,68,87,110]],[[0,0,0,0,0,0],[0,0,0,2,6,12],[0,0,1,5,13,25],[0,1,4,11,22,38],[0,4,11,21,35,56],[0,9,20,33,51,75],[0,15,29,47,68,93],[0,21,41,63,86,111],[0,30,56,81,104,129]],[[0,0,0,0,0,0],[0,0,2,6,12,18],[0,2,7,15,25,37],[0,5,14,25,38,54],[0,10,23,37,53,74],[0,15,32,49,69,93],[0,21,41,63,86,111],[0,27,53,79,104,129],[0,36,68,97,122,147]],[[0,0,0,0,0,0],[0,2,6,13,19,25],[0,6,16,27,37,49],[0,12,26,40,53,69],[0,17,35,52,68,89],[0,22,44,64,84,108],[0,28,53,78,101,126],[0,34,65,94,119,144],[0,43,80,112,137,162]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,4,10],[0,0,2,5,10,17],[0,2,6,11,18,25],[0,5,12,20,27,34]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,14],[0,0,1,4,10,23],[0,2,6,13,22,36],[0,6,14,25,36,50],[0,12,26,40,51,65]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,15],[0,0,1,4,10,26],[0,1,4,10,20,39],[0,5,12,23,36,56],[0,11,24,39,54,74],[0,20,39,57,72,92]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,5,15],[0,0,1,4,11,27],[0,1,4,10,21,42],[0,3,9,19,34,58],[0,9,20,35,53,78],[0,17,34,53,73,98],[0,26,49,71,91,116]],[[0,0,0,0,0,0],[0,0,0,1,5,11],[0,0,1,4,11,25],[0,1,4,10,21,41],[0,3,9,19,34,59],[0,7,18,32,51,79],[0,15,31,50,72,101],[0,23,45,68,92,121],[0,32,60,86,110,139]],[[0,0,0,0,0,0],[0,0,2,5,11,19],[0,1,5,11,22,38],[0,3,10,20,35,57],[0,7,19,33,52,79],[0,13,30,48,71,101],[0,21,43,66,92,123],[0,29,57,84,112,143],[0,38,72,102,130,161]],[[0,0,0,0,0,0],[0,1,5,10,18,26],[0,4,12,22,35,51],[0,8,21,35,52,74],[0,14,32,50,71,98],[0,20,43,65,90,120],[0,28,56,83,111,142],[0,36,70,101,131,162],[0,45,85,119,149,180]],[[0,0,0,0,0,0],[0,3,9,17,25,33],[0,8,21,34,47,63],[0,15,33,50,67,89],[0,21,44,65,86,113],[0,27,55,80,105,135],[0,35,68,98,126,157],[0,43,82,116,146,177],[0,52,97,134,164,195]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,3,9],[0,0,1,3,7,15],[0,2,5,9,15,24],[0,4,9,15,23,32],[0,7,15,24,32,41]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,14],[0,0,1,4,9,23],[0,1,4,9,17,34],[0,5,11,20,31,49],[0,9,19,32,45,63],[0,15,31,47,60,78]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,5,15],[0,0,1,4,11,26],[0,1,4,10,20,40],[0,3,9,18,32,55],[0,9,19,33,50,74],[0,15,31,49,68,92],[0,24,46,67,86,110]],[[0,0,0,0,0,0],[0,0,0,1,5,11],[0,0,1,4,11,25],[0,1,4,10,21,41],[0,3,9,19,34,59],[0,6,16,30,49,77],[0,14,29,48,70,99],[0,22,43,66,90,119],[0,31,58,84,108,137]],[[0,0,0,0,0,0],[0,0,1,3,9,17],[0,1,4,9,19,37],[0,3,9,18,33,57],[0,6,16,30,49,78],[0,11,27,45,68,100],[0,21,42,65,91,124],[0,29,56,83,111,144],[0,38,71,101,129,162]],[[0,0,0,0,0,0],[0,1,4,8,16,26],[0,3,9,17,31,51],[0,6,16,29,48,74],[0,11,27,45,68,99],[0,18,40,62,89,123],[0,28,55,82,112,147],[0,36,69,100,132,167],[0,45,84,118,150,185]],[[0,0,0,0,0,0],[0,2,7,13,23,33],[0,6,16,28,44,64],[0,11,27,44,65,91],[0,18,40,62,87,118],[0,25,53,79,108,142],[0,35,68,99,131,166],[0,43,82,117,151,186],[0,52,97,135,169,204]],[[0,0,0,0,0,0],[0,4,11,20,30,40],[0,10,25,40,56,76],[0,18,39,59,80,106],[0,25,52,77,102,133],[0,32,65,94,123,157],[0,42,80,114,146,181],[0,50,94,132,166,201],[0,59,109,150,184,219]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,1,4,10],[0,0,1,3,7,15],[0,2,4,7,13,23],[0,4,8,13,21,32],[0,6,12,19,29,40],[0,9,18,28,38,49]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,6,14],[0,0,1,4,11,23],[0,1,4,9,18,34],[0,4,9,16,28,47],[0,8,16,27,42,62],[0,12,24,39,56,76],[0,18,36,54,71,91]],[[0,0,0,0,0,0],[0,0,0,2,6,12],[0,0,1,5,13,25],[0,1,4,11,22,39],[0,3,9,19,33,55],[0,7,16,29,47,72],[0,13,26,44,65,91],[0,19,38,60,83,109],[0,28,53,78,101,127]],[[0,0,0,0,0,0],[0,0,1,4,10,18],[0,1,4,10,21,37],[0,3,9,19,34,56],[0,6,16,30,49,76],[0,11,25,43,66,96],[0,19,38,61,87,118],[0,27,52,79,107,138],[0,36,67,97,125,156]],[[0,0,0,0,0,0],[0,1,3,7,15,25],[0,3,8,16,30,50],[0,6,15,28,47,73],[0,10,24,42,65,96],[0,17,37,59,86,120],[0,27,52,79,109,144],[0,35,66,97,129,164],[0,44,81,115,147,182]],[[0,0,0,0,0,0],[0,2,6,12,22,34],[0,5,13,24,42,64],[0,9,22,39,62,90],[0,15,35,57,84,117],[0,24,50,76,107,143],[0,34,65,96,130,167],[0,42,79,114,150,187],[0,51,94,132,168,205]],[[0,0,0,0,0,0],[0,3,9,17,29,41],[0,8,20,35,55,77],[0,14,33,54,79,107],[0,22,48,74,103,136],[0,31,63,93,126,162],[0,41,78,113,149,186],[0,49,92,131,169,206],[0,58,107,149,187,224]],[[0,0,0,0,0,0],[0,5,13,24,36,48],[0,12,29,47,67,89],[0,21,45,69,94,122],[0,29,60,89,118,151],[0,38,75,108,141,177],[0,48,90,128,164,201],[0,56,104,146,184,221],[0,65,119,164,202,239]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,2,4],[0,0,0,2,6,10],[0,0,2,5,10,16],[0,2,5,9,15,23],[0,4,8,13,21,31],[0,6,12,19,29,40],[0,8,16,25,37,48],[0,11,22,34,46,57]],[[0,0,0,0,0,0],[0,0,0,2,6,10],[0,0,1,6,13,21],[0,1,5,12,21,33],[0,4,10,19,30,46],[0,7,15,26,40,59],[0,11,22,37,54,74],[0,15,30,49,68,88],[0,21,42,64,83,103]],[[0,0,0,0,0,0],[0,0,2,6,12,18],[0,1,5,13,23,35],[0,3,11,22,35,52],[0,7,18,32,48,70],[0,11,25,42,62,87],[0,17,35,57,80,106],[0,23,47,73,98,124],[0,32,62,91,116,142]],[[0,0,0,0,0,0],[0,1,4,9,17,25],[0,3,9,19,32,48],[0,6,17,31,48,70],[0,11,26,44,65,92],[0,16,35,57,82,112],[0,24,48,75,103,134],[0,32,62,93,123,154],[0,41,77,111,141,172]],[[0,0,0,0,0,0],[0,2,6,12,22,32],[0,5,13,25,41,61],[0,9,23,40,61,87],[0,15,34,56,81,112],[0,22,47,73,102,136],[0,32,62,93,125,160],[0,40,76,111,145,180],[0,49,91,129,163,198]],[[0,0,0,0,0,0],[0,3,9,17,29,41],[0,7,18,33,53,75],[0,12,30,51,76,104],[0,20,45,71,100,133],[0,29,60,90,123,159],[0,39,75,110,146,183],[0,47,89,128,166,203],[0,56,104,146,184,221]],[[0,0,0,0,0,0],[0,4,12,22,36,48],[0,10,25,44,66,88],[0,17,41,66,93,121],[0,27,58,88,119,152],[0,36,73,107,142,178],[0,46,88,127,165,202],[0,54,102,145,185,222],[0,63,117,163,203,240]],[[0,0,0,0,0,0],[0,6,16,29,43,55],[0,14,34,56,78,100],[0,24,53,81,108,136],[0,34,70,103,134,167],[0,43,85,122,157,193],[0,53,100,142,180,217],[0,61,114,160,200,237],[0,70,129,178,218,255]]]]
end P512G
/-! # Literals from compiled programs, and a kernel equality check -/
namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
open Lean Meta Elab Term
class Rl (α : Type) where
  ty : Expr
  ex : α → Expr
instance : Rl ℕ := ⟨mkConst ``Nat, mkRawNatLit⟩
instance {α : Type} [r : Rl α] : Rl (List α) := ⟨mkApp (mkConst ``List [.zero]) r.ty, fun l => l.foldr (fun a e => mkApp3 (mkConst ``List.cons [.zero]) r.ty (r.ex a) e) (mkApp (mkConst ``List.nil [.zero]) r.ty)⟩
/-- `clit x := t`: define `x` as the number or list (of lists ...) of numbers `t`, computed by compiled code and written as a literal. -/
def addLit {α : Type} [r : Rl α] (n : Name) (a : α) : Elab.Command.CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ n
  Elab.Command.liftCoreM do
    addDecl (.defnDecl { name := n, levelParams := [], type := r.ty, value := r.ex a, hints := .regular 1, safety := .safe })
    compileDecls #[n]
macro "clit " n:ident " := " t:term : command => `(run_cmd addLit $(quote n.getId.eraseMacroScopes) ($t))

/-- Equality of lists, element by element. -/
def eqL {α : Type} (f : α → α → Bool) (l : List α) : List α → Bool := List.rec (motive := fun _ => List α → Bool)
  (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
  (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m _ => cond (f a b) (ih m) false) m) l
theorem eqL_eq {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) (l m : List α) (h : eqL f l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons b m => exact absurd h Bool.false_ne_true
  | cons a l ih => cases m with
    | nil => exact absurd h Bool.false_ne_true
    | cons b m =>
      change cond (f a b) (eqL f l m) false = true at h
      cases c : f a b with
      | false => rw [c] at h; exact absurd h Bool.false_ne_true
      | true => rw [c] at h; rw [hf a b c, ih m h]
def e1 : List ℕ → List ℕ → Bool := eqL Nat.beq
def e2 : List (List ℕ) → List (List ℕ) → Bool := eqL e1
def e3 : List (List (List ℕ)) → List (List (List ℕ)) → Bool := eqL e2
def e4 : T4 → T4 → Bool := eqL e3
def e5 : List T4 → List T4 → Bool := eqL e4
def e6 : List (List T4) → List (List T4) → Bool := eqL e5
theorem e3_eq (a b : List (List (List ℕ))) : e3 a b = true → a = b := eqL_eq (eqL_eq (eqL_eq fun a b h => Nat.eq_of_beq_eq_true h)) a b
theorem e5_eq (a b : List T4) : e5 a b = true → a = b := eqL_eq (eqL_eq e3_eq) a b
theorem e6_eq (a b : List (List T4)) : e6 a b = true → a = b := eqL_eq e5_eq a b
end P512G
namespace P512G
clit B480 := 2 ^ 480 + 1
clit P64 := 2 ^ 64
clit Q40 := 2 ^ 40
end P512G
/-! Weight lists -/
namespace P512G
/-- Round 0: 1024 at 0, `k` at `e`, `t` at leaves with the last two bits of 0 or `e`, `v` elsewhere. -/
def wL (e k t v : ℕ) : List ℕ := tab 16 fun x => cond (Nat.beq x 0) 1024 (cond (Nat.beq x e) k (cond (Nat.beq (Nat.mod x 4) 0) t (cond (Nat.beq (Nat.mod x 4) (Nat.mod e 4)) t v)))
/-- Round 1: 1024 at 0, `y` at 8, `z` elsewhere. -/
def wY (y z : ℕ) : List ℕ := tab 16 fun x => cond (Nat.beq x 0) 1024 (cond (Nat.beq x 8) y z)
/-- Round 1: `y` at 8 and `e xor 8`, `k` at `e`, 1024 elsewhere. -/
def wX (e y k : ℕ) : List ℕ := tab 16 fun x => cond (Nat.beq x 8) y (cond (Nat.beq x (Nat.xor e 8)) y (cond (Nat.beq x e) k 1024))
end P512G
