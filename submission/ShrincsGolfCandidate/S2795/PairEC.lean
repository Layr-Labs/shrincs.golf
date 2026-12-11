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
/-- Weighted Round 0: (4,6,8,8)/9 -> 255; weighted Round 1: (6,7,7,4)/9 -> 255. -/
def N0 : T4 := [[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,5],[0,0,0,0,0,0,0,0,3,8],[0,0,0,0,0,0,0,2,5,10],[0,0,0,0,0,0,2,4,7,12],[0,0,0,0,0,2,4,6,9,14],[0,0,0,0,2,4,6,8,11,16],[0,0,0,3,5,7,9,11,14,19],[0,0,6,9,11,13,15,17,20,25]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,5],[0,0,0,0,0,0,0,0,3,13],[0,0,0,0,0,0,0,2,8,18],[0,0,0,0,0,0,1,5,11,21],[0,0,0,0,0,1,4,8,14,24],[0,0,0,0,1,4,7,11,17,27],[0,0,0,2,5,8,11,15,21,31],[0,0,3,8,11,14,17,21,27,37],[0,5,14,19,22,25,28,32,38,48]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,3,8],[0,0,0,0,0,0,0,2,8,18],[0,0,0,0,0,0,1,5,14,24],[0,0,0,0,0,1,3,9,18,28],[0,0,0,0,1,3,7,13,22,32],[0,0,0,1,3,7,11,17,26,36],[0,0,2,5,9,13,17,23,32,42],[0,3,8,14,18,22,26,32,41,51],[0,8,19,25,29,33,37,43,52,62]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2,5,10],[0,0,0,0,0,0,2,6,12,22],[0,0,0,0,0,1,4,10,19,29],[0,0,0,0,1,3,7,15,24,34],[0,0,0,1,3,6,12,20,29,39],[0,0,1,3,6,11,17,25,34,44],[0,2,5,9,14,19,25,33,42,52],[0,5,11,18,23,28,34,42,51,61],[0,10,22,29,34,39,45,53,62,72]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,4,7,12],[0,0,0,0,0,1,5,9,15,25],[0,0,0,0,1,3,8,14,23,33],[0,0,0,1,3,6,12,20,29,39],[0,0,1,3,6,10,18,26,35,45],[0,2,4,7,11,17,25,33,42,52],[0,4,8,13,19,25,33,41,50,60],[0,7,14,22,28,34,42,50,59,69],[0,12,25,33,39,45,53,61,70,80]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,2,4,6,9,14],[0,0,0,0,2,5,9,13,19,29],[0,0,0,1,4,8,13,19,28,38],[0,0,2,4,8,13,19,27,36,46],[0,2,5,8,13,19,27,35,44,54],[0,4,8,12,18,26,34,42,51,61],[0,6,12,18,26,34,42,50,59,69],[0,9,18,27,35,43,51,59,68,78],[0,14,29,38,46,54,62,70,79,89]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,3,5,7,9,12,17],[0,0,0,2,7,10,14,18,24,34],[0,0,2,5,11,15,20,26,35,45],[0,3,7,11,18,23,29,37,46,56],[0,5,10,15,23,29,37,45,54,64],[0,7,13,19,28,36,44,52,61,71],[0,9,17,25,36,44,52,60,69,79],[0,12,23,34,45,53,61,69,78,88],[0,17,34,45,56,64,72,80,89,99]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,5],[0,0,0,0,0,0,0,0,2,12],[0,0,0,0,0,0,0,2,7,17],[0,0,0,0,0,0,1,5,10,20],[0,0,0,0,0,1,4,8,13,23],[0,0,0,0,1,4,7,11,16,26],[0,0,0,2,5,8,11,15,20,30],[0,0,2,7,10,13,16,20,25,35],[0,5,13,18,21,24,27,31,36,46]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,2,12],[0,0,0,0,0,0,0,1,8,23],[0,0,0,0,0,0,1,6,16,31],[0,0,0,0,0,1,4,11,21,36],[0,0,0,0,1,4,9,16,26,41],[0,0,0,1,4,9,14,21,31,46],[0,0,1,6,11,16,21,28,38,53],[0,2,8,16,21,26,31,38,48,63],[0,12,24,32,37,42,47,54,64,79]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2,7,17],[0,0,0,0,0,0,1,6,16,31],[0,0,0,0,0,1,4,13,26,41],[0,0,0,0,1,4,9,20,33,48],[0,0,0,1,4,9,16,27,40,55],[0,0,1,4,9,16,23,34,47,62],[0,1,5,12,19,26,33,44,57,72],[0,6,15,25,32,39,46,57,70,85],[0,16,31,41,48,55,62,73,86,101]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,5,10,20],[0,0,0,0,0,1,5,12,22,37],[0,0,0,0,1,4,10,21,34,49],[0,0,0,1,4,9,17,30,43,58],[0,0,1,4,9,16,26,39,52,67],[0,1,4,9,16,25,35,48,61,76],[0,4,10,19,28,37,47,60,73,88],[0,9,20,32,41,50,60,73,86,101],[0,19,36,48,57,66,76,89,102,117]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,4,8,13,23],[0,0,0,0,1,4,10,17,27,42],[0,0,0,1,4,9,17,28,41,56],[0,0,1,4,9,16,26,39,52,67],[0,1,4,9,16,25,37,50,63,78],[0,4,9,16,25,36,48,61,74,89],[0,7,15,26,37,48,60,73,86,101],[0,12,25,39,50,61,73,86,99,114],[0,22,41,55,66,77,89,102,115,130]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,4,7,11,16,26],[0,0,0,1,5,10,16,23,33,48],[0,0,1,4,10,17,25,36,49,64],[0,1,5,10,18,27,37,50,63,78],[0,4,10,17,27,38,50,63,76,91],[0,7,15,24,36,49,61,74,87,102],[0,10,21,34,48,61,73,86,99,114],[0,15,31,47,61,74,86,99,112,127],[0,25,47,63,77,90,102,115,128,143]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,2,6,9,12,16,21,31],[0,0,2,7,14,19,25,32,42,57],[0,2,7,14,23,30,38,49,62,77],[0,6,14,23,34,43,53,66,79,94],[0,9,19,30,43,54,66,79,92,107],[0,12,24,37,52,65,77,90,103,118],[0,15,30,47,64,77,89,102,115,130],[0,20,40,60,77,90,102,115,128,143],[0,30,56,76,93,106,118,131,144,159]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,3,8],[0,0,0,0,0,0,0,1,6,16],[0,0,0,0,0,0,1,4,12,22],[0,0,0,0,0,1,3,8,16,26],[0,0,0,0,1,3,7,12,20,30],[0,0,0,1,3,7,11,16,24,34],[0,0,1,4,8,12,16,21,29,39],[0,2,5,11,15,19,23,28,36,46],[0,7,16,22,26,30,34,39,47,57]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2,7,17],[0,0,0,0,0,0,1,5,15,30],[0,0,0,0,0,1,4,12,25,40],[0,0,0,0,1,4,9,19,32,47],[0,0,0,1,4,9,16,26,39,54],[0,0,1,4,9,16,23,33,46,61],[0,1,4,11,18,25,32,42,55,70],[0,5,13,23,30,37,44,54,67,82],[0,15,29,39,46,53,60,70,83,98]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,5,13,23],[0,0,0,0,0,1,4,12,25,40],[0,0,0,0,1,4,10,22,38,53],[0,0,0,1,4,10,18,32,48,63],[0,0,1,4,10,18,28,42,58,73],[0,1,4,10,18,28,38,52,68,83],[0,3,10,20,30,40,50,64,80,95],[0,10,22,35,45,55,65,79,95,110],[0,20,38,51,61,71,81,95,111,126]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,3,9,17,27],[0,0,0,0,1,4,10,20,33,48],[0,0,0,1,4,10,19,33,49,64],[0,0,1,4,10,19,30,46,62,77],[0,1,4,10,19,30,43,59,75,90],[0,3,9,18,29,42,55,71,87,102],[0,7,17,30,43,56,69,85,101,116],[0,14,29,45,58,71,84,100,116,131],[0,24,45,61,74,87,100,116,132,147]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,3,7,13,21,31],[0,0,0,1,4,9,17,27,40,55],[0,0,1,4,10,18,29,43,59,74],[0,1,4,10,19,30,43,59,75,90],[0,3,9,18,30,43,58,74,90,105],[0,7,16,28,42,57,72,88,104,119],[0,11,24,40,56,71,86,102,118,133],[0,18,36,55,71,86,101,117,133,148],[0,28,52,71,87,102,117,133,149,164]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,3,7,11,17,25,35],[0,0,1,4,10,17,25,35,48,63],[0,1,4,10,19,29,40,54,70,85],[0,3,10,19,31,44,57,73,89,104],[0,7,17,29,44,59,74,90,106,121],[0,11,24,39,56,73,88,104,120,135],[0,15,32,51,70,87,102,118,134,149],[0,22,44,66,85,102,117,133,149,164],[0,32,60,82,101,118,133,149,165,180]],[[0,0,0,0,0,0,0,0,0,0],[0,0,2,5,10,14,18,24,32,42],[0,2,7,14,23,30,38,48,61,76],[0,5,14,24,36,46,57,71,87,102],[0,10,23,36,51,64,77,93,109,124],[0,14,30,46,64,79,94,110,126,141],[0,18,37,56,76,93,108,124,140,155],[0,22,45,68,90,107,122,138,154,169],[0,29,57,83,105,122,137,153,169,184],[0,39,73,99,121,138,153,169,185,200]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2,5,10],[0,0,0,0,0,0,1,4,9,19],[0,0,0,0,0,1,3,8,16,26],[0,0,0,0,1,3,6,13,21,31],[0,0,0,1,3,6,11,18,26,36],[0,0,1,3,6,11,16,23,31,41],[0,2,4,8,13,18,23,30,38,48],[0,4,8,15,20,25,30,37,45,55],[0,9,19,26,31,36,41,48,56,66]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,5,10,20],[0,0,0,0,0,1,4,10,20,35],[0,0,0,0,1,4,9,19,32,47],[0,0,0,1,4,9,16,28,41,56],[0,0,1,4,9,16,25,37,50,65],[0,1,4,9,16,25,34,46,59,74],[0,4,9,18,27,36,45,57,70,85],[0,8,18,30,39,48,57,69,82,97],[0,18,34,46,55,64,73,85,98,113]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,3,9,17,27],[0,0,0,0,1,4,9,19,32,47],[0,0,0,1,4,10,18,32,48,63],[0,0,1,4,10,19,29,45,61,76],[0,1,4,10,19,30,42,58,74,89],[0,3,9,18,29,42,54,70,86,101],[0,7,17,30,43,56,68,84,100,115],[0,14,29,45,58,71,83,99,115,130],[0,24,45,61,74,87,99,115,131,146]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,3,6,14,22,32],[0,0,0,1,4,9,17,29,42,57],[0,0,1,4,10,19,30,46,62,77],[0,1,4,10,20,32,45,63,79,94],[0,3,9,19,32,46,61,79,95,110],[0,6,16,29,44,60,75,93,109,124],[0,12,26,43,60,76,91,109,125,140],[0,19,38,58,75,91,106,124,140,155],[0,29,54,74,91,107,122,140,156,171]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,3,6,11,19,27,37],[0,0,1,4,9,16,26,38,51,66],[0,1,4,10,19,30,43,59,75,90],[0,3,9,19,32,46,61,79,95,110],[0,6,16,30,46,62,79,97,113,128],[0,11,25,42,60,78,95,113,129,144],[0,17,35,56,76,94,111,129,145,160],[0,24,47,71,91,109,126,144,160,175],[0,34,63,87,107,125,142,160,176,191]],[[0,0,0,0,0,0,0,0,0,0],[0,0,1,3,6,11,16,24,32,42],[0,1,4,9,17,26,36,48,61,76],[0,3,9,18,30,43,56,72,88,103],[0,6,17,30,46,62,77,95,111,126],[0,11,26,43,62,80,97,115,131,146],[0,16,35,55,76,96,113,131,147,162],[0,22,45,69,92,112,129,147,163,178],[0,29,57,84,107,127,144,162,178,193],[0,39,73,100,123,143,160,178,194,209]],[[0,0,0,0,0,0,0,0,0,0],[0,2,5,9,15,20,25,33,41,51],[0,5,12,21,32,41,51,63,76,91],[0,9,21,34,49,62,75,91,107,122],[0,15,32,49,68,84,99,117,133,148],[0,20,41,62,84,102,119,137,153,168],[0,25,50,74,98,118,135,153,169,184],[0,31,60,88,114,134,151,169,185,200],[0,38,72,103,129,149,166,184,200,215],[0,48,88,119,145,165,182,200,216,231]]],[[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,4,7,12],[0,0,0,0,0,1,4,7,12,22],[0,0,0,0,1,3,7,12,20,30],[0,0,0,1,3,6,11,18,26,36],[0,0,1,3,6,10,17,24,32,42],[0,2,4,7,11,17,24,31,39,49],[0,4,7,12,18,24,31,38,46,56],[0,6,11,19,25,31,38,45,53,63],[0,11,22,30,36,42,49,56,64,74]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,4,8,13,23],[0,0,0,0,1,4,9,15,25,40],[0,0,0,1,4,9,16,26,39,54],[0,0,1,4,9,16,25,37,50,65],[0,1,4,9,16,25,36,48,61,76],[0,4,9,16,25,36,47,59,72,87],[0,7,14,25,36,47,58,70,83,98],[0,11,23,37,48,59,70,82,95,110],[0,21,39,53,64,75,86,98,111,126]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,3,7,13,21,31],[0,0,0,1,4,9,16,26,39,54],[0,0,1,4,10,18,28,42,58,73],[0,1,4,10,19,30,42,58,74,89],[0,3,9,18,30,43,57,73,89,104],[0,7,16,28,42,57,71,87,103,118],[0,11,24,40,56,71,85,101,117,132],[0,18,36,55,71,86,100,116,132,147],[0,28,52,71,87,102,116,132,148,163]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,1,3,6,11,19,27,37],[0,0,1,4,9,16,26,38,51,66],[0,1,4,10,19,30,43,59,75,90],[0,3,9,19,32,46,61,79,95,110],[0,6,16,30,46,62,79,97,113,128],[0,11,25,42,60,78,95,113,129,144],[0,17,35,56,76,94,111,129,145,160],[0,24,47,71,91,109,126,144,160,175],[0,34,63,87,107,125,142,160,176,191]],[[0,0,0,0,0,0,0,0,0,0],[0,0,1,3,6,10,17,25,33,43],[0,1,4,9,16,25,37,49,62,77],[0,3,9,18,30,43,58,74,90,105],[0,6,16,30,46,62,79,97,113,128],[0,10,25,43,62,80,99,117,133,148],[0,17,36,57,78,98,117,135,151,166],[0,23,46,71,94,114,133,151,167,182],[0,30,58,86,109,129,148,166,182,197],[0,40,74,102,125,145,164,182,198,213]],[[0,0,0,0,0,0,0,0,0,0],[0,2,4,7,11,17,24,32,40,50],[0,4,9,16,26,37,49,61,74,89],[0,7,16,28,43,58,73,89,105,120],[0,11,26,43,62,80,97,115,131,146],[0,17,37,58,80,100,119,137,153,168],[0,24,48,72,96,118,137,155,171,186],[0,30,58,86,112,134,153,171,187,202],[0,37,70,101,127,149,168,186,202,217],[0,47,86,117,143,165,184,202,218,233]],[[0,0,0,0,0,0,0,0,0,0],[0,4,8,13,20,26,33,41,49,59],[0,8,17,28,41,52,64,76,89,104],[0,13,28,44,62,77,92,108,124,139],[0,20,41,62,84,102,119,137,153,168],[0,26,52,77,102,122,141,159,175,190],[0,33,63,91,118,140,159,177,193,208],[0,39,73,105,134,156,175,193,209,224],[0,46,85,120,149,171,190,208,224,239],[0,56,101,136,165,187,206,224,240,255]]]]
def N1 : T4 := [[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,4],[0,0,0,3,5,7]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,2,6,10],[0,0,3,8,12,16]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,4],[0,0,0,1,4,9],[0,0,2,5,10,15],[0,3,8,14,19,24]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,3],[0,0,0,1,3,7],[0,0,1,3,7,13],[0,2,5,9,15,21],[0,5,11,18,24,30]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,4],[0,0,0,1,3,7],[0,0,1,3,6,12],[0,2,4,7,12,20],[0,4,8,13,20,28],[0,7,14,22,29,37]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,1,4,9],[0,0,1,3,7,13],[0,2,4,7,12,20],[0,4,7,11,18,28],[0,6,11,17,26,36],[0,9,17,26,35,45]],[[0,0,0,0,0,0],[0,0,0,0,2,4],[0,0,0,2,6,10],[0,0,2,5,10,15],[0,2,5,9,15,21],[0,4,8,13,20,28],[0,6,11,17,26,36],[0,8,15,23,34,44],[0,11,21,32,43,53]],[[0,0,0,0,0,0],[0,0,0,2,4,6],[0,0,2,6,10,14],[0,2,6,11,16,21],[0,4,9,15,21,27],[0,6,12,19,26,34],[0,8,15,23,32,42],[0,10,19,29,40,50],[0,13,25,38,49,59]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,2,6,10],[0,0,3,8,12,16]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,2,7,15],[0,0,2,8,15,23],[0,3,11,20,27,35]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,5],[0,0,0,1,4,12],[0,0,1,5,12,22],[0,2,7,15,24,34],[0,8,19,30,39,49]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,4,11],[0,0,1,4,9,20],[0,2,5,11,20,33],[0,6,13,23,34,47],[0,12,25,38,49,62]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,12],[0,0,1,4,9,20],[0,1,4,9,16,31],[0,5,10,18,29,46],[0,9,18,30,43,60],[0,15,30,45,58,75]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,6,14],[0,0,1,4,11,21],[0,1,4,9,18,31],[0,4,9,16,27,44],[0,8,15,25,40,59],[0,12,23,37,54,73],[0,18,35,52,69,88]],[[0,0,0,0,0,0],[0,0,0,2,6,10],[0,0,2,7,14,22],[0,2,7,14,23,33],[0,5,12,21,32,45],[0,8,17,28,41,58],[0,12,23,37,54,73],[0,16,31,49,68,87],[0,22,43,64,83,102]],[[0,0,0,0,0,0],[0,0,2,6,10,14],[0,2,8,15,22,30],[0,6,15,24,33,43],[0,9,20,31,42,55],[0,12,25,38,51,68],[0,16,31,47,64,83],[0,20,39,59,78,97],[0,26,51,74,93,112]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,2,6,12],[0,0,2,6,12,18],[0,3,8,15,21,27]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,6],[0,0,0,1,5,14],[0,0,1,6,14,25],[0,2,7,16,26,37],[0,8,19,31,41,52]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,4,13],[0,0,1,4,11,24],[0,2,5,13,24,39],[0,6,15,27,40,55],[0,15,30,45,58,73]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,13],[0,0,1,4,10,24],[0,1,4,10,20,38],[0,5,11,22,36,56],[0,11,23,38,54,74],[0,20,38,56,72,92]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,5,15],[0,0,1,4,11,24],[0,1,4,10,20,38],[0,3,9,18,32,54],[0,9,18,32,50,74],[0,15,30,48,68,92],[0,24,45,66,86,110]],[[0,0,0,0,0,0],[0,0,0,2,6,12],[0,0,1,5,13,25],[0,1,4,11,22,37],[0,3,9,19,33,53],[0,7,16,29,47,71],[0,13,25,43,65,91],[0,19,37,59,83,109],[0,28,52,77,101,127]],[[0,0,0,0,0,0],[0,0,2,6,12,18],[0,2,7,15,25,37],[0,5,14,25,38,53],[0,9,21,35,51,71],[0,13,28,45,65,89],[0,19,37,59,83,109],[0,25,49,75,101,127],[0,34,64,93,119,145]],[[0,0,0,0,0,0],[0,2,6,12,18,24],[0,6,15,25,35,47],[0,11,24,37,50,65],[0,15,31,47,63,83],[0,19,38,57,77,101],[0,25,47,71,95,121],[0,31,59,87,113,139],[0,40,74,105,131,157]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,4,10],[0,0,2,5,10,18],[0,2,6,11,18,26],[0,5,12,20,27,35]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,6],[0,0,0,1,4,13],[0,0,1,4,10,23],[0,2,6,13,23,38],[0,6,14,25,37,52],[0,12,26,40,52,67]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,14],[0,0,1,4,10,25],[0,1,4,10,20,39],[0,5,12,23,37,58],[0,11,24,39,55,76],[0,20,39,57,73,94]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,5,15],[0,0,1,4,11,26],[0,1,4,10,21,41],[0,3,9,19,34,58],[0,9,20,35,54,80],[0,17,34,53,74,100],[0,26,49,71,92,118]],[[0,0,0,0,0,0],[0,0,0,1,5,11],[0,0,1,4,11,25],[0,1,4,10,21,40],[0,3,9,19,34,58],[0,6,16,30,49,77],[0,14,29,48,71,101],[0,22,43,66,91,121],[0,31,58,84,109,139]],[[0,0,0,0,0,0],[0,0,2,5,11,19],[0,1,5,11,22,38],[0,3,10,20,35,56],[0,6,17,31,50,76],[0,11,26,44,67,97],[0,19,39,62,89,121],[0,27,53,80,109,141],[0,36,68,98,127,159]],[[0,0,0,0,0,0],[0,2,6,11,19,27],[0,5,13,23,36,52],[0,9,22,36,53,74],[0,14,31,49,70,96],[0,19,40,62,87,117],[0,27,53,80,109,141],[0,35,67,98,129,161],[0,44,82,116,147,179]],[[0,0,0,0,0,0],[0,4,10,17,25,33],[0,9,21,33,46,62],[0,15,32,48,65,86],[0,20,41,61,82,108],[0,25,50,74,99,129],[0,33,63,92,121,153],[0,41,77,110,141,173],[0,50,92,128,159,191]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,5],[0,0,0,1,3,9],[0,0,1,3,7,15],[0,2,5,9,15,25],[0,4,9,15,23,33],[0,7,15,24,32,42]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,1,7],[0,0,0,1,4,13],[0,0,1,4,9,22],[0,1,4,9,17,34],[0,5,11,20,32,51],[0,9,19,32,46,65],[0,15,31,47,61,80]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,5,15],[0,0,1,4,11,25],[0,1,4,10,20,39],[0,3,9,18,32,55],[0,9,19,33,51,76],[0,15,31,49,69,94],[0,24,46,67,87,112]],[[0,0,0,0,0,0],[0,0,0,1,5,11],[0,0,1,4,11,25],[0,1,4,10,21,40],[0,3,9,19,34,58],[0,6,16,30,49,77],[0,14,29,48,71,101],[0,22,43,66,91,121],[0,31,58,84,109,139]],[[0,0,0,0,0,0],[0,0,1,3,9,17],[0,1,4,9,19,37],[0,3,9,18,33,56],[0,6,16,30,49,77],[0,10,25,43,66,98],[0,20,40,63,90,124],[0,28,54,81,110,144],[0,37,69,99,128,162]],[[0,0,0,0,0,0],[0,2,5,9,17,27],[0,4,10,18,32,52],[0,7,17,30,49,74],[0,11,26,44,67,97],[0,17,37,59,86,120],[0,27,52,79,110,146],[0,35,66,97,130,166],[0,44,81,115,148,184]],[[0,0,0,0,0,0],[0,4,9,15,25,35],[0,8,18,30,46,66],[0,13,29,46,67,92],[0,19,40,62,87,117],[0,25,51,77,106,140],[0,35,66,97,130,166],[0,43,80,115,150,186],[0,52,95,133,168,204]],[[0,0,0,0,0,0],[0,6,13,21,31,41],[0,12,26,40,56,76],[0,19,39,58,79,104],[0,25,50,74,99,129],[0,31,61,89,118,152],[0,41,76,109,142,178],[0,49,90,127,162,198],[0,58,105,145,180,216]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,2],[0,0,0,0,2,6],[0,0,0,1,4,10],[0,0,1,3,7,15],[0,2,4,7,13,23],[0,4,8,13,21,33],[0,6,12,19,29,41],[0,9,18,28,38,50]],[[0,0,0,0,0,0],[0,0,0,0,2,6],[0,0,0,1,6,14],[0,0,1,4,11,22],[0,1,4,9,18,33],[0,4,9,16,28,47],[0,8,16,27,43,64],[0,12,24,39,57,78],[0,18,36,54,72,93]],[[0,0,0,0,0,0],[0,0,0,2,6,12],[0,0,1,5,13,25],[0,1,4,11,22,38],[0,3,9,19,33,54],[0,7,16,29,47,72],[0,13,26,44,66,93],[0,19,38,60,84,111],[0,28,53,78,102,129]],[[0,0,0,0,0,0],[0,0,2,5,11,19],[0,1,5,11,22,38],[0,3,10,20,35,56],[0,6,17,31,50,76],[0,11,26,44,67,97],[0,19,39,62,89,121],[0,27,53,80,109,141],[0,36,68,98,127,159]],[[0,0,0,0,0,0],[0,2,5,9,17,27],[0,4,10,18,32,52],[0,7,17,30,49,74],[0,11,26,44,67,97],[0,17,37,59,86,120],[0,27,52,79,110,146],[0,35,66,97,130,166],[0,44,81,115,148,184]],[[0,0,0,0,0,0],[0,4,9,15,25,37],[0,7,16,27,45,67],[0,11,25,42,65,92],[0,16,36,58,85,117],[0,24,49,75,106,142],[0,34,64,95,130,168],[0,42,78,113,150,188],[0,51,93,131,168,206]],[[0,0,0,0,0,0],[0,6,13,21,33,45],[0,11,24,39,59,81],[0,17,37,58,83,110],[0,24,50,76,105,137],[0,32,63,93,126,162],[0,42,78,113,150,188],[0,50,92,131,170,208],[0,59,107,149,188,226]],[[0,0,0,0,0,0],[0,8,17,27,39,51],[0,15,32,49,69,91],[0,23,47,70,95,122],[0,30,60,88,117,149],[0,38,73,105,138,174],[0,48,88,125,162,200],[0,56,102,143,182,220],[0,65,117,161,200,238]]],[[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,2,4],[0,0,0,2,6,10],[0,0,2,5,10,16],[0,2,5,9,15,23],[0,4,8,13,21,31],[0,6,12,19,29,41],[0,8,16,25,37,49],[0,11,22,34,46,58]],[[0,0,0,0,0,0],[0,0,0,2,6,10],[0,0,1,6,13,21],[0,1,5,12,21,32],[0,4,10,19,30,45],[0,7,15,26,40,59],[0,11,22,37,55,76],[0,15,30,49,69,90],[0,21,42,64,84,105]],[[0,0,0,0,0,0],[0,0,2,6,12,18],[0,1,5,13,23,35],[0,3,11,22,35,51],[0,7,18,32,48,69],[0,11,25,42,62,87],[0,17,35,57,81,108],[0,23,47,73,99,126],[0,32,62,91,117,144]],[[0,0,0,0,0,0],[0,2,6,11,19,27],[0,4,11,21,34,50],[0,7,19,33,50,71],[0,12,28,46,67,93],[0,17,37,59,84,114],[0,25,50,77,106,138],[0,33,64,95,126,158],[0,42,79,113,144,176]],[[0,0,0,0,0,0],[0,4,9,15,25,35],[0,7,16,28,44,64],[0,11,26,43,64,89],[0,17,37,59,84,114],[0,23,48,74,103,137],[0,33,63,94,127,163],[0,41,77,112,147,183],[0,50,92,130,165,201]],[[0,0,0,0,0,0],[0,6,13,21,33,45],[0,10,22,37,57,79],[0,15,34,55,80,107],[0,22,47,73,102,134],[0,30,60,90,123,159],[0,40,75,110,147,185],[0,48,89,128,167,205],[0,57,104,146,185,223]],[[0,0,0,0,0,0],[0,8,17,27,41,53],[0,14,30,49,71,93],[0,21,46,71,98,125],[0,30,61,91,122,154],[0,38,74,108,143,179],[0,48,89,128,167,205],[0,56,103,146,187,225],[0,65,118,164,205,243]],[[0,0,0,0,0,0],[0,10,21,33,47,59],[0,18,38,59,81,103],[0,27,56,83,110,137],[0,36,71,103,134,166],[0,44,84,120,155,191],[0,54,99,140,179,217],[0,62,113,158,199,237],[0,71,128,176,217,255]]]]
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
