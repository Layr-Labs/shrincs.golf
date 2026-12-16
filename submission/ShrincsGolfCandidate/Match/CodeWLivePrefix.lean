-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveFork

/-! Propagate common score bins for the fork. The mass includes all
leaf assignments in a selected cell, even if a rank factor vanishes.
The product and the mass use the very same assignment to scores. -/
namespace Pair54.Row.Live.Pairs.Fork
open ShrincsGolfCandidate.CodeW Finset Local11
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
variable {q a b n j k : ℕ}

def kept (a b : ℕ) :=
  (((range 6) ×ˢ (range 6)).filter fun u => 0 < u.1 ∧ 0 < u.2 ∧ u.1+u.2 ≤ a+b)

def term (a b k : ℕ) (u : Pair) : ℚ := if k = 0 then prob a b u else productAt a b u

theorem term_nn (a b k : ℕ) (u : Pair) : 0 ≤ term a b k u := by
  unfold term prob productAt
  split <;> positivity

def limit (a b : ℕ) : Prop :=
  (∑ u ∈ kept a b, prob a b u) ≤ 8 ∧ (∑ u ∈ kept a b, productAt a b u) ≤ 8
instance (a b : ℕ) : Decidable (limit a b) := by unfold limit; infer_instance

theorem limited (lo : 0 < a) (hs : a+b ≤ 6) : limit a b := by
  have ha : a ≤ 6 := by omega
  have hb : b ≤ 6 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | decide +kernel

/-- Assign the same score to both orientations whenever their
conditional mean products coincide. -/
def label (a b : ℕ) (u : Pair) : ℕ :=
  let v := productAt a b u / prob a b u
  if v = 0 then 79 else Nat.log2 ⌊4/v^5⌋₊ / 4

def beginAt (a b k j : ℕ) : ℚ :=
  if 0 < a ∧ a+b ≤ 6 then
    2^193 * ∑ u ∈ kept a b, if label a b u = j then term a b k u else 0
  else 0

theorem bounds (a b k j : ℕ) : 0 ≤ beginAt a b k j ∧ beginAt a b k j ≤ 2^196 := by
  unfold beginAt
  split
  next h =>
    have upper : (∑ u ∈ kept a b, term a b k u) ≤ 8 := by
      have hh := limited h.1 h.2
      by_cases hk : k = 0
      · simpa only [term,hk,if_true] using hh.1
      · simpa only [term,hk,if_false] using hh.2
    constructor
    · exact mul_nonneg (by positivity) (sum_nonneg fun u _ => by split; exact term_nn _ _ _ _; exact le_rfl)
    · refine le_trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum ?_) upper) (by positivity)) (by norm_num)
      intro u _
      split
      · exact le_rfl
      · exact term_nn _ _ _ _
  · norm_num

def col (n : ℕ) := rounds (n+3) 0

theorem col_lt (hn : n < 13) : (col n).val < 14 := by
  change (15-(n+3)+0)%15 < 14
  omega

def cont (V : ℕ → Pop → ℚ) (j d : ℕ) (p : Pop) :=
  if d ≤ j then V (j-d) p else 0

def exactBin (q : ℕ) (s : Bool) (k : ℕ) : ℕ → ℕ → Pop → ℚ
  | 0,j,p => beginAt (p 0) (p 1) k j
  | n+1,j,p => localStep 16 s (col n) (representative q p) fun y t =>
      y^k * cont (exactBin q s k n) j (fine (col n) p y) t

def digitBin (s : Bool) (k : ℕ) : ℕ → ℕ → Pop → ℕ
  | 0,j,p => ⌊beginAt (p 0) (p 1) k j⌋₊
  | n+1,j,p => localNat 16 s (col n) p k fun d t =>
      if d ≤ j then digitBin s k n (j-d) t else 0

theorem exact_bounds (q : ℕ) (s : Bool) (hn : n ≤ 13) (k j : ℕ) (p : Pop) :
    0 ≤ exactBin q s k n j p ∧ exactBin q s k n j p ≤ 2^196 := by
  induction n generalizing p j with
  | zero => exact bounds _ _ _ _
  | succ n ih =>
    have hr := col_lt (show n < 13 by omega)
    rw [exactBin,← localStep_eq 16 s hr]
    have aux (d : ℕ) (t : Pop) :
        0 ≤ cont (exactBin q s k n) j d t ∧ cont (exactBin q s k n) j d t ≤ 2^196 := by
      unfold cont
      split
      · exact ih (by omega) _ _
      · norm_num
    have : Nonempty (Branch (col n)) := ⟨origin _⟩
    let _ : NeZero (if (col n).val < 14 then 1 else 4) := ⟨by split <;> decide⟩
    let _ : NeZero (if (col n).val < 2 then 512 else 255) := ⟨by split <;> decide⟩
    refine ⟨umean_nonneg fun d => mul_nonneg (pow_nonneg (portion_bounds _ _ _ _).1 _) (aux _ _).1,?_⟩
    refine le_trans (umean_mono ?_) (umean_const _ _).le
    intro d
    have e := portion_bounds 16 s (representative q p) d
    exact (mul_le_of_le_one_left (aux _ _).1 (pow_le_one₀ e.1 e.2)).trans (aux _ _).2

theorem digit_error (s : Bool) (hn : n ≤ 13) (k : ℕ) (hj : j < 79) (p : Pop) (hp : load p = q) :
    bracket (exactBin q s k n j p) (digitBin s k n j p) (cost q n) := by
  induction n generalizing p j with
  | zero =>
    rw [exactBin,digitBin,show cost q 0 = 1 by simp [cost]]
    exact floor_bracket _ (bounds (p 0) (p 1) k j).1
  | succ n ih =>
    have hr := col_lt (show n < 13 by omega)
    rw [exactBin,digitBin,show cost q (n+1) = cost q n + q + 78*24*2^20 + 1 by unfold cost; ring]
    apply round_error 16 s hr p hp k _ (cont (exactBin q s k n) j)
    · intro t
      simp [cont,show ¬79 ≤ j by omega]
    · intro d _ t
      unfold cont
      split
      · exact (exact_bounds q s (show n ≤ 13 by omega) k _ _).2
      · positivity
    · intro d _ t ht
      unfold cont
      split
      · exact ih (by omega) (by omega) t ht
      · simp [bracket]

def projected (q : ℕ) (s : Bool) (n : ℕ) (p : Pop) (c t : ℚ) (j : ℕ) :=
  c * exactBin q s 2 n j p - t^2 * exactBin q s 0 n j p

theorem pooled_start (a b k : ℕ) (A : Finset ℕ) (h : 0 < a ∧ a+b ≤ 6) :
    ∑ j ∈ A, beginAt a b k j =
    2^193 * ∑ u ∈ kept a b with label a b u ∈ A, term a b k u := by
  simp only [beginAt,if_pos h,← mul_sum]
  rw [sum_comm]
  simp only [sum_ite_eq,sum_filter]

def selection (A : Finset ℕ) (a b _j : ℕ) :=
  (kept a b).filter fun u => label a b u ∈ A

theorem selected_start (p : Pop) (c t : ℚ) (A : Finset ℕ) (s : Bool) (q : ℕ) :
    ∑ j ∈ A, projected q s 0 p c t j =
    2^193 * (c * (base (selection A) p 0).1 - t^2 * (base (selection A) p 0).2) := by
  simp only [projected,exactBin,sum_sub_distrib,← mul_sum,base,choose]
  split
  next h =>
    rw [pooled_start _ _ _ _ h,pooled_start _ _ _ _ h]
    let S := selection A (p 0) (p 1) 0
    have H (u : Pair) (hu : u ∈ S) : 0 < u.1 ∧ 0 < u.2 ∧ u.1+u.2 ≤ p 0+p 1 :=
      (mem_filter.mp (mem_filter.mp hu).1).2
    have K : (S.filter fun u => u.1+u.2 ≤ p 0+p 1) = S :=
      filter_true_of_mem fun u hu => (H u hu).2.2
    have eq : ∑ u ∈ S, slope (p 0) (p 1) u = ∑ u ∈ S, productAt (p 0) (p 1) u :=
      sum_congr rfl fun u hu => slope_eq h.1 h.2 (H u hu).1 (H u hu).2.1 (H u hu).2.2
    rw [K,selected,eq]
    simp only [term,show (2 : ℕ) ≠ 0 by decide,if_false,if_true,S,selection]
    ring
  next h => simp [beginAt,h]

def shiftSet (A : Finset ℕ) (d : ℕ) := (A.filter fun j => d ≤ j).image (· - d)

theorem shiftSum (A : Finset ℕ) (d : ℕ) (F : ℕ → ℚ) :
    (∑ j ∈ A, if d ≤ j then F (j-d) else 0) = ∑ j ∈ shiftSet A d, F j := by
  rw [← sum_filter,shiftSet,sum_image]
  intro i hi j hj h
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  dsimp at h
  omega

theorem step_sum (s : Bool) (hn : n < 13) (p : Pop) (c t : ℚ) (A : Finset ℕ) :
    let r := col n
    let κ := representative q p
    ∑ j ∈ A, projected q s (n+1) p c t j =
      umean (Sample q r) fun z =>
        let y := portion 16 s r κ z
        ∑ j ∈ shiftSet A (fine r p y),
          projected q s n (population (nextState r κ z)) (c*y^2) t j := by
  intro r κ
  simp only [projected,exactBin,← localStep_eq 16 s (col_lt hn),← umean_mul_left,
    ← avg_subtract,← umean_sum]
  apply umean_congr
  intro z
  rw [← shiftSum]
  apply sum_congr rfl
  intro j _
  unfold cont
  split <;> ring

theorem induction_bound (q : ℕ) (s : Bool) (hn : n ≤ 13) (p : Pop) (hp : load p = q)
    (c t : ℚ) (A : Finset ℕ) :
    ∑ j ∈ A, projected q s n p c t j ≤ 2^193 * branches 16 q s t n p c := by
  have e : population (representative q p) = p := by
    rw [representative,dif_pos (realize p hp)]
    exact (realize p hp).choose_spec
  induction n generalizing p c A with
  | zero =>
    rw [selected_start]
    have h := base_le 16 s (representative q p) (selection A) 0 c t
    rw [e] at h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [branches,walk] using h
  | succ n ih =>
    rw [step_sum s hn,branches_step s t c hn]
    dsimp only
    rw [← umean_mul_left]
    apply umean_mono
    intro z
    apply ih (by omega) _ (population_load _)
    exact rep _

def endpoint (q k j : ℕ) (s : Bool) := seed 16 (exactBin q s k 13 j) q 0
def integer (q k j : ℕ) (s : Bool) := (rounded (weights 16) 64)^[q] (digitBin s k 13 j) 0
def mixed (q k j : ℕ) := (3 * endpoint q k j true + 5 * endpoint q k j false) / 8
def proposed (q k j : ℕ) := (3 * integer q k j true + 5 * integer q k j false) / 8

theorem close_lane (q k : ℕ) (hj : j < 79) (s : Bool) :
    bracket (endpoint q k j s) (integer q k j s) (cost q 13 + q) := by
  apply seed_error (.inl rfl)
  intro p hp
  simp [load] at hp
  exact digit_error s le_rfl _ hj p hp

theorem close_bin (hq : q ≤ 28) (k : ℕ) (hj : j < 79) :
    bracket (mixed q k j) (proposed q k j) Clip.err := by
  have h := mix_error (close_lane q k hj true) (close_lane q k hj false)
  have size : cost q 13 + q + 1 ≤ Clip.err := by unfold cost Clip.err; omega
  exact ⟨h.1,h.2.trans (add_le_add le_rfl (Nat.cast_le.mpr size))⟩

theorem collect (s : Bool) (q : ℕ) (t : ℚ) (A : Finset ℕ) :
    (∑ j ∈ A, (endpoint q 2 j s - t^2 * endpoint q 0 j s)) ≤
      2^193 * ∑ x ∈ univ.erase (0 : Fin 8), launch 16 q x t s := by
  have hu : Lane.Route 16 := .inl rfl
  simp only [endpoint,launch,← seed_eq hu,startMean,zero_add,← umean_mul_left,
    ← avg_subtract,← umean_sum]
  apply umean_mono
  intro v
  let κ : State q := fun i => startClass (v i)
  simpa only [projected,one_mul,branches,κ] using
    induction_bound q s le_rfl (population κ) (population_load κ) 1 t A

theorem selected_bound (q : ℕ) (t : ℚ) (A : Finset ℕ) :
    (∑ j ∈ A, (mixed q 2 j - t^2 * mixed q 0 j)) ≤ 2^193 * forks 16 q t := by
  have a := collect true q t A
  have b := collect false q t A
  simp only [mixed,forks,← sum_div,← mul_div_assoc,sum_sub_distrib,
    mul_add,sum_add_distrib,← mul_sum] at *
  linarith only [a,b]

def debit (q : ℕ) (t : ℚ) (j : ℕ) :=
  (proposed q 2 j : ℚ) - t^2 * (proposed q 0 j + (Clip.err : ℚ))

theorem lower_bound (hq : q ≤ 28) (t : ℚ) :
    (∑ j ∈ range 79, max 0 (debit q t j)) / 2^193 ≤ forks 16 q t := by
  let A := (range 79).filter fun j => 0 < debit q t j
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (selected_bound q t A)
  unfold A
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  have hj := mem_range.mp hj
  unfold debit
  split
  next h =>
    rw [max_eq_right h.le]
    exact sub_le_sub (close_bin hq 2 hj).1 (mul_le_mul_of_nonneg_left (close_bin hq 0 hj).2
      (sq_nonneg _))
  next h => exact max_le le_rfl (le_of_not_gt h)

/-- A natural-number test, allowing a lower approximation to the second
moment and an upper approximation to the mass. -/
def credit (a b : ℕ) (v w : ℕ → ℕ) :=
  ∑ j ∈ range 79, (v j * b^2 - (w j + Clip.err) * a^2)

set_option maxHeartbeats 60000
theorem scale_le (f X : ℚ) (H : f * 2^17 ≤ X) : f / 2^176 ≤ X / 2^193 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),show (2:ℚ)^193 = 2^17 * 2^176 by norm_num,← mul_assoc]
  exact mul_le_mul_of_nonneg_right H (by positivity)

theorem one_le (hb : 0 < b) (v w x y : ℕ)
    (hv : v ≤ x) (hw : y ≤ w) :
    ((v * b^2 - (w + Clip.err) * a^2 : ℕ) : ℚ) ≤
    max 0 ((x : ℚ) - ((a:ℚ)/b)^2 * (y + (Clip.err : ℚ))) * (b:ℚ)^2 := by
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  rw [Loss.cast_diff,max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul]
  push_cast
  refine max_le_max le_rfl ?_
  rw [sub_mul,div_pow,mul_right_comm (_ / _),div_mul_cancel₀ _ (by positivity),mul_comm ((a:ℚ)^2)]
  gcongr

theorem test_le (hb : 0 < b) (v w x y : ℕ → ℕ) (f : ℕ)
    (hv : ∀ j, j < 79 → v j ≤ x j)
    (hw : ∀ j, j < 79 → y j ≤ w j)
    (test : f * 2^17 * b^2 ≤ credit a b v w) :
    Loss.units 176 f ≤ (∑ j ∈ range 79, max 0
      ((x j : ℚ) - ((a:ℚ)/b)^2 * (y j + (Clip.err : ℚ)))) / 2^193 := by
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  apply scale_le
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℚ) < (b:ℚ)^2)).mp
  have H := Nat.cast_le (α := ℚ) |>.mpr test
  unfold credit at H
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum] at H
  refine H.trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  exact one_le hb _ _ _ _ (hv j (mem_range.mp hj)) (hw j (mem_range.mp hj))
theorem certified (hq : q ≤ 28) (hb : 0 < b) (v w : ℕ → ℕ) (f : ℕ)
    (hv : ∀ j, j < 79 → v j ≤ proposed q 2 j)
    (hw : ∀ j, j < 79 → proposed q 0 j ≤ w j)
    (test : f * 2^17 * b^2 ≤ credit a b v w) :
    Loss.units 176 f ≤ forks 16 q ((a : ℚ)/b) :=
  (test_le hb v w _ _ f hv hw test).trans (lower_bound hq _)

end
end Pair54.Row.Live.Pairs.Fork
