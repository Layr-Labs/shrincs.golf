import ShrincsGolfCandidate.S2795.PathSlot
import Mathlib.Algebra.Polynomial.Roots
/-!
# The closed sum of a 16-leaf round by hits at the target leaf (`PathCnt.lean`)

`law_row`: for `x` hits, the program's number (a sum over own signatures and other signatures) packs the exact counts `cnt` by hits in `Ex` and score.
-/
set_option exponentiation.threshold 100000
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
open P512S (group)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt)

/-- Equal polynomials have equal coefficients. -/
theorem coef_eq {n : ℕ} {f g : ℕ → ℤ} (h : ∀ Y : ℤ, ∑ x ∈ range n, f x * Y ^ x = ∑ x ∈ range n, g x * Y ^ x) {x : ℕ} (hx : x < n) : f x = g x := by
  have e : (∑ x ∈ range n, Polynomial.C (f x) * Polynomial.X ^ x) = ∑ x ∈ range n, Polynomial.C (g x) * Polynomial.X ^ x :=
    Polynomial.funext fun Y => by simpa [Polynomial.eval_finset_sum] using h Y
  have := congrArg (fun p => Polynomial.coeff p x) e
  simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, hx] using this

theorem shift_sum (a b v : ℕ) (hv : v ≤ a) (f : ℕ → ℤ) (Y : ℤ) :
    ∑ x ∈ range (a + b + 1), (if v ≤ x then ((b.choose (x - v) : ℕ) : ℤ) * f (x - v) else 0) * Y ^ x = ∑ k ∈ range (b + 1), ((b.choose k : ℕ) : ℤ) * f k * Y ^ (v + k) := by
  rw [show a + b + 1 = v + (a - v + b + 1) by omega, sum_range_add, sum_eq_zero fun x hx => ?_, zero_add]
  · rw [show a - v + b + 1 = b + 1 + (a - v) by omega, sum_range_add, sum_eq_zero (s := range (a - v)) fun k _ => ?_, add_zero]
    · exact sum_congr rfl fun k _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [mem_range] at hx; rw [if_neg (by omega), zero_mul]

/-- Other signatures at other leaves. -/
theorem FS_pow (mo : ℕ) (S : Finset (Fin 4)) (b : ℕ) (Y V : ℤ) : FS mo S b Y V = ∑ k ∈ range (b + 1), ((b.choose k : ℕ) : ℤ) * FS mo S (b - k) 0 V * Y ^ k := by
  unfold FS
  simp only [mul_sum, sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [add_assoc Y, add_pow, mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by rw [zero_add]; ring

section
attribute [local instance 10] Classical.propDecidable
variable {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (cp : Fin 4 → ℕ)
/-- Own signature that is not at the target leaf. -/
noncomputable def ew (mo : ℕ) (t : Fin 4 → ℕ) (V : ℤ) : ℤ := ∑ d, ow dg cp t d * (eL mo d * V + rL mo d)
/-- Sum over the grid of thresholds. -/
def bxS (cp : Fin 4 → ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ := ∑ x ∈ range (cp 0 + 2), ∑ y ∈ range (cp 1 + 2), ∑ z ∈ range (cp 2 + 2), ∑ u ∈ range (cp 3 + 2), f x y z u
theorem bxS_sum {ι : Type} (S : Finset ι) (f : ι → ℕ → ℕ → ℕ → ℕ → ℤ) : bxS cp (fun a b c d => ∑ i ∈ S, f i a b c d) = ∑ i ∈ S, bxS cp (f i) := by
  unfold bxS
  simp only [sum_comm (s := range _) (t := S)]
theorem bxS_mul (c : ℤ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) : bxS cp (fun a b d e => f a b d e * c) = bxS cp f * c := by unfold bxS; simp only [sum_mul]
theorem bxS_congr {f g : ℕ → ℕ → ℕ → ℕ → ℤ} (h : ∀ a < cp 0 + 2, ∀ b < cp 1 + 2, ∀ c < cp 2 + 2, ∀ d < cp 3 + 2, f a b c d = g a b c d) : bxS cp f = bxS cp g :=
  sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => sum_congr rfl fun d hd => h a (mem_range.mp ha) b (mem_range.mp hb) c (mem_range.mp hc) d (mem_range.mp hd)
/-- Levels that are not completely covered. -/
def flv (cp : Fin 4 → ℕ) (a b c d : ℕ) : Finset (Fin 4) := univ.filter fun j => ![a, b, c, d] j ≤ cp j
/-- The finite set with the bits of `S`. -/
def Sb4 (S : ℕ) : Finset (Fin 4) := univ.filter fun j => S.testBit j
/-- Own signatures: `v` at the target leaf, `w` elsewhere, levels `S`. -/
noncomputable def OZ (mo : ℕ) (G : ℤ → ℤ) (V : ℤ) (v w S : ℕ) : ℤ := (((v + w).choose v : ℕ) : ℤ) *
  bxS cp fun a b c d => if flv cp a b c d = Sb4 S then nu (gr dg cp G) a b c d * (Tc dg ![a, b, c, d] ^ v * ew dg cp mo ![a, b, c, d] V ^ w) else 0
/-- Coefficient of `Y ^ x` in the closed sum. -/
noncomputable def rowZ (mo : ℕ) (G : ℤ → ℤ) (V : ℤ) (a b x : ℕ) : ℤ := ∑ v ∈ range (a + 1), if v ≤ x then ((b.choose (x - v) : ℕ) : ℤ) *
  ∑ S ∈ range 16, OZ dg cp mo G V v (a - v) S * FS mo (Sb4 S) (b - (x - v)) 0 V else 0

theorem Sb4_one : ∀ F : Finset (Fin 4), ∃ S < 16, Sb4 S = F ∧ ∀ S' < 16, F = Sb4 S' → S' = S := by decide +kernel
theorem by_lev (F : Finset (Fin 4)) (f : Finset (Fin 4) → ℤ) : f F = ∑ S ∈ range 16, if F = Sb4 S then f (Sb4 S) else 0 := by
  obtain ⟨S, hS, e, u⟩ := Sb4_one F
  rw [sum_eq_single_of_mem S (mem_range.mpr hS) fun S' hS' hne => if_neg fun h => hne (u S' (mem_range.mp hS') h), if_pos e.symm, e]

/-- **The closed sum by powers of `Y`.** -/
theorem LS_pow (mo : ℕ) (G : ℤ → ℤ) (a b : ℕ) (Y V : ℤ) : LS dg cp mo G a b Y V = ∑ x ∈ range (a + b + 1), rowZ dg cp mo G V a b x * Y ^ x := by
  have h1 : ∀ p q r u, nu (gr dg cp G) p q r u * (own dg cp mo ![p, q, r, u] Y V ^ a * FS mo (flv cp p q r u) b Y V) =
      ∑ x ∈ range (a + b + 1), ∑ v ∈ range (a + 1), ∑ S ∈ range 16, (if flv cp p q r u = Sb4 S then nu (gr dg cp G) p q r u * (Tc dg ![p, q, r, u] ^ v * ew dg cp mo ![p, q, r, u] V ^ (a - v)) else 0) *
        ((((v + (a - v)).choose v : ℕ) : ℤ) * (if v ≤ x then ((b.choose (x - v) : ℕ) : ℤ) * FS mo (Sb4 S) (b - (x - v)) 0 V else 0) * Y ^ x) := fun p q r u => by
    rw [sum_comm, show own dg cp mo ![p, q, r, u] Y V = Tc dg ![p, q, r, u] * Y + ew dg cp mo ![p, q, r, u] V from rfl, add_pow, sum_mul, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have hv' : v ≤ a := by rw [mem_range] at hv; omega
    rw [sum_comm, FS_pow, by_lev (flv cp p q r u) fun F => ∑ k ∈ range (b + 1), ((b.choose k : ℕ) : ℤ) * FS mo F (b - k) 0 V * Y ^ k, mul_sum, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [← mul_sum]
    rw [show v + (a - v) = a by omega]
    have s := shift_sum a b v hv' (fun k => FS mo (Sb4 S) (b - k) 0 V) Y
    split_ifs with hF
    · simp only [mul_assoc, ← mul_sum] at s ⊢
      rw [s]
      simp only [pow_add, mul_pow, mul_sum, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    · simp
  unfold LS
  change bxS cp (fun p q r u => nu (gr dg cp G) p q r u * (own dg cp mo ![p, q, r, u] Y V ^ a * FS mo (flv cp p q r u) b Y V)) = _
  simp only [h1, bxS_sum, bxS_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold rowZ
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun S _ => by unfold OZ; ring
  · simp

/-! ### Exact counts -/
variable {Z : Type} [Fintype Z] [DecidableEq Z]
/-- Covered words, as a natural number. -/
noncomputable def tn (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : ℕ := (tw dg cp M l r v).toNat
/-- Outcomes with `x` hits. -/
noncomputable def ixC (M : Finset Z) (l : L16) (x : ℕ) : Finset ((Z → L16) × (M → Om)) := univ.filter fun τ => hs univ {l} τ.1 = x
/-- Slot of an outcome: hits in `Ex`, then the score `g`, downwards. -/
noncomputable def psC (g : ℕ → ℕ) (mo : ℕ) (M : Finset Z) (l : L16) (τ : (Z → L16) × (M → Om)) : ℕ := 16 * hs univ (Ex mo l) τ.1 + (15 - g (tn dg cp M l τ.1 τ.2))
/-- Sum of `T ^ m` over the outcomes with `x` hits in slot `j`. -/
noncomputable def cnt (m : ℕ) (g : ℕ → ℕ) (mo : ℕ) (M : Finset Z) (l : L16) (x j : ℕ) : ℕ :=
  ∑ τ ∈ ixC M l x, if psC dg cp g mo M l τ = j then (if tn dg cp M l τ.1 τ.2 = 0 then 0 else tn dg cp M l τ.1 τ.2 ^ m) else 0
/-- The number that a grid value `T` contributes. -/
def gZ (m : ℕ) (g : ℕ → ℕ) (B : ℕ) (T : ℕ) : ℕ := if T = 0 then 0 else T ^ m * B ^ (15 - g T)

variable {dg cp}
theorem hs_two (mo : ℕ) (l : L16) (r : Z → L16) : hs univ {l} r + hs univ (Ex mo l) r ≤ Fintype.card Z := by rw [← hs_leaf (not_Ex mo l)]; exact hs_le _ _ _
theorem tw_nn (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : 0 ≤ tw dg cp M l r v := sum_nonneg fun _ _ => ind_nn _
theorem tn_le (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : tn dg cp M l r v ≤ Fintype.card Om := by
  unfold tn tw Tc
  rw [Int.toNat_le]
  refine (sum_le_sum fun w _ => show ind _ ≤ 1 by unfold ind; split_ifs <;> norm_num).trans ?_
  simp

/-- **The program's number for `x` hits packs the counts.** -/
theorem law_row (hc : ∀ w j, dg w j ≤ cp j) {mo : ℕ} (hm : Mo mo) (m : ℕ) (g : ℕ → ℕ) (W : ℕ) (M : Finset Z) (l : L16) {x : ℕ} (hx : x ≤ Fintype.card Z) :
    rowZ dg cp mo (fun T => (gZ m g (2 ^ W) T.toNat : ℤ)) (((2 ^ W) ^ 16 : ℕ) : ℤ) M.card (Fintype.card Z - M.card) x =
      (pack W (16 * (Fintype.card Z - x + 1)) (cnt dg cp m g mo M l x) : ℕ) := by
  have hM : M.card ≤ Fintype.card Z := card_le_univ M
  have e := fun Y => (sum_tw hc hm (fun T => (gZ m g (2 ^ W) T.toNat : ℤ)) M l Y (((2 ^ W) ^ 16 : ℕ) : ℤ)).trans (LS_pow dg cp mo _ _ _ Y _)
  simp only [show M.card + (Fintype.card Z - M.card) + 1 = Fintype.card Z + 1 by omega] at e
  have e1 : ∀ Y : ℤ, ∑ r : Z → L16, ∑ v : M → Om, (gZ m g (2 ^ W) (tw dg cp M l r v).toNat : ℤ) * (Y ^ hs univ {l} r * (((2 ^ W) ^ 16 : ℕ) : ℤ) ^ hs univ (Ex mo l) r) =
      ∑ x ∈ range (Fintype.card Z + 1), (∑ τ ∈ ixC M l x, (gZ m g (2 ^ W) (tn dg cp M l τ.1 τ.2) : ℤ) * (((2 ^ W) ^ 16 : ℕ) : ℤ) ^ hs univ (Ex mo l) τ.1) * Y ^ x := fun Y => by
    rw [← Fintype.sum_prod_type']
    simp only [ixC, sum_filter, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    have := hs_two mo l τ.1
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq (range (Fintype.card Z + 1)), if_pos (mem_range.mpr (by omega))]
    unfold tn; ring
  rw [← coef_eq (fun Y => (e1 Y).symm.trans (e Y)) (Nat.lt_succ_of_le hx)]
  unfold cnt
  rw [← group (W := W) (ixC M l x) (16 * (Fintype.card Z - x + 1)) (fun τ => if tn dg cp M l τ.1 τ.2 = 0 then 0 else tn dg cp M l τ.1 τ.2 ^ m) (psC dg cp g mo M l) fun τ hτ => ?_]
  · push_cast
    refine sum_congr rfl fun τ _ => ?_
    unfold gZ psC
    rw [pow_add, pow_mul]
    split_ifs <;> push_cast <;> ring
  · have h1 := hs_two mo l τ.1
    rw [(mem_filter.mp hτ).2] at h1
    unfold psC; omega

/-- Total of all counts. -/
theorem cnt_mass (m : ℕ) (g : ℕ → ℕ) (mo : ℕ) (M : Finset Z) (l : L16) : ∑ x ∈ range (Fintype.card Z + 1), ∑ j ∈ range (16 * (Fintype.card Z - x + 1)), cnt dg cp m g mo M l x j ≤
    16 ^ Fintype.card Z * Fintype.card Om ^ (m + M.card) := by
  have h1 : ∀ x, ∑ j ∈ range (16 * (Fintype.card Z - x + 1)), cnt dg cp m g mo M l x j ≤ ∑ τ ∈ ixC (Om := Om) M l x, Fintype.card Om ^ m := fun x => by
    unfold cnt
    rw [sum_comm]
    refine sum_le_sum fun τ _ => ?_
    rw [sum_ite_eq (range _)]
    have := Nat.pow_le_pow_left (tn_le (dg := dg) (cp := cp) M l τ.1 τ.2) m
    split_ifs <;> first | exact Nat.zero_le _ | exact this
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  simp only [ixC, sum_filter]
  rw [sum_comm]
  refine (sum_le_sum fun τ _ => show _ ≤ Fintype.card Om ^ m by rw [sum_ite_eq (range _)]; split_ifs; exacts [le_rfl, Nat.zero_le _]).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, smul_eq_mul, pow_add]; ring

/-- **The counts give the law**, for `a + x ≥ 1`. -/
theorem law_cnt (hc : ∀ w j, dg w j ≤ cp j) [Nonempty Om] {m : ℕ} (hm : 1 ≤ m) {sc : ℚ → ℕ} {g : ℕ → ℕ} (hg : ∀ T, 1 ≤ T → T ≤ Fintype.card Om → sc ((T : ℚ) / Fintype.card Om) = g T) (mo : ℕ) (M : Finset Z) (l : L16) (x e d : ℕ) (hd : d ≤ 15) :
    umean (Z → L16) (fun r => umean (M → Om) fun v => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ sc (fr4 dg M l r v) = d then fr4 dg M l r v ^ m else 0) *
      (16 ^ Fintype.card Z * Fintype.card Om ^ (m + M.card)) ≤ if M.card + x = 0 then 0 else (cnt dg cp m g mo M l x (16 * e + (15 - d)) : ℚ) := by
  have pN : (Fintype.card Om : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : umean (Z → L16) (fun r => umean (M → Om) fun v => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ sc (fr4 dg M l r v) = d then fr4 dg M l r v ^ m else 0) *
      (16 ^ Fintype.card Z * Fintype.card Om ^ (m + M.card)) = ∑ τ : (Z → L16) × (M → Om), if hs univ {l} τ.1 = x then
        (if hs univ (Ex mo l) τ.1 = e ∧ sc (fr4 dg M l τ.1 τ.2) = d then (fr4 dg M l τ.1 τ.2 * Fintype.card Om) ^ m else 0) else 0 := by
    unfold umean
    rw [Fintype.sum_prod_type, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← sum_div]
    push_cast
    rw [div_div, pow_add, mul_comm ((Fintype.card Om : ℚ) ^ m), mul_comm ((Fintype.card Om : ℚ) ^ M.card) (16 ^ _), ← mul_assoc ((16 : ℚ) ^ _), ← mul_assoc, div_mul_cancel₀ _ (by positivity), sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : hs univ {l} r = x <;> simp only [h1, true_and, false_and, if_true, if_false, zero_mul, ite_mul, mul_pow]
  rw [e1]
  have key : ∀ τ : (Z → L16) × (M → Om), M.Nonempty ∨ (∃ i, τ.1 i = l) → fr4 dg M l τ.1 τ.2 = (tn dg cp M l τ.1 τ.2 : ℚ) / Fintype.card Om := fun τ h => by
    rw [fr4_tw hc M l τ.1 τ.2 h]; congr 1; unfold tn; exact_mod_cast (Int.toNat_of_nonneg (tw_nn M l τ.1 τ.2)).symm
  split_ifs with h0
  · refine (sum_eq_zero fun τ _ => ?_).le
    split_ifs with h1 h2
    · have : ¬ (M.Nonempty ∨ ∃ i, τ.1 i = l) := by
        rintro (h | ⟨i, hi⟩)
        · have := card_pos.mpr h; omega
        · have : 0 < hs univ {l} τ.1 := card_pos.mpr ⟨i, by simpa using hi⟩
          omega
      rw [fr4_zero M l τ.1 τ.2 this, zero_mul, zero_pow (by omega)]
    all_goals rfl
  · unfold cnt ixC
    push_cast
    rw [sum_filter]
    refine sum_le_sum fun τ _ => ?_
    have nn : (0 : ℚ) ≤ if psC dg cp g mo M l τ = 16 * e + (15 - d) then (if tn dg cp M l τ.1 τ.2 = 0 then 0 else (tn dg cp M l τ.1 τ.2 : ℚ) ^ m) else 0 := by split_ifs <;> positivity
    by_cases h1 : hs univ {l} τ.1 = x
    swap
    · rw [if_neg h1, if_neg h1]
    rw [if_pos h1, if_pos h1]
    by_cases h2 : hs univ (Ex mo l) τ.1 = e ∧ sc (fr4 dg M l τ.1 τ.2) = d
    swap
    · rw [if_neg h2]; exact nn
    rw [if_pos h2]
    by_cases hn : M.Nonempty ∨ ∃ i, τ.1 i = l
    · rw [key τ hn] at h2 ⊢
      rw [div_mul_cancel₀ _ pN]
      rcases Nat.eq_zero_or_pos (tn dg cp M l τ.1 τ.2) with h3 | h3
      · rw [h3, Nat.cast_zero, zero_pow (by omega)]; simp
      · have : psC dg cp g mo M l τ = 16 * e + (15 - d) := by unfold psC; rw [h2.1, ← hg _ h3 (tn_le M l τ.1 τ.2), h2.2]
        rw [if_pos this, if_neg h3.ne']
    · rw [fr4_zero M l τ.1 τ.2 hn, zero_mul, zero_pow (by omega)]; exact nn
end
end P512E
