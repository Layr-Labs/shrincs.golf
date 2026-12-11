import ShrincsGolfCandidate.S2795.PairLaw3
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The local law from one closed check (`Law4.lean`)
-/

namespace P512S

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset P512L
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac fN_eq f1_eq f2_eq f3_eq)

/-- The score of `T` covered words is `sT T`. -/
def ScOK (sc : ℚ → ℕ) : Prop := ∀ T : ℕ, 1 ≤ T → T ≤ 47 → sc ((T : ℚ) / 47) = sT T

/-- The nearest integer to `-2 log2 f`. -/
def scQ (f : ℚ) : ℕ := Nat.log2 ⌊2 / f ^ 4⌋₊ / 2

theorem scQ_ok : ScOK scQ := fun T h1 _ => by
  have e : (2 : ℚ) / ((T : ℚ) / 47) ^ 4 = ((2 * 47 ^ 4 : ℕ) : ℚ) / ((T ^ 4 : ℕ) : ℚ) := by
    have : (T : ℚ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
    push_cast; field_simp; norm_num
  unfold scQ
  rw [e, Nat.floor_div_eq_div]; rfl

theorem sT_le : ∀ T < 48, sT T < 12 := by decide +kernel

theorem al_iff {n : ℕ} {f : ℕ → Bool} (h : al n f = true) : ∀ i < n, f i = true := by
  have key : ∀ l : List ℕ, fo (fun a r => cond (f a) r false) true l = true → ∀ i ∈ l, f i = true := fun l => by
    induction l with
    | nil => intro _ i hi; simp at hi
    | cons a l ih =>
      intro h i hi
      have h' : cond (f a) (fo (fun a r => cond (f a) r false) true l) false = true := h
      cases ha : f a with
      | false => rw [ha] at h'; exact absurd h' (by simp)
      | true =>
        rw [ha] at h'
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha
        · exact ih h' i hi
  exact fun i hi => key _ h i (List.mem_range.mpr hi)

/-- What the check says. -/
theorem lawC_spec {m W WK q : ℕ} {K : List (List (List ℕ))} (h : lawC m W WK q K = true) {s a x e : ℕ} (hs : s ≤ q) (ha : a < 8)
    (has : a ≤ s) (hx : x ≤ s) (hax : a + x ≠ 0) (he : e < 12) :
    slot W (zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a)) (12 * x + e) * 2 ^ 24 ≤ 47 ^ (m + a) * kd WK K s a x e := by
  unfold lawC at h
  simp only [fN_eq, f2_eq, f3_eq] at h
  have h1 := al_iff (al_iff h s (Nat.lt_succ_of_le hs)) a ha
  rw [cond_ble, if_pos has] at h1
  simp only [fN_eq] at h1
  unfold cka at h1
  simp only [fN_eq] at h1
  have h2 := al_iff h1 x (Nat.lt_succ_of_le hx)
  rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h2
  have h3 := Nat.le_of_ble_eq_true (al_iff h2 e he)
  have e1 : slot W (zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a)) (12 * x + e) =
      zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a) / ((2 ^ W) ^ 12) ^ x / (2 ^ W) ^ e % 2 ^ W := by
    unfold slot; rw [pow_add, pow_mul, Nat.div_div_eq_div_mul]
  rw [e1]
  exact h3

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Number of covered words from the thresholds. -/
noncomputable def tw (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : ℕ :=
  Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)

theorem frZ_tw (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (h : M.Nonempty ∨ ∃ i, r i = l) :
    frZ M l r v = (tw M l r v : ℚ) / 47 := by
  unfold frZ umean tw Tc
  rw [card_wd, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun w _ => if_congr ((cov_tau M l r v w h).trans ?_) rfl rfl
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

theorem frZ_zero (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (h : ¬ (M.Nonempty ∨ ∃ i, r i = l)) :
    frZ M l r v = 0 := by
  unfold frZ umean
  rw [sum_eq_zero fun w _ => if_neg fun h' => h h'.2, zero_div]

theorem gt_eq (m B T : ℕ) : gt m B T = (if T = 0 then 0 else T ^ m) * B ^ sT T := by
  cases T with
  | zero => simp [gt]
  | succ n => rw [if_neg (Nat.succ_ne_zero n)]; rfl

/-- **The local law holds for the literal `K`** if the closed check `lawC` passes. -/
theorem law_ok {sc : ℚ → ℕ} {m W WK q : ℕ} {K : List (List (List ℕ))} (hsc : ScOK sc) (hm : 1 ≤ m)
    (hW : 8 ^ q * 47 ^ 7 * 47 ^ m < 2 ^ W) (hc : lawC m W WK q K = true) : LawOK sc m q (kd WK K) := by
  intro s a x e hsq has ha hx Z _ _ M l hs hM
  set H : (Z → Leaf) → ℕ := fun r => (univ.filter fun i => r i = l).card with hH
  have hHs : ∀ r, H r ≤ s := fun r => hs ▸ card_le_univ _
  have nn : (0 : ℚ) ≤ kd WK K s a x e := Nat.cast_nonneg _
  have zero : (∀ r : Z → Leaf, ∀ v : M → Wd, (if H r = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0) = 0) →
      wgt sc m M l x e * 2 ^ (3 * s + 24) ≤ kd WK K s a x e := fun h => by
    have : wgt sc m M l x e = 0 := by
      unfold wgt umean
      rw [sum_eq_zero fun r _ => by rw [sum_eq_zero fun v _ => h r v, zero_div], zero_div]
    rw [this, zero_mul]; exact nn
  have tl : ∀ r v, tw M l r v ≤ 47 := fun r v => Tc_le _ _ _
  by_cases hax : a + x = 0
  · refine zero fun r v => ?_
    split_ifs with h
    · rw [frZ_zero, zero_pow (by omega)]
      rintro (h' | ⟨i, hi⟩)
      · have := card_pos.mpr h'; omega
      · have : 0 < H r := card_pos.mpr ⟨i, by simpa using hi⟩
        omega
    · rfl
  by_cases he : e < 12
  swap
  · refine zero fun r v => ?_
    split_ifs with h
    · by_cases hn : M.Nonempty ∨ ∃ i, r i = l
      · rw [frZ_tw M l r v hn] at h ⊢
        rcases Nat.eq_zero_or_pos (tw M l r v) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_div, zero_pow (by omega)]
        · have := sT_le _ (Nat.lt_succ_of_le (tl r v))
          rw [hsc _ h0 (tl r v)] at h; omega
      · rw [frZ_zero M l r v hn, zero_pow (by omega)]
    · rfl
  have spec := lawC_spec hc hsq ha has hx hax he
  let wt : (Z → Leaf) → (M → Wd) → ℕ := fun r v => if tw M l r v = 0 then 0 else tw M l r v ^ m
  let ix : (Z → Leaf) → (M → Wd) → ℕ := fun r v => 12 * H r + sT (tw M l r v)
  let z : ℕ → ℕ := fun i => ∑ r : Z → Leaf, ∑ v : M → Wd, if ix r v = i then wt r v else 0
  have wl : ∀ r v, wt r v ≤ 47 ^ m := fun r v => by
    simp only [wt]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_left (tl r v) m
  have zN' : zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a) = pack W (12 * (s + 1)) z := by
    subst hM
    rw [zN_eq m _ _ M l hs ha hsq]
    unfold pack
    simp only [z, sum_mul]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [ite_mul, zero_mul]
    have h1 := hHs r
    have h2 := sT_le _ (Nat.lt_succ_of_le (tl r v))
    rw [sum_ite_eq, if_pos (mem_range.mpr (by simp only [ix]; omega))]
    change _ = gt m (2 ^ W) (tw M l r v) * _
    rw [gt_eq]
    simp only [wt, ix, pow_add, pow_mul, hH]
    ring
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 47 ^ a := by rw [Fintype.card_fun, card_wd, Fintype.card_coe, hM]
  have zl : ∀ i, z i < 2 ^ W := fun i => by
    refine lt_of_le_of_lt ?_ hW
    calc z i ≤ ∑ _r : Z → Leaf, ∑ _v : M → Wd, 47 ^ m := sum_le_sum fun r _ => sum_le_sum fun v _ => by
          split_ifs
          · exact wl r v
          · exact Nat.zero_le _
      _ = 8 ^ s * 47 ^ a * 47 ^ m := by
          simp only [sum_const, card_univ, cL, cW, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hsq)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [zN', slot_pack (fun i _ => zl i) (by omega)] at spec
  have main : wgt sc m M l x e * (8 ^ s * 47 ^ a * 47 ^ m) ≤ z (12 * x + e) := by
    have e1 : wgt sc m M l x e * (8 ^ s * 47 ^ a * 47 ^ m) = ∑ r : Z → Leaf, ∑ v : M → Wd,
        (if H r = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0) * 47 ^ m := by
      simp_rw [← sum_mul]
      unfold wgt umean
      rw [cL, cW, ← sum_div]
      push_cast
      rw [div_div, mul_comm ((47 : ℚ) ^ a), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    rw [e1]
    simp only [z]
    push_cast
    refine sum_le_sum fun r _ => sum_le_sum fun v _ => ?_
    have pos : (0 : ℚ) ≤ if ix r v = 12 * x + e then (wt r v : ℚ) else 0 := by split_ifs <;> positivity
    split_ifs at pos ⊢ with h h' h'
    · by_cases hn : M.Nonempty ∨ ∃ i, r i = l
      · rw [frZ_tw M l r v hn, div_pow, div_mul_cancel₀ _ (by positivity)]
        simp only [wt]
        split_ifs with h0
        · rw [h0, Nat.cast_zero, zero_pow (by omega)]
        · push_cast; exact le_rfl
      · rw [frZ_zero M l r v hn, zero_pow (by omega), zero_mul]; exact pos
    · by_cases hn : M.Nonempty ∨ ∃ i, r i = l
      · rw [frZ_tw M l r v hn] at h ⊢
        rcases Nat.eq_zero_or_pos (tw M l r v) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_div, zero_pow (by omega), zero_mul]
        · rw [hsc _ h0 (tl r v)] at h
          exact absurd (by simp only [ix]; omega) h'
      · rw [frZ_zero M l r v hn, zero_pow (by omega), zero_mul]
    · rw [zero_mul]; exact pos
    · rw [zero_mul]
  have spec' : (z (12 * x + e) : ℚ) * 2 ^ 24 ≤ 47 ^ (m + a) * kd WK K s a x e := by exact_mod_cast spec
  have p8 : (2 : ℚ) ^ (3 * s + 24) = 8 ^ s * 2 ^ 24 := by rw [pow_add, pow_mul]; norm_num
  have hp : (0 : ℚ) < 47 ^ (m + a) := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 24)).trans spec')
  rw [p8, pow_add]; ring

theorem nth_take {α : Type} (d : α) : ∀ (n : ℕ) (l : List α) (i : ℕ), i < n →
    ShrincsGolfCandidate.M167_2832.SplitFast.nth d (l.take n) i = ShrincsGolfCandidate.M167_2832.SplitFast.nth d l i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | n + 1, _ :: l, i + 1, h => nth_take d n l i (Nat.lt_of_succ_lt_succ h)

/-- A table for load `q` serves all smaller loads. -/
theorem LawOK.mono {sc : ℚ → ℕ} {m q q' : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LawOK sc m q w) (hq : q' ≤ q) : LawOK sc m q' w :=
  fun s a x e hs ha h8 hx _ _ _ M l h1 h2 => h s a x e (hs.trans hq) ha h8 hx M l h1 h2

/-- The first `q' + 1` rows serve load `q'`. -/
theorem LawOK.take {sc : ℚ → ℕ} {m q q' W : ℕ} {K : List (List (List ℕ))} (h : LawOK sc m q (kd W K)) (hq : q' ≤ q) :
    LawOK sc m q' (kd W (K.take (q' + 1))) := fun s a x e hs ha h8 hx _ _ _ M l h1 h2 => by
  have e1 : kd W (K.take (q' + 1)) s a x e = kd W K s a x e := by
    unfold kd at3; rw [nth_take _ _ _ _ (Nat.lt_succ_of_le hs)]
  rw [e1]; exact h.mono hq s a x e hs ha h8 hx M l h1 h2

end
end P512S
