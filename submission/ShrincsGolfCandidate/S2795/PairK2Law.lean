import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PairMFin

/-!
# Local law of two targets with one owner at the same leaf (`K2Law.lean`)

Both targets have the same thresholds, so the law is the mean of the squared coverage: the proved one-leaf count `zN_eq` with exponent 2 and no score
(`B = 1`). Slot `x` (`W` bits) of `zN 2 1 (2 ^ W)` holds the sum of `T ^ 2` over the outcomes with `x` hits and `T` covered words.
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open Finset
open P512L (TT gt pts own frn zp fil al)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f2 f3 fN_eq f2_eq f3_eq mp tab)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)

/-- All hits `x`, slot `i`: `z` holds the exact numerators over `D`. With no own signature and no hit nothing is covered. -/
noncomputable def k2x (Y s a i D z : ℕ) (R : List ℕ) : Bool := fN (Nat.pow (Nat.pow 2 256) i) fun I => fN (Nat.pow 2 256) fun C =>
  al (Nat.succ s) fun x => cond (Nat.beq (Nat.add a x) 0) true
    (Nat.ble (Nat.mul (Nat.mod (Nat.div z (Nat.pow Y x)) Y) 1099511627776) (Nat.mul D (Nat.mod (Nat.div (nth 0 R x) I) C)))
/-- **The check**: the literal `K` bounds the same-leaf law for all loads up to `q`. -/
noncomputable def k2C (W q : ℕ) (K : List (List ℕ)) : Bool :=
  fN (Nat.pow 2 W) fun Y => f3 (mp (mp (mp (gt 2 1))) TT) fun G => f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL =>
  f2 (own LL 1) fun AP => f2 (own LL 2) fun AN => f2 (frn q Y) fun F => al (Nat.succ q) fun s => fN (Nat.pow 8 s) fun E =>
  cond (al 8 fun a => cond (Nat.ble a s) (fN (Nat.sub s a) fun b => fN (Nat.sub (zp AP F a b) (zp AN F a b)) fun z =>
      fN (Nat.mul (Nat.pow 47 (Nat.add a 2)) E) fun D => k2x Y s a (Nat.sub (cond (Nat.ble s 8) s 8) a) D z (nth [] K s)) true)
    (cond (Nat.ble 8 s) (fN (Nat.pow (Nat.add Y 7) s) fun z => k2x Y s 8 0 E z (nth [] K s)) true) false

theorem k2x_spec {W s a i D z : ℕ} {K : List (List ℕ)} (h : k2x (2 ^ W) s a i D z (nth [] K s) = true) {x : ℕ} (hx : x ≤ s) (hax : a + x ≠ 0) :
    slot W z x * 2 ^ 40 ≤ D * k2s K s x i := by
  unfold k2x at h
  simp only [fN_eq] at h
  have h2 := al_iff h x (Nat.lt_succ_of_le hx)
  rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h2
  exact Nat.le_of_ble_eq_true h2

/-- What the check says. -/
theorem k2C_spec {W q : ℕ} {K : List (List ℕ)} (h : k2C W q K = true) {s x : ℕ} (hs : s ≤ q) (hx : x ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (zN 2 1 (2 ^ W) q a (s - a)) x * 2 ^ 40 ≤ 47 ^ (a + 2) * 8 ^ s * k2s K s x (min s 8 - a)) ∧
    (8 ≤ s → slot W ((2 ^ W + 7) ^ s) x * 2 ^ 40 ≤ 8 ^ s * k2s K s x 0) := by
  unfold k2C at h
  rw [fN_eq, f3_eq, f2_eq, f3_eq, f2_eq, f2_eq, f2_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hs)
  rw [fN_eq] at h1
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp ((Bool.cond_false_right _ _).symm.trans h1)
  refine ⟨fun a ha has hax => ?_, fun h8 => ?_⟩
  · have h4 := al_iff h2 a ha
    rw [cond_ble, if_pos has, fN_eq, fN_eq, fN_eq, cond_ble] at h4
    have h5 := k2x_spec h4 hx hax
    simp only [Nat.sub_eq, ← Nat.min_def] at h5
    exact h5
  · rw [cond_ble, if_pos h8, fN_eq] at h3
    exact k2x_spec h3 hx (by omega)

/-- Slot `x` of a packed sum over outcomes. -/
theorem slotK2 {Ω : Type} [Fintype Ω] (f H : Ω → ℕ) {W s x : ℕ} (hH : ∀ o, H o ≤ s) (hf : ∑ o, f o < 2 ^ W) (hx : x ≤ s) :
    slot W (∑ o, f o * (2 ^ W) ^ H o) x = ∑ o, if H o = x then f o else 0 := by
  have e : ∑ o, f o * (2 ^ W) ^ H o = pack W (s + 1) fun i => ∑ o, if H o = i then f o else 0 := by
    unfold pack
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (hH o)))]
  rw [e, slot_pack (fun i _ => lt_of_le_of_lt (sum_le_sum fun o _ => by split_ifs <;> simp) hf) (Nat.lt_succ_of_le hx)]

theorem gt21 (T : ℕ) : gt 2 1 T = T ^ 2 := by
  rw [gt_eq, one_pow, mul_one]; split_ifs with h <;> simp [h]

section
attribute [local instance 10] Classical.propDecidable

/-- **The same-leaf law holds for the literal `K`** if the closed check passes. -/
theorem k2_ok {W q : ℕ} {K : List (List ℕ)} (hW : 8 ^ q * 47 ^ 9 < 2 ^ W) (hc : k2C W q K = true) : K2OKm q (k2Q K) := by
  intro Z _ _ M l x hZ hx
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  rw [hs] at hZ hx ⊢
  have hMs : M.card ≤ s := hs ▸ card_le_univ M
  obtain ⟨c1, c2⟩ := k2C_spec hc hZ hx
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 47 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  have hH : ∀ r : Z → Leaf, (univ.filter fun i => r i = l).card ≤ s := fun r => hs ▸ card_le_univ _
  unfold k2Q
  rw [Nat.add_sub_cancel' hMs, le_div_iff₀ (by positivity)]
  rcases Nat.lt_or_ge M.card 8 with ha | ha
  · rw [min_eq_left ha.le]
    by_cases hax : M.card + x = 0
    · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
      rw [mul_eq_zero]; left
      unfold umean
      rw [sum_eq_zero fun r _ => ?_, zero_div]
      rw [sum_eq_zero fun v _ => ?_, zero_div]
      split_ifs with h
      · rw [frZ_zero M l r v, zero_mul]
        rintro (h' | ⟨i, hi⟩)
        · have := card_pos.mpr h'; omega
        · have : 0 < (univ.filter fun i => r i = l).card := card_pos.mpr ⟨i, by simpa using hi⟩
          omega
      · rfl
    have spec := c1 _ ha hMs hax
    have zz : zN 2 1 (2 ^ W) q M.card (s - M.card) = ∑ p : (Z → Leaf) × (M → Wd), tw M l p.1 p.2 ^ 2 * (2 ^ W) ^ (univ.filter fun i => p.1 i = l).card := by
      rw [zN_eq 2 1 _ M l hs ha hZ, Fintype.sum_prod_type]
      simp only [gt21]; rfl
    rw [zz, slotK2 (fun p : (Z → Leaf) × (M → Wd) => tw M l p.1 p.2 ^ 2) (fun p => (univ.filter fun i => p.1 i = l).card) (fun p => hH p.1) ?_ hx,
      Fintype.sum_prod_type] at spec
    swap
    · refine lt_of_le_of_lt ((sum_le_sum fun p _ => (Nat.pow_le_pow_left (Tc_le _ _ _) 2 : tw M l p.1 p.2 ^ 2 ≤ 47 ^ 2)).trans ?_) hW
      rw [sum_const, card_univ, Fintype.card_prod, cL, cW, smul_eq_mul, mul_assoc, ← pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hZ) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) *
        (47 ^ (M.card + 2) * 8 ^ s) ≤ ∑ r : Z → Leaf, ∑ v : M → Wd, if (univ.filter fun i => r i = l).card = x then (tw M l r v : ℚ) ^ 2 else 0 := by
      unfold umean
      rw [cL, cW, ← sum_div]
      push_cast
      rw [div_div, pow_add, show ((47 : ℚ) ^ M.card * 47 ^ 2 * 8 ^ s) = (47 ^ M.card * 8 ^ s) * 47 ^ 2 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), sum_mul]
      refine sum_le_sum fun r _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      split_ifs
      · by_cases h : M.Nonempty ∨ ∃ i, r i = l
        · rw [frZ_tw M l r v h]; exact le_of_eq (by ring)
        · rw [frZ_zero M l r v h, zero_mul, zero_mul]; positivity
      · rw [zero_mul]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 47 ^ (M.card + 2) * 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
  · have h8 : 8 ≤ s := ha.trans hMs
    rw [min_eq_right ha, min_eq_right h8, Nat.sub_self]
    have spec := c2 h8
    have gf : (2 ^ W + 7) ^ s = ∑ r : Z → Leaf, 1 * (2 ^ W) ^ (univ.filter fun i => r i = l).card := by
      have e1 := sum_fn (F := Z) fun y : Leaf => if y = l then ((2 ^ W : ℕ) : ℤ) else 1
      simp only [← pow_hits] at e1
      have e2 : (∑ y : Leaf, if y = l then ((2 ^ W : ℕ) : ℤ) else 1) = (2 ^ W : ℕ) + 7 := by
        rw [← add_sum_erase _ _ (mem_univ l), if_pos rfl, sum_congr rfl fun y hy => if_neg (ne_of_mem_erase hy), sum_const,
          card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]; rfl
      rw [e2, hs] at e1
      zify
      simp only [one_mul]
      push_cast at e1
      exact e1.symm
    rw [gf, slotK2 (fun _ : Z → Leaf => 1) (fun r => (univ.filter fun i => r i = l).card) hH ?_ hx] at spec
    swap
    · rw [sum_const, card_univ, cL, smul_eq_mul, mul_one]
      refine lt_of_le_of_lt ?_ hW
      exact (Nat.pow_le_pow_right (by norm_num) hZ).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) *
        8 ^ s ≤ ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x then (1 : ℚ) else 0 := by
      rw [umean, cL]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · exact (umean_mono fun v => mul_le_one₀ (frZ_le_one M l r v) (frZ_nonneg M l r v) (frZ_le_one M l r v)).trans_eq (umean_const _ 1)
      · exact (umean_const _ 0).le
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
end
end P512S
