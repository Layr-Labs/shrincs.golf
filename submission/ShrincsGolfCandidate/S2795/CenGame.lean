import ShrincsGolfCandidate.S2795.Security
import ShrincsGolfCandidate.S2795.CenThin
import ShrincsGolfCandidate.S2795.CenLoad
import ShrincsGolfCandidate.S2795.CenPath

/-!
# The digest game by positions (`CenGame.lean`)

`IsKey` in the form of `CenThin`, means over lists against `umean`, and sums over positions against the three classes of the sheet.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-! ### Rational numbers -/

theorem qadd {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem qmul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem qmono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem qzero : ofQ 0 = 0 := by unfold ofQ; simp
theorem qone : ofQ 1 = 1 := by unfold ofQ; simp
theorem qnat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem qsum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 0 ≤ f i) : ofQ (∑ i ∈ s, f i) = ∑ i ∈ s, ofQ (f i) := by
  unfold ofQ; rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg fun i hi => by exact_mod_cast h i hi]
theorem qtop (a : ℚ) : ofQ a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem mC_ofQ {Body : Type} [Fintype Body] [Nonempty Body] (h : Body → ℚ) (h0 : ∀ b, 0 ≤ h b) : mC (fun b => ofQ (h b)) = ofQ (umean Body h) := by
  unfold mC umean
  have hc : (0 : ℚ) < Fintype.card Body := by exact_mod_cast Fintype.card_pos
  rw [div_eq_mul_inv, mul_comm (∑ a, h a), qmul (inv_nonneg.mpr hc.le), qsum _ _ fun b _ => h0 b]
  congr 1
  unfold ofQ
  rw [Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hc), Rat.cast_natCast, ENNReal.ofReal_natCast]

theorem mL_ofQ : ∀ (q : Nat) (h : List Choice → ℚ), (∀ l, 0 ≤ h l) → mL q (fun l => ofQ (h l)) = ofQ (umean (Fin q → Choice) fun H => h (List.ofFn H))
  | 0, h, _ => by
      have : (fun H : Fin 0 → Choice => h (List.ofFn H)) = fun _ => h [] := by funext H; rw [List.ofFn_zero]
      rw [this, umean_const]; rfl
  | q + 1, h, h0 => by
      have e : umean (Fin (q + 1) → Choice) (fun H => h (List.ofFn H)) =
          umean Choice fun b => umean (Fin q → Choice) fun H => h (b :: List.ofFn H) := by
        rw [← umean_equiv (Fin.consEquiv fun _ : Fin (q + 1) => Choice), umean_prod]
        refine umean_congr fun b => umean_congr fun H => ?_
        rw [List.ofFn_succ]; rfl
      rw [e, ← mC_ofQ _ fun b => umean_nonneg fun H => h0 _]
      unfold mL
      congr 1; funext b
      exact mL_ofQ q (fun l => h (b :: l)) fun l => h0 _

/-! ### Choices signed at a position -/

abbrev lst (l : List Choice) : Set Choice := {c | c ∈ l}

theorem lst_ofFn {q : Nat} (H : Fin q → Choice) : lst (List.ofFn H) = Set.range H := by
  ext c; simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]

abbrev chs (p : HTPos) (t : List GoodDigest) : List Choice := at1 GoodDigest.pos GoodDigest.ch p t

theorem histAt_eq (t : List GoodDigest) (p : HTPos) : histAt t p = lst (chs p t) := by
  ext c
  simp only [histAt, Set.mem_ofPred_eq, at1, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · intro h; exact ⟨_, h, rfl, rfl⟩
  · rintro ⟨⟨p', c'⟩, h, rfl, rfl⟩; exact h

/-- Probability of position `p`. -/
noncomputable def rr (S : Finset HTPos) (p : HTPos) : ℝ≥0∞ := if p ∈ S then ENNReal.ofReal ((p.slot : ℝ) / (wgt S : Nat)) else 0

def gdEquiv : GoodDigest ≃ HTPos × Choice := ⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem rr_sum {S : Finset HTPos} (h : 0 < wgt S) : ∑ p, rr S p = 1 := by
  have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
  unfold rr
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, ← Finset.sum_div, ← Nat.cast_sum]
  change ENNReal.ofReal ((wgt S : ℝ) / (wgt S : ℝ)) = 1
  rw [div_self hW.ne', ENNReal.ofReal_one]

/-- **A key in the form of `CenThin`.** -/
theorem law {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (h : 0 < wgt S) :
    Law GoodDigest.pos GoodDigest.ch (rr S) P.dist (sampleList P.dist) where
  one := rr_sum h
  zero g := by simp only [sampleList, expectedValue_pure]
  succ n g := by simp only [sampleList, expectedValue_bind, expectedValue_pure]
  draw F := by
    rw [expectedValue_def, ← gdEquiv.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold mC
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hP.dist h]
    change (if p ∈ S then (p.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0) * F p c = _
    unfold rr
    split_ifs
    · have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
      rw [ENNReal.ofReal_div_of_pos hW, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    · rw [zero_mul, zero_mul]

/-! ### Classes of positions -/

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega
theorem own_sh (p : HTPos) : Sheet.own p.sh = p.U := by
  unfold HTPos.U HTPos.uLog
  have := sh_lt p
  generalize p.sh = k at *
  interval_cases k <;> rfl
theorem slot_sh (p : HTPos) : Sheet.slot p.sh = p.slot := by
  unfold HTPos.slot HTPos.sh shallow lw; split_ifs <;> rfl

theorem sum_layer (a b : Nat) (g : Nat → Nat) : ∑ i : Fin (a + b), g (if a ≤ i.val then 1 else 0) = a * g 0 + b * g 1 := by
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, if_neg (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [Finset.sum_congr rfl fun i _ => by rw [Fin.val_natAdd, if_pos (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Number of positions of each class. -/
theorem card_class : ∀ k < 3, (Finset.univ.filter fun p : HTPos => p.sh = k).card = Sheet.npos k := by
  have h (k : Nat) : (Finset.univ.filter fun p : HTPos => p.sh = k).card = 512 * (896 * (512 * (334 * (if 0 = k then 1 else 0) + 89 * if 1 = k then 1 else 0)) +
      64 * (512 * (334 * (if 1 = k then 1 else 0) + 89 * if 2 = k then 1 else 0))) := by
    rw [Finset.card_filter, ← htPosEquiv.symm.sum_comp, Fintype.sum_prod_type]
    have e : ∀ a : Fin (htN 0), ∑ y : Fin (htN 1) × Fin (htN 2) × Fin (htN 3), (if (htPosEquiv.symm (a, y)).sh = k then 1 else 0) =
        896 * (512 * (334 * (if 0 = k then 1 else 0) + 89 * if 1 = k then 1 else 0)) + 64 * (512 * (334 * (if 1 = k then 1 else 0) + 89 * if 2 = k then 1 else 0)) := fun a => by
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ (sum_layer 896 64 fun s => 512 * (334 * (if s + 0 = k then 1 else 0) + 89 * if s + 1 = k then 1 else 0))
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun c _ => sum_layer 334 89 fun s => if (if 896 ≤ b.val then 1 else 0) + s = k then 1 else 0).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact congrArg (· * _) (show htN 2 = 512 from rfl)
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact congrArg (· * _) (show htN 0 = 512 from rfl)
  intro k hk
  rw [h]
  interval_cases k <;> decide

theorem rr_le {S : Finset HTPos} {y : Nat} (hy : y < 3) (h : Sheet.Y y ≤ wgt S) (p : HTPos) : rr S p ≤ ofQ (Sheet.slot p.sh / Sheet.Y y) := by
  unfold rr
  split_ifs
  · rw [slot_sh]; unfold ofQ
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (Y_facts y hy).1) (by exact_mod_cast h)
  · exact zero_le

/-- **Sum over positions** against the shares `sh y k` of the sheet. -/
theorem sum_class {S : Finset HTPos} {y : Nat} (hy : y < 3) (h : Sheet.Y y ≤ wgt S) (G : Nat → ℝ≥0∞) :
    ∑ p, rr S p * G p.sh ≤ ∑ k ∈ Finset.range 3, ofQ (Sheet.sh y k) * G k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
  refine Finset.sum_le_sum fun k hk => ?_
  have e : ∀ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), rr S p * G p.sh ≤ ofQ (Sheet.slot k / Sheet.Y y) * G k := fun p hp => by
    have : p.sh = k := (Finset.mem_filter.mp hp).2
    rw [← this]; exact mul_le_mul' (rr_le hy h p) le_rfl
  refine (Finset.sum_le_card_nsmul _ _ _ e).trans (le_of_eq ?_)
  rw [card_class k (Finset.mem_range.mp hk), nsmul_eq_mul, ← mul_assoc, ← qnat, ← qmul (by positivity)]
  congr 2; unfold Sheet.sh; push_cast; ring

end ShrincsGolfCandidate.S2795.Cen
