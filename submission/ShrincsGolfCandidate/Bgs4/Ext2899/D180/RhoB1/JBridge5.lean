import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JBridge4

/-!
# RHO-B1 · `J`, part 5: `w! · CJ d (20 i + w) = (9!)² · ieJSum (v1 + v2 + w) v1 v2 d`
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

theorem jv_pos (i : Nat) (hi : i < 6) : 1 ≤ jv1 i ∧ jv1 i ≤ 3 ∧ 1 ≤ jv2 i ∧ jv2 i ≤ 3 := by
  interval_cases i <;> decide

theorem Ac_zero_low (d : Fin 6) (r1 r2 : Fin BGS_N) (SL T : Finset (Fin 7)) (hSL : SL ⊆ lowS d)
    (h : ¬ okL r1.val r2.val SL) (t : Fin 7 → Nat) (ht : ∀ i ∈ SL, emx r1.val r2.val i.val = t i) :
    Ac t (SL ∪ T) = 0 := by
  simp only [okL, not_forall, not_le, Nat.lt_one_iff] at h
  obtain ⟨i, hi, h0⟩ := h
  unfold Ac; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy; have := hy i (Finset.mem_union_left _ hi); rw [← ht i hi, h0] at this; omega

theorem Ac_zero_high (r : Fin BGS_N) (S T : Finset (Fin 7)) (h : ¬ okH r.val S) (t : Fin 7 → Nat)
    (ht : ∀ i ∈ S, digs r.val i.val = t i) : Ac t (T ∪ S) = 0 := by
  simp only [okH, not_forall, not_le, Nat.lt_one_iff] at h
  obtain ⟨i, hi, h0⟩ := h
  unfold Ac; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy; have := hy i (Finset.mem_union_right _ hi); rw [← ht i hi, h0] at this; omega

/-- One low subset `SL` (with `max ≥ 1` on `SL`). -/
theorem inner_eq (d : Fin 6) (r1 r2 : Fin BGS_N) (SL : Finset (Fin 7)) (hSL : SL ⊆ lowS d)
    (i : Nat) (hi : i < 6) (w : Nat) (hw : w ≤ 9) :
    (Nat.factorial w : Int) *
      convCoef (fun m => hZ d.val r1.val (aL r1.val r2.val SL) (DL d.val r1.val r2.val SL) (10 * jv1 i + m))
               (fun m => hZ d.val r2.val (aL r1.val r2.val SL) 0 (10 * jv2 i + m)) w =
      (Nat.factorial 9 : Int) ^ 2 * ∑ S1 ∈ (highS d).powerset, ∑ S2 ∈ (highS d).powerset,
        (-1 : Int) ^ (S1.card + S2.card) * (Ac (mixv d r1 r2) (SL ∪ S1) : Int) ^ jv1 i *
          (Ac (mixv d r2 r1) (SL ∪ S2) : Int) ^ jv2 i * (Rj d (mixv d r1 r2) (mixv d r2 r1) SL S1 S2 : Int) ^ w := by
  obtain ⟨h1a, h1b, h2a, h2b⟩ := jv_pos i hi
  rw [convCoef_le9 _ _ w hw]
  rw [Finset.sum_congr rfl (fun m hm => by
    rw [hZ_eq d.val r1.val _ _ (jv1 i) m h1a (by omega) (by simp only [Finset.mem_range] at hm; omega),
        hZ_eq d.val r2.val _ _ (jv2 i) (w - m) h2a (by omega) (by omega)])]
  simp only [Finset.sum_mul_sum, Jh_eq]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S1 hS1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S2 hS2
  rw [Finset.mem_powerset] at hS1 hS2
  have hA1 : cnt (aS (aL r1.val r2.val SL) (digs r1.val) S1) = Ac (mixv d r1 r2) (SL ∪ S1) :=
    cnt_aS2 _ _ _ _ _ (mix_low d r1 r2 SL hSL) (mix_high d r1 r2 S1 hS1)
  have hA2 : cnt (aS (aL r1.val r2.val SL) (digs r2.val) S2) = Ac (mixv d r2 r1) (SL ∪ S2) :=
    cnt_aS2 _ _ _ _ _ (mix_low' d r1 r2 SL hSL) (mix_high d r2 r1 S2 hS2)
  have hR := Rj_eq d r1 r2 SL S1 S2 hSL hS1 hS2
  by_cases k1 : okH r1.val S1
  · by_cases k2 : okH r2.val S2
    · simp only [if_pos k1, if_pos k2]
      rw [Jh_eq] at hR
      rw [hA1, hA2, ← hR, Nat.zero_add]
      simp only [Nat.cast_add]
      generalize ((Ac (mixv d r1 r2) (SL ∪ S1) : Nat) : Int) = A
      generalize ((Ac (mixv d r2 r1) (SL ∪ S2) : Nat) : Int) = B
      generalize ((DL d.val r1.val r2.val SL : Nat) : Int) = X1
      generalize ((Dsum (aL r1.val r2.val SL) (digs r1.val) S1 (highS d) : Nat) : Int) = X2
      generalize ((Dsum (aL r1.val r2.val SL) (digs r2.val) S2 (highS d) : Nat) : Int) = Y0
      have hb := binom9 w hw (X1 + X2) Y0
      calc _ = ((-1 : Int) ^ (S1.card + S2.card) * A ^ jv1 i * B ^ jv2 i) *
            ((Nat.factorial w : Int) * ∑ m ∈ Finset.range (w + 1),
              ((Nat.factorial 9 / Nat.factorial m : Nat) : Int) *
                ((Nat.factorial 9 / Nat.factorial (w - m) : Nat) : Int) * (X1 + X2) ^ m * Y0 ^ (w - m)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            rw [pow_add]; ring
        _ = _ := by rw [hb]; ring
    · simp only [if_pos k1, if_neg k2, zero_mul, mul_zero, Finset.sum_const_zero]
      rw [Ac_zero_high r2 S2 (SL) k2 (mixv d r2 r1) (mix_high d r2 r1 S2 hS2), Nat.cast_zero,
        zero_pow (show jv2 i ≠ 0 by omega)]
      simp only [zero_mul, mul_zero]
  · simp only [if_neg k1, zero_mul, mul_zero, Finset.sum_const_zero]
    rw [Ac_zero_high r1 S1 (SL) k1 (mixv d r1 r2) (mix_high d r1 r2 S1 hS1), Nat.cast_zero,
      zero_pow (show jv1 i ≠ 0 by omega)]
    simp only [zero_mul, mul_zero]

theorem CJ_eq_ieJSum (d : Fin 6) (i : Nat) (hi : i < 6) (w : Nat) (hw : w ≤ 9) :
    (Nat.factorial w : Int) * CJ d.val (20 * i + w) =
      (Nat.factorial 9 : Int) ^ 2 * ieJSum (jv1 i + jv2 i + w) (jv1 i) (jv2 i) d := by
  obtain ⟨h1a, h1b, h2a, h2b⟩ := jv_pos i hi
  have e1 : (20 * i + w) / 20 = i := by omega
  have e2 : (20 * i + w) % 20 = w := by omega
  have en : jv1 i + jv2 i + w - jv1 i - jv2 i = w := by omega
  unfold CJ ieJSum
  rw [e1, e2, en, Iv0_eq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r1 _
  apply Finset.sum_congr rfl; intro r2 _
  apply Finset.sum_congr rfl; intro SL hSL
  rw [Finset.mem_powerset] at hSL
  by_cases hok : okL r1.val r2.val SL
  · rw [if_pos hok, mul_left_comm, inner_eq d r1 r2 SL hSL i hi w hw, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S1 _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S2 _
    rw [pow_add, pow_add]; ring
  · rw [if_neg hok, mul_zero]
    symm
    apply Finset.sum_eq_zero; intro S1 _
    apply Finset.sum_eq_zero; intro S2 _
    rw [Ac_zero_low d r1 r2 SL S1 hSL hok (mixv d r1 r2) (mix_low d r1 r2 SL hSL), Nat.cast_zero,
      zero_pow (show jv1 i ≠ 0 by omega)]
    ring

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
