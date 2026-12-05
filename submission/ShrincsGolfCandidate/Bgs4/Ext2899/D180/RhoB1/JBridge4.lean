import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JBridge3

/-!
# RHO-B1 · `J`, part 4: the packed coefficients are the `J` numerators

`w! · CJ d (20 i + w) = (9!)² · ieJSum (v1 + v2 + w) v1 v2 d` for `(v1, v2) = (jv1 i, jv2 i)`, `w ≤ 9`:
the prescaled convolution `Σ_{m ≤ w} (9!/m!)(9!/(w-m)!) X^m Y^(w-m) = (9!)²/w! · (X + Y)^w` (binomial),
the subset sums of the two half-sums, and the identification of the counts with `Ac` / `Rj` of `Sem.lean`.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

/-! ### 1. Binomial identity of the prescaled powers -/

theorem fac_key : ∀ w < 10, ∀ m < w + 1,
    Nat.factorial w * (Nat.factorial 9 / Nat.factorial m) * (Nat.factorial 9 / Nat.factorial (w - m)) =
      Nat.factorial 9 ^ 2 * w.choose m := by decide

theorem binom9 (w : Nat) (hw : w ≤ 9) (X Y : Int) :
    (Nat.factorial w : Int) * ∑ m ∈ Finset.range (w + 1),
      ((Nat.factorial 9 / Nat.factorial m : Nat) : Int) * ((Nat.factorial 9 / Nat.factorial (w - m) : Nat) : Int) *
        X ^ m * Y ^ (w - m) = (Nat.factorial 9 : Int) ^ 2 * (X + Y) ^ w := by
  rw [add_pow, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m hm
  have hk := fac_key w (by omega) m (Finset.mem_range.mp hm)
  have hk' : (Nat.factorial w : Int) * ((Nat.factorial 9 / Nat.factorial m : Nat) : Int) *
      ((Nat.factorial 9 / Nat.factorial (w - m) : Nat) : Int) = (Nat.factorial 9 : Int) ^ 2 * (w.choose m : Int) := by
    exact_mod_cast hk
  calc (Nat.factorial w : Int) * (((Nat.factorial 9 / Nat.factorial m : Nat) : Int) *
        ((Nat.factorial 9 / Nat.factorial (w - m) : Nat) : Int) * X ^ m * Y ^ (w - m))
      = ((Nat.factorial w : Int) * ((Nat.factorial 9 / Nat.factorial m : Nat) : Int) *
          ((Nat.factorial 9 / Nat.factorial (w - m) : Nat) : Int)) * (X ^ m * Y ^ (w - m)) := by ring
    _ = _ := by rw [hk']; ring

/-! ### 2. Signed fields as subset sums -/

theorem neg_one_pow_card (S : Finset (Fin 7)) : ((-1 : Int) ^ S.card) = if Even S.card then 1 else -1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_even_iff_odd.mp h).neg_one_pow

theorem hZ_eq (d r : Nat) (a : Nat → Bool) (D v m : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hm : m < 10) :
    hZ d r a D (10 * v + m) = ∑ S ∈ (Jh d).powerset, if okH r S then
      (-1 : Int) ^ S.card * ((cnt (aS a (digs r) S) : Int) ^ v *
        ((Nat.factorial 9 / Nat.factorial m : Nat) : Int) * ((D + Dsum a (digs r) S (Jh d) : Nat) : Int) ^ m)
    else 0 := by
  have e1 : (10 * v + m) / 10 = v := by omega
  have e2 : (10 * v + m) % 10 = m := by omega
  unfold hZ hP hN
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro S _
  simp only [hcoef, e1, e2, qc, show v ≠ 0 from by omega, if_false]
  by_cases h : okH r S
  · rw [if_pos h, neg_one_pow_card]
    by_cases he : Even S.card
    · rw [if_pos ⟨h, he⟩, if_neg (fun hh => hh.2 he), if_pos he]; push_cast; ring
    · rw [if_neg (fun hh => he hh.2), if_pos ⟨h, he⟩, if_neg he]; push_cast; ring
  · rw [if_neg (fun hh => h hh.1), if_neg (fun hh => h hh.1), if_neg h]; ring

theorem convCoef_le9 (A B : Nat → Int) (w : Nat) (hw : w ≤ 9) :
    convCoef A B w = ∑ m ∈ Finset.range (w + 1), A m * B (w - m) := by
  unfold convCoef
  rw [← Finset.sum_range_add_sum_Ico _ (show w + 1 ≤ 10 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (w + 1) 10)
    (fun x hx => if_neg (by simp only [Finset.mem_Ico] at hx; omega)), add_zero]
  apply Finset.sum_congr rfl; intro m hm
  simp only [Finset.mem_range] at hm
  rw [if_pos ⟨by omega, by omega⟩]

/-! ### 3. Counting identifications -/

theorem cnt_aS2 (t1 t2 : Nat → Nat) (tF : Fin 7 → Nat) (S T : Finset (Fin 7))
    (h1 : ∀ i ∈ S, t1 i.val = tF i) (h2 : ∀ i ∈ T, t2 i.val = tF i) :
    cnt (aS (aS (fun _ => true) t1 S) t2 T) = Ac tF (S ∪ T) := by
  unfold cnt Ac
  rw [← card_keptRanks_filter]
  have hc : ∀ y ∈ keptRanks, ((aS (aS (fun _ => true) t1 S) t2 T) y.val = true ↔
      ∀ i ∈ S ∪ T, (bgsUnrank y i).val < tF i) := by
    intro y _
    simp only [aS, blw, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union]
    constructor
    · rintro ⟨hS, hT⟩ i (hi | hi)
      · rw [← digNat_fin, ← h1 i hi]; exact hS i hi
      · rw [← digNat_fin, ← h2 i hi]; exact hT i hi
    · intro h
      exact ⟨fun i hi => by rw [h1 i hi, digNat_fin]; exact h i (Or.inl hi),
        fun i hi => by rw [h2 i hi, digNat_fin]; exact h i (Or.inr hi)⟩
  rw [Finset.filter_congr hc]

theorem cnt_aS1 (t1 : Nat → Nat) (tF : Fin 7 → Nat) (S : Finset (Fin 7)) (h1 : ∀ i ∈ S, t1 i.val = tF i) :
    cnt (aS (fun _ => true) t1 S) = Ac tF S := by
  have := cnt_aS2 t1 t1 tF S ∅ h1 (by simp)
  rw [Finset.union_empty] at this
  rw [← this]; congr 1; funext y; simp [aS, blw]

theorem Iv0_eq (d : Fin 6) : Iv 0 d.val = lowS d := by
  ext i; simp only [Iv, lowS, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem Jh_eq (d : Fin 6) : Jh d.val = highS d := by
  ext i; simp only [Iv, highS, Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; have := d.isLt; omega

theorem mix_low (d : Fin 6) (r1 r2 : Fin BGS_N) (SL : Finset (Fin 7)) (hSL : SL ⊆ lowS d) :
    ∀ i ∈ SL, emx r1.val r2.val i.val = mixv d r1 r2 i := by
  intro i hi
  have : i.val < d.val := by have := hSL hi; simp only [lowS, Finset.mem_filter] at this; exact this.2
  simp only [emx, mixv, digv, if_pos this, digNat_fin]

theorem mix_low' (d : Fin 6) (r1 r2 : Fin BGS_N) (SL : Finset (Fin 7)) (hSL : SL ⊆ lowS d) :
    ∀ i ∈ SL, emx r1.val r2.val i.val = mixv d r2 r1 i := by
  intro i hi
  have : i.val < d.val := by have := hSL hi; simp only [lowS, Finset.mem_filter] at this; exact this.2
  simp only [emx, mixv, digv, if_pos this, digNat_fin, max_comm]

theorem mix_high (d : Fin 6) (r1 r2 : Fin BGS_N) (S1 : Finset (Fin 7)) (hS1 : S1 ⊆ highS d) :
    ∀ i ∈ S1, digs r1.val i.val = mixv d r1 r2 i := by
  intro i hi
  have : ¬ i.val < d.val := by have := hS1 hi; simp only [highS, Finset.mem_filter] at this; omega
  simp only [digs, mixv, digv, if_neg this, digNat_fin]

theorem filter_union_low (d : Fin 6) (SL S1 : Finset (Fin 7)) (hSL : SL ⊆ lowS d) (j : Fin 7) (hj : d.val < j.val) :
    (SL ∪ S1).filter (fun i => i.val < j.val) = SL ∪ S1.filter (fun i => i.val < j.val) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hi | hi, hlt⟩
    · exact Or.inl hi
    · exact Or.inr ⟨hi, hlt⟩
  · rintro (hi | ⟨hi, hlt⟩)
    · have := hSL hi; simp only [lowS, Finset.mem_filter] at this; exact ⟨Or.inl hi, by omega⟩
    · exact ⟨Or.inr hi, hlt⟩

theorem sdiff_sum' {M : Type} [AddCommMonoid M] (A S : Finset (Fin 7)) (g : Fin 7 → M) :
    ∑ j ∈ A \ S, g j = ∑ j : Fin 7, if j ∈ A ∧ j ∉ S then g j else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_sdiff]

/-- The rest count `Rj` is `D_low + R_1 + R_2`. -/
theorem Rj_eq (d : Fin 6) (r1 r2 : Fin BGS_N) (SL S1 S2 : Finset (Fin 7))
    (hSL : SL ⊆ lowS d) (hS1 : S1 ⊆ highS d) (hS2 : S2 ⊆ highS d) :
    DL d.val r1.val r2.val SL + Dsum (aL r1.val r2.val SL) (digs r1.val) S1 (Jh d.val) +
      Dsum (aL r1.val r2.val SL) (digs r2.val) S2 (Jh d.val) = Rj d (mixv d r1 r2) (mixv d r2 r1) SL S1 S2 := by
  unfold DL Dsum Rj
  rw [Iv0_eq, Jh_eq, sdiff_sum', sdiff_sum', sdiff_sum', sum_fin7, sum_fin7, sum_fin7]
  simp only [Fin.val_last, wt, show ¬ (6 < 6) from by decide, if_false, zero_mul, ite_self, add_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have hj6 : j.val < 6 := j.isLt
  simp only [Fin.val_castSucc, if_pos hj6]
  by_cases h1 : j.val < d.val
  · have hl : Fin.castSucc j ∈ lowS d := by simp [lowS, h1]
    have hh : Fin.castSucc j ∉ highS d := by simp only [highS, Finset.mem_filter, Fin.val_castSucc]; omega
    rw [if_pos h1]
    simp only [hl, hh, true_and, false_and, if_false, add_zero]
    by_cases hL : Fin.castSucc j ∈ SL
    · simp only [hL, not_true_eq_false, if_false, if_true]
    · simp only [hL, not_false_eq_true, if_true, if_false]
      have hsub : SL.filter (fun i => i.val < j.val) ⊆ lowS d := fun i hi => hSL (Finset.mem_filter.mp hi).1
      rw [cnt_aS1 _ _ _ (mix_low d r1 r2 _ hsub)]
  · by_cases h2 : d.val < j.val
    · have hl : Fin.castSucc j ∉ lowS d := by simp only [lowS, Finset.mem_filter, Fin.val_castSucc]; omega
      have hh : Fin.castSucc j ∈ highS d := by simp [highS, h2]
      rw [if_neg h1, if_pos h2]
      simp only [hl, hh, true_and, false_and, if_false, zero_add]
      have hf1 := filter_union_low d SL S1 hSL (Fin.castSucc j) (by simpa using h2)
      have hf2 := filter_union_low d SL S2 hSL (Fin.castSucc j) (by simpa using h2)
      simp only [Fin.val_castSucc] at hf1 hf2
      congr 1
      · by_cases hj1 : Fin.castSucc j ∈ S1
        · simp only [hj1, not_true_eq_false, if_false, if_true]
        · simp only [hj1, not_false_eq_true, if_true, if_false]
          rw [hf1, cnt_aS2 _ _ _ _ _ (mix_low d r1 r2 SL hSL)
            (fun i hi => mix_high d r1 r2 S1 hS1 i (Finset.mem_filter.mp hi).1)]
      · by_cases hj2 : Fin.castSucc j ∈ S2
        · simp only [hj2, not_true_eq_false, if_false, if_true]
        · simp only [hj2, not_false_eq_true, if_true, if_false]
          rw [hf2, cnt_aS2 _ _ _ _ _ (mix_low' d r1 r2 SL hSL)
            (fun i hi => mix_high d r2 r1 S2 hS2 i (Finset.mem_filter.mp hi).1)]
    · have hl : Fin.castSucc j ∉ lowS d := by simp only [lowS, Finset.mem_filter, Fin.val_castSucc]; omega
      have hh : Fin.castSucc j ∉ highS d := by simp only [highS, Finset.mem_filter, Fin.val_castSucc]; omega
      rw [if_neg h1, if_neg h2]
      simp only [hl, hh, false_and, if_false, add_zero]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
