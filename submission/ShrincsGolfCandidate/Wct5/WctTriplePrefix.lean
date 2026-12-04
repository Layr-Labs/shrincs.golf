import ShrincsGolfCandidate.Wct5.WctTripleArithmetic

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

/-! ### 3. Generic `(L, w, V)` Prefix Counts, Constrained Sums, and Inclusion-Exclusion -/

def prefixCount (w : Nat) : (k : Nat) → (Fin k → Fin w) → Nat → Nat
  | 0, _, a => if a = 0 then 1 else 0
  | k + 1, cs, a => convSpec (cs (Fin.last k)).val (prefixCount w k (fun i => cs i.castSucc)) a

theorem card_prefix_eq (w : Nat) : ∀ (k : Nat) (cs : Fin k → Fin w) (a : Nat),
    (Finset.univ.filter fun u : Fin k → Fin w =>
      (∀ i : Fin k, (u i).val < (cs i).val) ∧ ∑ i : Fin k, (u i).val = a).card =
      prefixCount w k cs a := by
  intro k
  induction k with
  | zero =>
    intro cs a
    cases a <;> simp [prefixCount]
  | succ k ih =>
    intro cs a
    simp only [prefixCount, convSpec]
    let lastVal : (Fin (k + 1) → Fin w) → Nat := fun u => (u (Fin.last k)).val
    have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → Fin w =>
        (∀ i : Fin (k + 1), (u i).val < (cs i).val) ∧ ∑ i : Fin (k + 1), (u i).val = a),
        lastVal u ∈ Finset.range (cs (Fin.last k)).val := by
      intro u hu
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hu).2.1 (Fin.last k))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdc : d < (cs (Fin.last k)).val := Finset.mem_range.mp hd
    have hdw : d < w := lt_trans hdc (cs (Fin.last k)).isLt
    by_cases hda : d ≤ a
    · simp only [hda, ↓reduceIte, ← ih (fun i => cs i.castSucc) (a - d)]
      apply Finset.card_bij (fun (u : Fin (k + 1) → Fin w) _ => fun i : Fin k => u i.castSucc)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastVal] at hu ⊢
        rw [Fin.sum_univ_castSucc] at hu
        exact ⟨fun i => hu.1.1 i.castSucc, by omega⟩
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastVal] at hu1 hu2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hu1.2.trans hu2.2.symm)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Fin.snoc v ⟨d, hdw⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, lastVal]
          refine ⟨⟨fun i => Fin.lastCases (by simpa using hdc) (fun j => by simpa using hv.1 j) i,
                  by omega⟩, trivial⟩
        · funext j; simp
    · simp only [hda, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hlast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Fin.sum_univ_castSucc] at hu
      change (u (Fin.last k)).val = d at hlast
      omega

theorem prefixCount_zero_of_exists_zero (w : Nat) : ∀ (k : Nat) (cs : Fin k → Fin w) (a : Nat),
    (∃ i : Fin k, (cs i).val = 0) → prefixCount w k cs a = 0 := by
  intro k
  induction k with
  | zero => intro cs a ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    intro cs a ⟨i, hi⟩
    simp only [prefixCount, convSpec]
    refine Fin.lastCases ?_ (fun j hj => ?_) i hi
    · intro hlast; simp [hlast]
    · apply Finset.sum_eq_zero; intro d _
      by_cases hda : d ≤ a
      · simp only [hda, ↓reduceIte]; exact ih _ _ ⟨j, hj⟩
      · simp [hda]

def wConstrained (L w V k : Nat) (cs : Fin k → Fin w) : Nat :=
  ∑ a ∈ Finset.range (V + 1), prefixCount w k cs a * dpBounded w (L - k) (V - a)

theorem wConstrained_cast {L w V m n : Nat} (h : m = n)
    (cs1 : Fin m → Fin w) (cs2 : Fin n → Fin w)
    (hagree : ∀ x : Fin m, cs1 x = cs2 ⟨x.val, by omega⟩) :
    wConstrained L w V m cs1 = wConstrained L w V n cs2 := by
  subst h
  have hfun : cs1 = cs2 := funext fun x => hagree x
  rw [hfun]

def validWctGen (L w V : Nat) : Finset (Fin L → Fin w) :=
  Finset.univ.filter fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V

theorem mem_validWctGen {L w V : Nat} {u : Fin L → Fin w} :
    u ∈ validWctGen L w V ↔ ∑ i : Fin L, (u i).val = V := by
  simp [validWctGen]

theorem card_constrained (L w V : Nat) (hw : 0 < w) (k : Nat) (hk : k ≤ L) (cs : Fin k → Fin w) :
    (Finset.univ.filter fun u : Fin L → Fin w =>
      (∑ i : Fin L, (u i).val) = V ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val).card =
      wConstrained L w V k cs := by
  unfold wConstrained
  let preSum : (Fin L → Fin w) → Nat := fun u => ∑ i : Fin k, (u ⟨i.val, by omega⟩).val
  have hsplit : ∀ u : Fin L → Fin w,
      (∑ i : Fin L, (u i).val) = preSum u + ∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u
    unfold preSum
    have hL : L = k + (L - k) := by omega
    let g : Nat → Nat := fun i => if h : i < L then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin L, (u i).val) = ∑ i ∈ Finset.range L, g i := by
      have h1 : (∑ i : Fin L, (u i).val) = ∑ i : Fin L, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < L by omega])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (L - k), g (k + j) := by
      have h1 : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < L by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (L - k)]
    rw [hl, hp, hs, ← Finset.sum_range_add, ← hL]
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin L → Fin w =>
      (∑ i : Fin L, (u i).val) = V ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val),
      preSum u ∈ Finset.range (V + 1) := by
    intro u hu
    have hsu := (Finset.mem_filter.mp hu).2.1
    have hsp := hsplit u
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  have haLe : a ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← card_prefix_eq w k cs a, ← card_fin_sum_eq w hw (L - k) (V - a), ← Finset.card_product]
  apply Finset.card_bij (fun u _ =>
      (fun i : Fin k => u ⟨i.val, by omega⟩, fun j : Fin (L - k) => u ⟨k + j.val, by omega⟩))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    have hsp := hsplit u
    exact ⟨⟨hu.1.2, hu.2⟩, by omega⟩
  · intro u1 _ u2 _ heq
    funext i
    by_cases hlt : i.val < k
    · exact congrFun (congrArg Prod.fst heq) ⟨i.val, hlt⟩
    · have hj : i.val - k < L - k := by omega
      have h := congrFun (congrArg Prod.snd heq) ⟨i.val - k, hj⟩
      simpa [show k + (i.val - k) = i.val by omega] using h
  · intro p hp
    rcases p with ⟨u1, u2⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let u : Fin L → Fin w := fun i =>
      if h : i.val < k then u1 ⟨i.val, h⟩ else u2 ⟨i.val - k, by omega⟩
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpre : preSum u = a := by
        unfold preSum
        have heq : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, (u1 i).val :=
          Finset.sum_congr rfl (fun i _ => by simp [u, i.isLt])
        rw [heq]; exact hp.1.2
      have hsuf : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = V - a := by
        have heq : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), (u2 j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hp.2
      have hsp := hsplit u
      refine ⟨⟨by omega, fun i => by simp [u, i.isLt]; exact hp.1.1 i⟩, hpre⟩
    · apply Prod.ext
      · funext i; simp [u, i.isLt]
      · funext j; simp [u, show ¬ (k + j.val < k) by omega]

def ECard (L w V k : Nat) : Nat :=
  ∑ t3 ∈ validWctGen L w V,
    ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card *
    ((validWctGen L w V).filter fun t2 => ∀ i : Fin L, i.val < k → (t2 i).val < (t3 i).val).card

theorem ECard_L_eq_zero (L w V : Nat) (hL : 0 < L) : ECard L w V L = 0 := by
  unfold ECard
  apply Finset.sum_eq_zero; intro t3 ht3
  have h3 : ∑ i : Fin L, (t3 i).val = V := mem_validWctGen.mp ht3
  have hempty : ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < L → (t1 i).val < (t3 i).val).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t1 ht1 hlt
    have h1 : ∑ i : Fin L, (t1 i).val = V := mem_validWctGen.mp ht1
    have hsumLt : ∑ i : Fin L, (t1 i).val < ∑ i : Fin L, (t3 i).val :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i i.isLt)) ⟨⟨0, hL⟩, Finset.mem_univ _, hlt ⟨0, hL⟩ hL⟩
    omega
  rw [hempty, zero_mul]

theorem ECard_eq_sum_prefix (L w V : Nat) (hw : 0 < w) (k : Nat) (hk : k ≤ L) :
    ECard L w V k = ∑ cs : Fin k → Fin w,
      (if ∑ i : Fin k, (cs i).val ≤ V then
        dpBounded w (L - k) (V - ∑ i : Fin k, (cs i).val) *
          wConstrained L w V k cs * wConstrained L w V k cs
       else 0) := by
  unfold ECard
  let getPre : (Fin L → Fin w) → (Fin k → Fin w) := fun t3 i => t3 ⟨i.val, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := getPre) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro cs _
  have htermEq : ∀ t3 ∈ (validWctGen L w V).filter (fun u => getPre u = cs),
      ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card =
        wConstrained L w V k cs := by
    intro t3 ht3
    have hpre : ∀ i : Fin k, t3 ⟨i.val, by omega⟩ = cs i := fun i => congrFun (Finset.mem_filter.mp ht3).2 i
    rw [← card_constrained L w V hw k hk cs]
    congr 1; ext t1
    simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i => by rw [← hpre i]; exact hlt ⟨i.val, by omega⟩ i.isLt⟩
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i hi => by have := hlt ⟨i.val, hi⟩; rw [← hpre ⟨i.val, hi⟩] at this; exact this⟩
  have hsumConst : (∑ t3 ∈ (validWctGen L w V).filter (fun u => getPre u = cs),
      ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card *
      ((validWctGen L w V).filter fun t2 => ∀ i : Fin L, i.val < k → (t2 i).val < (t3 i).val).card) =
      ((validWctGen L w V).filter (fun u => getPre u = cs)).card * (wConstrained L w V k cs * wConstrained L w V k cs) := by
    have hcongr : ∀ t3 ∈ (validWctGen L w V).filter (fun u => getPre u = cs),
        ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < k → (t1 i).val < (t3 i).val).card *
        ((validWctGen L w V).filter fun t2 => ∀ i : Fin L, i.val < k → (t2 i).val < (t3 i).val).card =
        wConstrained L w V k cs * wConstrained L w V k cs := fun t3 ht3 => by rw [htermEq t3 ht3]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [hsumConst, ← mul_assoc]
  have hsplit3 : ∀ u : Fin L → Fin w, (∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i) →
      (∑ i : Fin L, (u i).val) = (∑ i : Fin k, (cs i).val) + ∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u hu
    let g : Nat → Nat := fun i => if h : i < L then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin L, (u i).val) = ∑ i ∈ Finset.range L, g i := by
      have h1 : (∑ i : Fin L, (u i).val) = ∑ i : Fin L, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (cs i).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (cs i).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < L by omega, hu i])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (L - k), g (k + j) := by
      have h1 : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < L by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (L - k)]
    have hL : L = k + (L - k) := by omega
    rw [hl, hp, hs, ← Finset.sum_range_add, ← hL]
  by_cases hsum : ∑ i : Fin k, (cs i).val ≤ V
  · rw [if_pos hsum]
    congr 2
    rw [← card_fin_sum_eq w hw (L - k) (V - ∑ i : Fin k, (cs i).val)]
    apply Finset.card_bij (fun u _ => fun j : Fin (L - k) => u ⟨k + j.val, by omega⟩)
    · intro u hu
      simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu ⊢
      have hsp := hsplit3 u (fun i => congrFun hu.2 i)
      omega
    · intro u1 hu1 u2 hu2 heq
      simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu1 hu2
      funext i
      by_cases hlt : i.val < k
      · exact (congrFun hu1.2 ⟨i.val, hlt⟩).trans (congrFun hu2.2 ⟨i.val, hlt⟩).symm
      · have h := congrFun heq ⟨i.val - k, by omega⟩
        simpa [show k + (i.val - k) = i.val by omega] using h
    · intro suf hsuf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsuf
      let u : Fin L → Fin w := fun i => if h : i.val < k then cs ⟨i.val, h⟩ else suf ⟨i.val - k, by omega⟩
      have hpre : ∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i := fun i => by simp [u, i.isLt]
      refine ⟨u, ?_, by funext j; simp [u, show ¬ (k + j.val < k) by omega]⟩
      simp only [validWctGen, Finset.mem_filter, Finset.mem_univ, true_and, getPre]
      refine ⟨?_, funext hpre⟩
      rw [hsplit3 u hpre]
      have hs : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = V - ∑ i : Fin k, (cs i).val := by
        have heq : (∑ j : Fin (L - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (L - k), (suf j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hsuf
      omega
  · rw [if_neg hsum]
    have hempty : ((validWctGen L w V).filter (fun u => getPre u = cs)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hpre
      have h3 := mem_validWctGen.mp hu
      have hsp := hsplit3 u (fun i => congrFun hpre i)
      omega
    rw [hempty, zero_mul, zero_mul]

end ShrincsGolfCandidate.Wct5.WctTriples
