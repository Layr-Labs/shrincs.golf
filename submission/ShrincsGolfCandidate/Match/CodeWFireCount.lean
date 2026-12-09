import ShrincsGolfCandidate.Match.CodeWFireAct
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! # Firewall: counting signature lists (`CodeWFireCount.lean`, copy of `S2795/FireCount.lean`)

`cnt P` is the number of lists of `q` signatures with property `P`. A property that needs signatures with special owners is rare:
shift those owners (`shift_le`), and sum over the choices of the signatures (`classes_le`, `slots_le`). -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical
set_option linter.constructorNameAsVariable false

noncomputable def cnt {q : Nat} (P : (Fin q → Choice) → Prop) : ℚ := ((univ.filter P).card : ℚ)

theorem cnt_nonneg {q : Nat} (P : (Fin q → Choice) → Prop) : 0 ≤ cnt P := Nat.cast_nonneg _
theorem cnt_mono {q : Nat} {P P' : (Fin q → Choice) → Prop} (h : ∀ H, P H → P' H) : cnt P ≤ cnt P' := by
  unfold cnt; exact_mod_cast card_le_card fun H hH => by simpa using h H (by simpa using hH)
theorem cnt_or {q : Nat} {P P1 P2 : (Fin q → Choice) → Prop} (h : ∀ H, P H → P1 H ∨ P2 H) : cnt P ≤ cnt P1 + cnt P2 := by
  unfold cnt
  have : univ.filter P ⊆ univ.filter P1 ∪ univ.filter P2 := fun H hH => by
    simpa only [mem_union, mem_filter, mem_univ, true_and] using h H (by simpa using hH)
  exact_mod_cast (card_le_card this).trans (card_union_le _ _)

theorem mem_cnt {q : Nat} {P : (Fin q → Choice) → Prop} {H} : H ∈ univ.filter P ↔ P H := by rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
theorem cnt_zero {q : Nat} {P : (Fin q → Choice) → Prop} (h : ∀ H, ¬ P H) : cnt P = 0 := by
  unfold cnt; rw [Nat.cast_eq_zero, card_eq_zero]; exact eq_empty_of_forall_notMem fun H hH => h H (mem_cnt.mp hH)
theorem cnt_union {q : Nat} {T : Type*} (Ω : Finset T) {P : (Fin q → Choice) → Prop} (Q : T → (Fin q → Choice) → Prop)
    (h : ∀ H, P H → ∃ x ∈ Ω, Q x H) : cnt P ≤ ∑ x ∈ Ω, cnt (Q x) := by
  have : univ.filter P ⊆ Ω.biUnion fun x => univ.filter (Q x) := fun H hH => by
    obtain ⟨x, hx, hq⟩ := h H (mem_cnt.mp hH)
    exact mem_biUnion.mpr ⟨x, hx, mem_cnt.mpr hq⟩
  unfold cnt
  exact_mod_cast (card_le_card this).trans card_biUnion_le
theorem cnt_and {q : Nat} (P Q : (Fin q → Choice) → Prop) : cnt (fun H => P H ∧ Q H) = ∑ H ∈ univ.filter P, if Q H then 1 else 0 := by
  unfold cnt
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext H; rw [mem_cnt, mem_filter, mem_cnt]

/-- Shifting: `n i` shifts of signature `i` keep `P` as `P'`, and the shift can be read off the result. -/
theorem shift_le {q : Nat} (n : Fin q → Nat) (M : Fin q → Nat → Choice) (P P' : (Fin q → Choice) → Prop)
    (h1 : ∀ H, P H → ∀ e : Fin q → Nat, (∀ i, e i < n i) → P' fun i => act (M i (e i)) (H i))
    (h2 : ∀ H H', P H → P H' → ∀ i a b, a < n i → b < n i → act (M i a) (H i) = act (M i b) (H' i) → a = b) :
    cnt P * ∏ i, (n i : ℚ) ≤ cnt P' := by
  have : (univ.filter P).card * (Fintype.piFinset fun i => range (n i)).card ≤ (univ.filter P').card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun x i => act (M i (x.2 i)) (x.1 i)) ?_ ?_
    · rintro ⟨H, e⟩ h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at h ⊢
      exact h1 H h.1 e h.2
    · rintro ⟨H, e⟩ h ⟨H', e'⟩ h' heq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at h h'
      have he : e = e' := funext fun i => h2 H H' h.1 h'.1 i _ _ (h.2 i) (h'.2 i) (congrFun heq i)
      subst he
      exact Prod.ext (funext fun i => act_inj _ (congrFun heq i)) rfl
  rw [Fintype.card_piFinset] at this
  simp only [card_range] at this
  unfold cnt; exact_mod_cast this

theorem mk_zero (R : Nat) (c : Choice) : act (mk R 0) c = c := by
  have h0 : (mk R 0).u = 0 := by simp [mk]
  have h1 : ∀ r, (mk R 0).lf r = 0 := fun r => by simp [mk]
  cases c with
  | mk u l w =>
    have e1 : fx (n := 6) (0 : Fin 64) u = u := Fin.ext (Nat.zero_xor _)
    have e2 : (fun r => fx ((mk R 0).lf r) (l r)) = l := funext fun r => by rw [h1]; exact Fin.ext (Nat.zero_xor _)
    simp only [act, h0, e2]
    exact congrArg (fun x => Choice.mk x l w) e1

/-- Price of class `y` with `n` signatures: one signature of the direct kind, or five of the indirect kind. -/
def price (fd fi : Bool) (nd ni n : Nat) : ℚ := (if fd then (n : ℚ) / nd else 0) + if fi then (n.choose 5 : ℚ) / ni ^ 5 else 0

/-- Every class `lab y` has a signature with `A y`, or five with `I y`. -/
theorem classes_le {q k : Nat} (R nd ni : Nat) (hnd : 0 < nd) (hni : 0 < ni) (lab : Fin k → Nat) (hlab : Function.Injective lab) (cl : Choice → Nat)
    (fd fi : Fin k → Bool) (A I : Fin k → Choice → Prop) (P P' : (Fin q → Choice) → Prop) (b : ℚ)
    (hP : ∀ H, P H → ∀ y, (fd y = true ∧ ∃ i, cl (H i) = lab y ∧ A y (H i)) ∨
      (fi y = true ∧ 5 ≤ (univ.filter fun i => cl (H i) = lab y ∧ I y (H i)).card))
    (hcl : ∀ y c e, (A y c ∧ e < nd ∨ I y c ∧ e < ni) → cl (act (mk R e) c) = cl c)
    (hA : ∀ y c c' e e', A y c → A y c' → e < nd → e' < nd → act (mk R e) c = act (mk R e') c' → e = e')
    (hI : ∀ y c c' e e', I y c → I y c' → e < ni → e' < ni → act (mk R e) c = act (mk R e') c' → e = e')
    (hk : ∀ H, P H → ∀ e : Fin q → Nat, (∀ i, e i = 0 ∨ ∃ y, cl (H i) = lab y ∧ (A y (H i) ∧ e i < nd ∨ I y (H i) ∧ e i < ni)) →
      P' fun i => act (mk R (e i)) (H i))
    (hb : ∀ n : Fin k → Nat, ∑ y, n y ≤ q → ∏ y, price (fd y) (fi y) nd ni (n y) ≤ b) :
    cnt P ≤ b * cnt P' := by
  -- weight of a chosen set
  let w (y : Fin k) (T : Finset (Fin q)) : ℚ := if T.card = 1 then (if fd y then 1 / (nd : ℚ) else 0) else if T.card = 5 then (if fi y then 1 / (ni : ℚ) ^ 5 else 0) else 0
  let C (y : Fin k) (H : Fin q → Choice) : Finset (Fin q) := univ.filter fun i => cl (H i) = lab y
  let good (y : Fin k) (T : Finset (Fin q)) (H : Fin q → Choice) : Prop :=
    (T.card = 1 ∧ fd y = true ∧ ∀ i ∈ T, A y (H i)) ∨ (T.card = 5 ∧ fi y = true ∧ ∀ i ∈ T, I y (H i))
  have hw : ∀ y T, 0 ≤ w y T := fun y T => by simp only [w]; split_ifs <;> positivity
  -- one choice of sets
  have one : ∀ T : Fin k → Finset (Fin q), cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) ≤
      (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) := by
    intro T
    by_cases he : ∃ H, P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H
    swap
    · have : cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) = 0 := cnt_zero fun H h => he ⟨H, h⟩
      rw [this]; exact mul_nonneg (prod_nonneg fun y _ => hw _ _) (cnt_nonneg _)
    obtain ⟨H0, -, h0⟩ := he
    have hdis : ∀ y y' i, i ∈ T y → i ∈ T y' → y = y' := fun y y' i h h' => hlab (by
      have a := (h0 y).1 h; have b := (h0 y').1 h'
      simp only [C, mem_filter, mem_univ, true_and] at a b; rw [← a, ← b])
    let n (i : Fin q) : Nat := if h : ∃ y, i ∈ T y then (if (T h.choose).card = 1 then nd else ni) else 1
    have nin : ∀ y i, i ∈ T y → n i = if (T y).card = 1 then nd else ni := fun y i h => by
      have h' : ∃ y, i ∈ T y := ⟨y, h⟩
      simp only [n, dif_pos h', hdis _ _ i h'.choose_spec h]
    have nout : ∀ i, (¬ ∃ y, i ∈ T y) → n i = 1 := fun i h => by simp only [n, dif_neg h]
    have hprod : (∏ y, w y (T y)) * ∏ i, (n i : ℚ) = 1 := by
      have h1 : ∏ i, (n i : ℚ) = ∏ y, ∏ i ∈ T y, (n i : ℚ) := by
        rw [← prod_biUnion fun y _ y' _ hy => disjoint_left.mpr fun i h h' => hy (hdis y y' i h h')]
        refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
        rw [nout i (fun ⟨y, hy⟩ => hi (mem_biUnion.mpr ⟨y, mem_univ _, hy⟩)), Nat.cast_one]
      rw [h1, ← prod_mul_distrib]
      refine prod_eq_one fun y _ => ?_
      rw [prod_congr rfl fun i hi => by rw [nin y i hi], prod_const]
      have a1 : (nd : ℚ) ≠ 0 := by positivity
      have a2 : (ni : ℚ) ≠ 0 := by positivity
      rcases (h0 y).2 with ⟨h, h', -⟩ | ⟨h, h', -⟩
      · simp [w, h, h', a1]
      · simp [w, h, h', a2]
    have key := shift_le n (fun _ => mk R) (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) (fun H => P' H ∧ ∀ y, T y ⊆ C y H) ?_ ?_
    · calc _ = (∏ y, w y (T y)) * (cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) * ∏ i, (n i : ℚ)) := by
            rw [mul_comm (cnt _), ← mul_assoc, hprod, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left key (prod_nonneg fun y _ => hw _ _)
    · intro H ⟨hH, hT⟩ e he
      have hy : ∀ y, ∀ i ∈ T y, cl (H i) = lab y ∧ (A y (H i) ∧ e i < nd ∨ I y (H i) ∧ e i < ni) := fun y i hi => by
        refine ⟨by simpa [C] using (hT y).1 hi, ?_⟩
        have hn := he i; rw [nin y i hi] at hn
        rcases (hT y).2 with ⟨h, -, h'⟩ | ⟨h, -, h'⟩
        · rw [if_pos h] at hn; exact .inl ⟨h' i hi, hn⟩
        · rw [if_neg (by omega)] at hn; exact .inr ⟨h' i hi, hn⟩
      refine ⟨hk H hH e fun i => ?_, fun y i hi => ?_⟩
      · by_cases hi : ∃ y, i ∈ T y
        · obtain ⟨y, hi⟩ := hi; exact .inr ⟨y, hy y i hi⟩
        · have := he i; rw [nout i hi] at this; exact .inl (by omega)
      · simp only [C, mem_filter, mem_univ, true_and]
        rw [hcl y _ _ (hy y i hi).2]; exact (hy y i hi).1
    · intro H H' ⟨_, hT⟩ ⟨_, hT'⟩ i a b ha hb' heq
      by_cases hi : ∃ y, i ∈ T y
      · obtain ⟨y, hi⟩ := hi
        rw [nin y i hi] at ha hb'
        rcases (hT y).2 with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> rcases (hT' y).2 with ⟨g, -, g'⟩ | ⟨g, -, g'⟩
        · rw [if_pos h] at ha hb'; exact hA y _ _ _ _ (h' i hi) (g' i hi) ha hb' heq
        · omega
        · omega
        · rw [if_neg (by omega)] at ha hb'; exact hI y _ _ _ _ (h' i hi) (g' i hi) ha hb' heq
      · rw [nout i hi] at ha hb'; omega
  -- sum over all choices
  let Ω : Finset (Fin k → Finset (Fin q)) := Fintype.piFinset fun _ => univ
  have cover : cnt P ≤ ∑ T ∈ Ω, cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) := by
      refine cnt_union Ω (fun T H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) fun H hH => ?_
      have : ∀ y, ∃ T : Finset (Fin q), T ⊆ C y H ∧ good y T H := fun y => by
        rcases hP H hH y with ⟨h, i, h1, h2⟩ | ⟨h, h1⟩
        · exact ⟨{i}, by simpa [C] using h1, .inl ⟨card_singleton _, h, by simpa using h2⟩⟩
        · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h1
          refine ⟨T, fun i hi => ?_, .inr ⟨hc, h, fun i hi => ?_⟩⟩
          · have := hT hi; simp only [mem_filter, mem_univ, true_and] at this; simpa [C] using this.1
          · have := hT hi; simp only [mem_filter, mem_univ, true_and] at this; exact this.2
      choose T hT using this
      exact ⟨T, by simp [Ω], hH, hT⟩
  have swap : ∑ T ∈ Ω, (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) =
      ∑ H ∈ univ.filter P', ∏ y, ∑ T : Finset (Fin q), (if T ⊆ C y H then w y T else 0) := by
    have h1 : ∀ T : Fin k → Finset (Fin q), (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) =
        ∑ H ∈ univ.filter P', ∏ y, (if T y ⊆ C y H then w y (T y) else 0) := fun T => by
      rw [cnt_and, mul_sum]
      refine sum_congr rfl fun H _ => ?_
      split_ifs with h
      · rw [mul_one]; exact prod_congr rfl fun y _ => (if_pos (h y)).symm
      · rw [mul_zero]
        push Not at h; obtain ⟨y, hy⟩ := h
        exact (prod_eq_zero (mem_univ y) (if_neg hy)).symm
    rw [sum_congr rfl fun T _ => h1 T, sum_comm]
    exact sum_congr rfl fun H _ => sum_prod_piFinset univ fun y T => if T ⊆ C y H then w y T else 0
  have inner : ∀ y H, ∑ T : Finset (Fin q), (if T ⊆ C y H then w y T else 0) = price (fd y) (fi y) nd ni (C y H).card := fun y H => by
    have h1 : ∀ T : Finset (Fin q), (if T ⊆ C y H then w y T else 0) =
        (if T ∈ powersetCard 1 (C y H) then (if fd y then 1 / (nd : ℚ) else 0) else 0) +
        (if T ∈ powersetCard 5 (C y H) then (if fi y then 1 / (ni : ℚ) ^ 5 else 0) else 0) := fun T => by
      simp only [mem_powersetCard, w]
      by_cases h : T ⊆ C y H
      · by_cases h1 : T.card = 1
        · simp [h, h1]
        · simp [h, h1]
      · simp [h]
    have h2 : ∀ (j : Nat) (x : ℚ), ∑ T : Finset (Fin q), (if T ∈ powersetCard j (C y H) then x else 0) = (C y H).card.choose j * x := fun j x => by
      rw [sum_ite_mem, univ_inter, sum_const, card_powersetCard, nsmul_eq_mul]
    rw [sum_congr rfl fun T _ => h1 T, sum_add_distrib, h2, h2, Nat.choose_one_right]
    unfold price
    congr 1 <;> split_ifs <;> simp [div_eq_mul_inv]
  calc cnt P ≤ _ := cover
    _ ≤ ∑ T ∈ Ω, (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) := sum_le_sum fun T _ => one T
    _ = _ := swap
    _ ≤ ∑ H ∈ univ.filter P', b := sum_le_sum fun H _ => by
        rw [prod_congr rfl fun y _ => inner y H]
        refine hb _ ?_
        rw [← card_biUnion fun y _ y' _ hy => disjoint_left.mpr fun i h h' => hy (hlab (by
          simp only [C, mem_filter, mem_univ, true_and] at h h'; rw [← h, ← h']))]
        exact (card_le_univ _).trans (by simp)
    _ = b * cnt P' := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- For each `y` some signature has `E y`; different `y` need different signatures. -/
theorem slots_le {q k : Nat} (N : Fin k → Nat) (μ : Fin k → Nat → Choice) (E : Fin k → Choice → Prop) (P P' : (Fin q → Choice) → Prop)
    (hP : ∀ H, P H → ∀ y, ∃ i, E y (H i)) (hdis : ∀ y y' c, E y c → E y' c → y = y')
    (hu : ∀ y c c' e e', E y c → E y c' → e < N y → e' < N y → act (μ y e) c = act (μ y e') c' → e = e')
    (hk : ∀ H, P H → ∀ G : Fin q → Choice, (∀ i, G i = H i ∨ ∃ y e, E y (H i) ∧ e < N y ∧ G i = act (μ y e) (H i)) → P' G) :
    cnt P * ∏ y, (N y : ℚ) ≤ q.descFactorial k * cnt P' := by
  have one : ∀ s : Fin k ↪ Fin q, cnt (fun H => P H ∧ ∀ y, E y (H (s y))) * ∏ y, (N y : ℚ) ≤ cnt P' := fun s => by
    let n (i : Fin q) : Nat := if h : ∃ y, s y = i then N h.choose else 1
    let M (i : Fin q) (e : Nat) : Choice := if h : ∃ y, s y = i then μ h.choose e else mk 1 0
    have nin : ∀ y, n (s y) = N y := fun y => by
      have h : ∃ y', s y' = s y := ⟨y, rfl⟩
      simp only [n, dif_pos h, s.injective h.choose_spec]
    have Min : ∀ y e, M (s y) e = μ y e := fun y e => by
      have h : ∃ y', s y' = s y := ⟨y, rfl⟩
      simp only [M, dif_pos h, s.injective h.choose_spec]
    have nout : ∀ i, (¬ ∃ y, s y = i) → n i = 1 := fun i h => by simp only [n, dif_neg h]
    have Mout : ∀ i e, (¬ ∃ y, s y = i) → M i e = mk 1 0 := fun i e h => by simp only [M, dif_neg h]
    have hp : ∏ i, (n i : ℚ) = ∏ y, (N y : ℚ) := by
      rw [← prod_subset (subset_univ (univ.map s)) fun i _ hi => by
        rw [nout i (fun ⟨y, hy⟩ => hi (mem_map.mpr ⟨y, mem_univ _, hy⟩)), Nat.cast_one], prod_map]
      exact prod_congr rfl fun y _ => by rw [nin]
    rw [← hp]
    refine shift_le n M _ _ ?_ ?_
    · rintro H ⟨hH, hE⟩ e he
      refine hk H hH _ fun i => ?_
      by_cases hi : ∃ y, s y = i
      · obtain ⟨y, rfl⟩ := hi
        have := he (s y); rw [nin] at this
        exact .inr ⟨y, e (s y), hE y, this, by rw [Min]⟩
      · exact .inl (by rw [Mout i _ hi, mk_zero])
    · rintro H H' ⟨_, hE⟩ ⟨_, hE'⟩ i a b ha hb heq
      by_cases hi : ∃ y, s y = i
      · obtain ⟨y, rfl⟩ := hi
        rw [nin] at ha hb; rw [Min, Min] at heq
        exact hu y _ _ _ _ (hE y) (hE' y) ha hb heq
      · rw [nout i hi] at ha hb; omega
  obtain ⟨Ω, hΩ, hc⟩ : ∃ Ω : Finset (Fin k ↪ Fin q), (∀ s, s ∈ Ω) ∧ (Ω.card : ℚ) = (q.descFactorial k : ℚ) := by
    refine ⟨univ, fun s => mem_univ s, ?_⟩
    have : (univ : Finset (Fin k ↪ Fin q)).card = q.descFactorial k := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact congrArg _ this
  have cover : cnt P ≤ ∑ s ∈ Ω, cnt (fun H => P H ∧ ∀ y, E y (H (s y))) := by
    refine cnt_union Ω (fun (s : Fin k ↪ Fin q) H => P H ∧ ∀ y, E y (H (s y))) fun H hH => ?_
    choose f hf using hP H hH
    exact ⟨⟨f, fun y y' h => hdis y y' _ (hf y) (by rw [h]; exact hf y')⟩, hΩ _, hH, hf⟩
  have hN : 0 ≤ ∏ y, (N y : ℚ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  generalize ∏ y, (N y : ℚ) = Np at one hN ⊢
  generalize q.descFactorial k = dq at hc ⊢
  calc cnt P * Np ≤ (∑ s ∈ Ω, cnt (fun H => P H ∧ ∀ y, E y (H (s y)))) * Np :=
        mul_le_mul_of_nonneg_right cover hN
    _ ≤ ∑ _s ∈ Ω, cnt P' := by rw [sum_mul]; exact sum_le_sum fun s _ => one s
    _ = dq * cnt P' := by rw [sum_const, nsmul_eq_mul, hc]

/-- Share of the lists with property `P`. -/
noncomputable def pb {q : Nat} (P : (Fin q → Choice) → Prop) : ℚ := cnt P / (Fintype.card Choice : ℚ) ^ q

theorem card_pos' : (0 : ℚ) < Fintype.card Choice := by exact_mod_cast Fintype.card_pos
theorem pb_nonneg {q : Nat} (P : (Fin q → Choice) → Prop) : 0 ≤ pb P := div_nonneg (cnt_nonneg _) (by positivity)
theorem pb_of_cnt {q : Nat} {P P' : (Fin q → Choice) → Prop} {b : ℚ} (h : cnt P ≤ b * cnt P') : pb P ≤ b * pb P' := by
  unfold pb; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h (by positivity)
theorem pb_mono {q : Nat} {P P' : (Fin q → Choice) → Prop} (h : ∀ H, P H → P' H) : pb P ≤ pb P' :=
  div_le_div_of_nonneg_right (cnt_mono h) (by positivity)
theorem pb_or {q : Nat} {P P1 P2 : (Fin q → Choice) → Prop} (h : ∀ H, P H → P1 H ∨ P2 H) : pb P ≤ pb P1 + pb P2 := by
  unfold pb; rw [← add_div]; exact div_le_div_of_nonneg_right (cnt_or h) (by positivity)
theorem pb_union {q : Nat} {T : Type*} (Ω : Finset T) {P : (Fin q → Choice) → Prop} (Q : T → (Fin q → Choice) → Prop)
    (h : ∀ H, P H → ∃ x ∈ Ω, Q x H) : pb P ≤ ∑ x ∈ Ω, pb (Q x) := by
  unfold pb; rw [← sum_div]; exact div_le_div_of_nonneg_right (cnt_union Ω Q h) (by positivity)
theorem pb_le_one {q : Nat} (P : (Fin q → Choice) → Prop) : pb P ≤ 1 := by
  unfold pb; rw [div_le_one (pow_pos card_pos' _)]
  have := card_le_univ (univ.filter P); rw [Fintype.card_fun, Fintype.card_fin] at this
  unfold cnt; exact_mod_cast this

/-- Number of signatures with property `G`. -/
noncomputable def gc (G : Choice → Prop) : Nat := (univ.filter G).card

/-- One more signature with property `G`, which at least every `K`-th signature has. -/
theorem fresh_le {q K : Nat} (G : Choice → Prop) (hG : Fintype.card Choice ≤ K * gc G) (P : (Fin q → Choice) → Prop)
    (P' : (Fin (q + 1) → Choice) → Prop) (h : ∀ H f, P H → G f → P' (Fin.cons f H)) : pb P ≤ K * pb P' := by
  have h1 : (univ.filter G).card * (univ.filter P).card ≤ (univ.filter P').card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun x => (Fin.cons x.1 x.2 : Fin (q + 1) → Choice)) ?_ ?_
    · rintro ⟨f, H⟩ hx
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      exact h H f hx.2 hx.1
    · rintro ⟨f, H⟩ - ⟨f', H'⟩ - heq
      exact Prod.ext (Fin.cons_inj.mp heq).1 (Fin.cons_inj.mp heq).2
  have h2 : cnt P * Fintype.card Choice ≤ K * cnt P' := by
    unfold cnt
    have : (univ.filter P).card * Fintype.card Choice ≤ K * (univ.filter P').card :=
      calc _ ≤ (univ.filter P).card * (K * (univ.filter G).card) := Nat.mul_le_mul_left _ hG
        _ = K * ((univ.filter G).card * (univ.filter P).card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    exact_mod_cast this
  have c := card_pos'
  unfold pb
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  calc _ = (cnt P * Fintype.card Choice) * (Fintype.card Choice : ℚ) ^ q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `G` has at least every `card D`-th signature if each signature is determined by a normal form in `G` and a key in `D`. -/
theorem card_fresh {D : Type*} [Fintype D] (N : Nat) (hN : Fintype.card D = N) (G : Choice → Prop) (g : Choice → Choice) (key : Choice → D) (hg : ∀ f, G (g f))
    (hi : ∀ f f', key f = key f' → g f = g f' → f = f') : Fintype.card Choice ≤ N * gc G := by
  unfold gc
  rw [← hN, ← card_univ, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun f => (key f, g f)) (fun f _ => by simpa using hg f) fun f _ f' _ h => ?_
  exact hi f f' (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Product bound: prices below `a y * ρ ^ n`. -/
theorem tan_le {q k : Nat} (f : Fin k → Nat → ℚ) (a : Fin k → ℚ) (ρ : ℚ) (hρ : 1 ≤ ρ) (ha : ∀ y, 0 ≤ a y) (hf0 : ∀ y n, 0 ≤ f y n)
    (hf : ∀ y, ∀ n ≤ q, f y n ≤ a y * ρ ^ n) (n : Fin k → Nat) (hn : ∑ y, n y ≤ q) : ∏ y, f y (n y) ≤ (∏ y, a y) * ρ ^ q := by
  calc ∏ y, f y (n y) ≤ ∏ y, (a y * ρ ^ n y) := prod_le_prod (fun y _ => hf0 _ _) fun y _ =>
        hf y _ ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans hn)
    _ = (∏ y, a y) * ρ ^ (∑ y, n y) := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hn) (prod_nonneg fun y _ => ha y)

theorem price_nonneg (fd fi : Bool) (nd ni n : Nat) : 0 ≤ price fd fi nd ni n := by unfold price; split_ifs <;> positivity

end ShrincsGolfCandidate.CodeW.Fire
