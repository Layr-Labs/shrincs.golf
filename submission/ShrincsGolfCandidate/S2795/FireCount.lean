import ShrincsGolfCandidate.S2795.FireAct
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
set_option linter.constructorNameAsVariable false
noncomputable def cnt {q : Nat} (P : (Fin q → Choice) → Prop) : ℚ := ((univ.filter P).card : ℚ)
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
def price (fd fi : Bool) (nd ni n : Nat) : ℚ := (if fd then (n : ℚ) / nd else 0) + if fi then (n.choose 5 : ℚ) / ni ^ 5 else 0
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
noncomputable def pb {q : Nat} (P : (Fin q → Choice) → Prop) : ℚ := cnt P / (Fintype.card Choice : ℚ) ^ q
theorem card_pos' : (0 : ℚ) < Fintype.card Choice := by exact_mod_cast Fintype.card_pos
theorem pb_of_cnt {q : Nat} {P P' : (Fin q → Choice) → Prop} {b : ℚ} (h : cnt P ≤ b * cnt P') : pb P ≤ b * pb P' := by
  unfold pb; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h (by positivity)
theorem pb_union {q : Nat} {T : Type*} (Ω : Finset T) {P : (Fin q → Choice) → Prop} (Q : T → (Fin q → Choice) → Prop)
    (h : ∀ H, P H → ∃ x ∈ Ω, Q x H) : pb P ≤ ∑ x ∈ Ω, pb (Q x) := by
  unfold pb; rw [← sum_div]; exact div_le_div_of_nonneg_right (cnt_union Ω Q h) (by positivity)
theorem pb_le_one {q : Nat} (P : (Fin q → Choice) → Prop) : pb P ≤ 1 := by
  unfold pb; rw [div_le_one (pow_pos card_pos' _)]
  have := card_le_univ (univ.filter P); rw [Fintype.card_fun, Fintype.card_fin] at this
  unfold cnt; exact_mod_cast this
noncomputable def gc (G : Choice → Prop) : Nat := (univ.filter G).card
theorem price_nonneg (fd fi : Bool) (nd ni n : Nat) : 0 ≤ price fd fi nd ni n := by unfold price; split_ifs <;> positivity
end ShrincsGolfCandidate.S2795.Fire
