import ShrincsGolf
import ShrincsGolfCandidate.R2a.BgsCode
import ShrincsGolfCandidate.R2a.BgsCover
import ShrincsGolfCandidate.R2a.Occupancy
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# R2a BGS-CC occupancy base (fibers, inclusion-exclusion, round recurrences, tape bridge)

Ports the combinatorial and probabilistic core of `V3.BgsOccupancy` onto `R2a.BgsCode`
(`T = 448 * 2^28`, `BGS_DELTA = 182018`, reusing `R2a.BgsCover` and `R2a.Occupancy.binom` /
`scaledDen` / `acceptRate`).
-/

namespace ShrincsGolfCandidate.R2a.BgsOccupancy

open ShrincsGolf OracleComp OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.R2a.BgsCode
open ShrincsGolfCandidate.R2a.Occupancy (binom scaledDen acceptRate)
open scoped ENNReal


/-! ## Finite uniform averages -/

noncomputable def avg {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ a, f a) / Fintype.card α

def indic (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem avg_congr {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ a, f a = g a) :
    avg f = avg g := congrArg avg (funext h)

theorem avg_mono {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem avg_nonneg {α : Type} [Fintype α] {f : α → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ avg f := div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    avg (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀, hc]

theorem avg_mul {α : Type} [Fintype α] (c : ℚ) (f : α → ℚ) :
    avg (fun a => c * f a) = c * avg f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem avg_mul_right {α : Type} [Fintype α] (c : ℚ) (f : α → ℚ) :
    avg (fun a => f a * c) = avg f * c := by
  simp only [mul_comm _ c, avg_mul]

theorem avg_sum {α β : Type} [Fintype α] (s : Finset β) (f : β → α → ℚ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Finset.sum_div]
  exact Finset.sum_comm

theorem avg_sub {α : Type} [Fintype α] (f g : α → ℚ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    avg (fun a => f (e a)) = avg f := by
  simp only [avg, e.sum_comp, Fintype.card_congr e]

theorem avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_div]
  ring

private theorem avg_prod_mul {α β : Type} [Fintype α] [Fintype β]
    (f : α → ℚ) (g : β → ℚ) :
    avg (fun p : α × β => f p.1 * g p.2) = avg f * avg g :=
  (avg_prod (fun p : α × β => f p.1 * g p.2)).trans
    ((avg_congr (fun a => avg_mul (f a) g)).trans (avg_mul_right (avg g) f))

private theorem avg_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  rw [← avg_prod (fun p : α × β => f p.1 p.2), ← avg_prod (fun p : β × α => f p.2 p.1)]
  exact (avg_equiv (Equiv.prodComm β α) (fun p => f p.1 p.2)).symm

private theorem avg_indic {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    avg (fun a => indic (p a)) = ((Finset.univ.filter p).card : ℚ) / Fintype.card α := by
  simp only [avg, indic, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

private theorem avg_weightFilter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℚ) :
    avg (fun a => indic (p a) * f a) =
      (∑ a ∈ Finset.univ.filter p, f a) / Fintype.card α := by
  simp [avg, indic, Finset.sum_filter, ite_mul]

theorem avg_prob {α : Type} [Fintype α] [SampleableType α] (p : α → Prop)
    [DecidablePred p] :
    Pr[p | $ᵗ α] = ENNReal.ofReal ((avg (fun a => indic (p a)) : ℚ) : ℝ) := by
  rw [probEvent_uniformSample, avg_indic]
  by_cases hc : Fintype.card α = 0
  · have he : (Finset.univ.filter p).card = 0 := by
      exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans (by simpa using hc.le))
    simp [hc, he]
  · push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hc)]
    simp

theorem prob_sample_pair {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [DecidableEq α] [DecidableEq β] (p : α × β → Prop) [DecidablePred p] :
    Pr[p | do let a ← $ᵗ α; let b ← $ᵗ β; pure (a,b)] = Pr[p | $ᵗ (α × β)] := by
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  apply tsum_congr
  intro ⟨a,b⟩
  have hp (u : α) (v : β) :
      Pr[= (a,b) | (pure (u,v) : ProbComp (α × β))] =
        if u = a then (if v = b then 1 else 0) else 0 := by
    rw [probOutput_pure]
    by_cases ha : u = a <;> by_cases hb : v = b <;>
      simp [Prod.mk.injEq, ha, hb, Ne.symm]
  congr 1
  simp_rw [probOutput_bind_eq_tsum, hp, probOutput_uniformSample, mul_ite, mul_one, mul_zero]
  have hi (u : α) : (∑' v : β, if u = a then if v = b then (↑(Fintype.card β) : ENNReal)⁻¹ else 0 else 0)
      = if u = a then (↑(Fintype.card β) : ENNReal)⁻¹ else 0 := by
    by_cases h : u = a <;> simp [h]
  simp_rw [hi, mul_ite, mul_zero]
  rw [tsum_ite_eq]
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv] <;> simp

theorem avg_accept {f : HMsgDecoded → ℚ} :
    avg (fun x : BitVec 256 => indic (hmsgAccept x = true) * f (decodeHMsg x)) =
      (HMSG_ACCEPT_COUNT : ℚ) / 2 ^ 256 * avg f := by
  classical
  have hsum : ∀ g : HMsgDecoded → ℚ,
      (∑ x ∈ Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true),
        g (decodeHMsg x)) = (HMSG_MULT : ℚ) * ∑ d, g d := by
    intro g
    rw [← Finset.sum_fiberwise _ decodeHMsg (fun x => g (decodeHMsg x))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.filter_filter]
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x => hmsgAccept x = true ∧ decodeHMsg x = d), g d :=
        Finset.sum_congr rfl (fun x hx => congrArg g (Finset.mem_filter.mp hx).2.2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_hmsgAccept_fiber]
  have hc : Fintype.card HMsgDecoded * HMSG_MULT = HMSG_ACCEPT_COUNT := by
    have h := hsum (fun _ => 1)
    rw [Finset.sum_const, Finset.sum_const, card_hmsgAccept] at h
    simp only [nsmul_eq_mul, mul_one, Finset.card_univ] at h
    rw [mul_comm] at h
    exact_mod_cast h.symm
  rw [avg_weightFilter, hsum]
  have h256 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  simp only [avg, h256, Nat.cast_pow, Nat.cast_ofNat, ← hc, Nat.cast_mul]
  have hcard : (Fintype.card HMsgDecoded : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

def hitSet {ι α : Type} [Fintype ι] (p : α → Prop) [DecidablePred p]
    (x : ι → α) : Finset ι := Finset.univ.filter (p ∘ x)

@[simp] private theorem mem_hitSet {ι α : Type} [Fintype ι] (p : α → Prop) [DecidablePred p]
    (x : ι → α) (i : ι) : i ∈ hitSet p x ↔ p (x i) := by simp [hitSet]

private def joinHits {ι α : Type} [Fintype ι] [DecidableEq ι] (p : α → Prop) (s : Finset ι)
    (x : (s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) (i : ι) : α :=
  if h : i ∈ s then (x.1 ⟨i, h⟩).val else (x.2 ⟨i, Finset.mem_compl.mpr h⟩).val

@[simp] private theorem joinHits_hit {ι α : Type} [Fintype ι] [DecidableEq ι]
    (p : α → Prop) [DecidablePred p] (s : Finset ι)
    (x : (s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) :
    hitSet p (joinHits p s x) = s := by
  ext i
  rw [mem_hitSet]
  by_cases h : i ∈ s
  · simpa [joinHits, h] using (x.1 ⟨i,h⟩).2
  · simpa [joinHits, h] using (x.2 ⟨i,Finset.mem_compl.mpr h⟩).2

private noncomputable def hitsEquiv {ι α : Type} [Fintype ι] [DecidableEq ι]
    (p : α → Prop) [DecidablePred p] :
    (Σ s : Finset ι, (s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) ≃ (ι → α) := by
  apply Equiv.ofBijective (fun x => joinHits p x.1 x.2)
  constructor
  · intro ⟨s,x⟩ ⟨t,y⟩ h
    change joinHits p s x = joinHits p t y at h
    have hst := congrArg (hitSet p) h
    simp only [joinHits_hit] at hst
    subst t
    congr 1
    apply Prod.ext
    · funext i
      apply Subtype.ext
      simpa [joinHits, i.property] using congrFun h i.val
    · funext i
      apply Subtype.ext
      have hi := Finset.mem_compl.mp i.property
      simpa [joinHits, hi] using congrFun h i.val
  · intro f
    refine ⟨⟨hitSet p f, (fun i => ⟨f i, (mem_hitSet p f i).mp i.2⟩),
      (fun i => ⟨f i, fun h => Finset.mem_compl.mp i.2 ((mem_hitSet p f i).mpr h)⟩)⟩, ?_⟩
    funext i
    by_cases h : i ∈ hitSet p f <;> simp [joinHits, h]

private theorem avg_hits {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] (f : (ι → α) → ℚ) :
    avg f = ∑ s : Finset ι,
      ((Fintype.card {a // p a} : ℚ) / Fintype.card α) ^ s.card *
        ((Fintype.card {a // ¬ p a} : ℚ) / Fintype.card α) ^ (Fintype.card ι - s.card) *
        avg (fun x => f (joinHits p s x)) := by
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc' (s : Finset ι) : s.card + (Fintype.card ι - s.card) = Fintype.card ι :=
    Nat.add_sub_of_le (Finset.card_le_univ s)
  unfold avg
  rw [← (hitsEquiv p).sum_comp f, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcard : Fintype.card ((s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) =
      Fintype.card {a // p a} ^ s.card *
        Fintype.card {a // ¬ p a} ^ (Fintype.card ι - s.card) := by
    simp [Fintype.card_prod, Fintype.card_coe]
  rw [Fintype.card_fun, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    div_pow, div_pow, div_mul_div_comm, ← pow_add, hc']
  generalize h : (Fintype.card {a // p a} : ℚ) ^ s.card *
    (Fintype.card {a // ¬ p a} : ℚ) ^ (Fintype.card ι - s.card) = t
  by_cases ht : t = 0
  · have hzero : Fintype.card ((s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) = 0 := by
      rw [hcard]
      exact_mod_cast h.trans ht
    have := Fintype.card_eq_zero_iff.mp hzero
    simp [ht, Finset.univ_eq_empty]
  · change _ = t / _ * (_ / t)
    field_simp
    rfl

private theorem sum_card_sets {ι : Type} [Fintype ι] [DecidableEq ι] (g : Nat → ℚ) :
    (∑ s : Finset ι, g s.card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), (Nat.choose (Fintype.card ι) k : ℚ) * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ι + 1))
    (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (Finset.univ.filter fun s : Finset ι => s.card = k) =
      (Finset.univ : Finset ι).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  calc
    _ = ∑ _s ∈ (Finset.univ.filter fun s : Finset ι => s.card = k), g k :=
      Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2])
    _ = _ := by rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]

private theorem binom_nonneg {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) :
    0 ≤ binom p n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem avg_hit_count {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] [Nonempty {a // p a}] [Nonempty {a // ¬p a}] (g : Nat → ℚ) :
    avg (fun x : ι → α => g (hitSet p x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        binom ((Fintype.card {a // p a} : ℚ) / Fintype.card α) (Fintype.card ι) k * g k := by
  rw [avg_hits p]
  simp only [joinHits_hit, avg_const]
  rw [sum_card_sets (fun k =>
    ((Fintype.card {a // p a} : ℚ) / Fintype.card α) ^ k *
    ((Fintype.card {a // ¬ p a} : ℚ) / Fintype.card α) ^ (Fintype.card ι - k) * g k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (Fintype.card {a // ¬ p a} : ℚ) / Fintype.card α =
      1 - (Fintype.card {a // p a} : ℚ) / Fintype.card α := by
    rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)]
    field_simp
  rw [he]
  unfold binom
  ring

private theorem card_singleton_pred {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {b // b = a} = 1 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun b => b = a)) = {a} := by ext b; simp
  rw [he, Finset.card_singleton]

private theorem card_ne_pred {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {b // b ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, card_singleton_pred]

private theorem nonempty_ne_pred {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (h : 1 < Fintype.card α) : Nonempty {b // b ≠ a} := by
  rw [← Fintype.card_pos_iff, card_ne_pred]
  omega

theorem avg_hit_count_eq {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (a : α) (h : 1 < Fintype.card α) (g : Nat → ℚ) :
    avg (fun x : ι → α => g (hitSet (· = a) x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        binom (1 / Fintype.card α) (Fintype.card ι) k * g k := by
  let : Nonempty α := ⟨a⟩
  let : Nonempty {b // b = a} := ⟨⟨a, rfl⟩⟩
  let := nonempty_ne_pred a h
  rw [avg_hit_count (· = a)]
  congr 1
  funext k
  congr 2
  apply congrArg (fun x : ℚ => x / Fintype.card α)
  have hh : @Fintype.card {b // b = a} (Subtype.fintype (· = a)) = 1 :=
    (@Fintype.card_congr {b // b = a} {b // b = a} (Subtype.fintype (· = a))
      (Fintype.subtypeEq a) (Equiv.refl _)).trans (card_singleton_pred a)
  exact_mod_cast hh

private theorem avg_pi_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → ℚ) :
    avg (fun xs : ι → α => ∏ i, f i (xs i)) = ∏ i, avg (f i) := by
  simp only [avg, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]
  congr 1
  simpa only [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (Finset.univ : Finset α) f

theorem indic_and (a b : Prop) [Decidable a] [Decidable b] :
    indic (a ∧ b) = indic a * indic b := by by_cases a <;> by_cases b <;> simp [indic, *]

theorem indic_not (a : Prop) [Decidable a] :
    indic (¬a) = 1 - indic a := by by_cases a <;> simp [indic, *]

theorem indic_le_one (p : Prop) [Decidable p] : indic p ≤ 1 := by
  by_cases h : p <;> norm_num [indic, h]

theorem indic_nonneg (p : Prop) [Decidable p] : 0 ≤ indic p := by
  by_cases h : p <;> norm_num [indic, h]

theorem indic_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    indic p ≤ indic q := by
  by_cases hp : p
  · simp [indic, hp, h hp]
  · simpa only [indic, if_neg hp] using indic_nonneg q

theorem indic_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    indic p = indic q := by
  by_cases hp : p
  · simp [indic, hp, h.mp hp]
  · simp [indic, hp, mt h.mpr hp]

private theorem indic_all {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (indic (∀ i ∈ s, p i)) = ∏ i ∈ s, indic (p i) := by
  by_cases h : ∀ i ∈ s, p i
  · rw [indic, if_pos h]
    exact (Finset.prod_eq_one (fun i hi => if_pos (h i hi))).symm
  · rw [indic, if_neg h]
    push Not at h
    obtain ⟨i, hi, hpi⟩ := h
    exact (Finset.prod_eq_zero hi (if_neg hpi)).symm

private theorem indic_exists_cover {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] :
    (indic (∀ i, p i)) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset, (-1 : ℚ) ^ s.card *
        indic (∀ i ∈ s, ¬p i) := by
  calc
    _ = ∏ i : ι, (1 - indic (¬p i)) := by
      simp only [indic_not, sub_sub_cancel]
      simpa only [Finset.mem_univ, true_implies] using indic_all Finset.univ p
    _ = _ := by
      rw [Finset.prod_sub]
      simp only [Finset.prod_const_one, mul_one, indic_all]

/-! ## Inclusion–exclusion for a constant-sum block -/

def zone (r : Fin 7) : Nat := if r.val = 0 then 2 else if r.val < 3 then 1 else 0
def nearZone5 (r : Fin 3) : Nat := if r.val = 0 then 1 else 0

def blockSame {a j : Nat} (exp : Fin a → Fin j → Nat) (c w : Fin a) (i : Fin j) : Prop :=
  exp c i ≤ exp w i

instance {a j : Nat} (exp : Fin a → Fin j → Nat) (c w : Fin a) (i : Fin j) :
    Decidable (blockSame exp c w i) := inferInstanceAs (Decidable (_ ≤ _))

def sameMiss {a j : Nat} (exp : Fin a → Fin j → Nat) (c : Fin a) (s : Finset (Fin j)) : Nat :=
  (Finset.univ.filter fun w : Fin a => ∀ i ∈ s, ¬ blockSame exp c w i).card

def blockOther {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat)
    (c : Fin a) (w : Fin z × Fin a) (i : Fin j) : Prop :=
  i.val = depthOf w.1 ∨ (i.val < depthOf w.1 ∧ exp c i ≤ exp w.2 i)

instance {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (w : Fin z × Fin a) (i : Fin j) :
    Decidable (blockOther depthOf exp c w i) := by unfold blockOther; infer_instance

def blockCovered {a j z : Nat} {ι κ : Type} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat)
    (c : Fin a) (xs : ι → Fin a) (ys : κ → Fin z × Fin a) : Prop :=
  ∀ i, (∃ t, blockSame exp c (xs t) i) ∨ ∃ t, blockOther depthOf exp c (ys t) i

instance {a j z : Nat} {ι κ : Type} [Fintype ι] [Fintype κ] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat)
    (c : Fin a) (xs : ι → Fin a) (ys : κ → Fin z × Fin a) :
    Decidable (blockCovered depthOf exp c xs ys) := by
  unfold blockCovered
  infer_instance

def otherMiss {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (s : Finset (Fin j)) : Nat :=
  (Finset.univ.filter fun w : Fin z × Fin a => ∀ i ∈ s, ¬ blockOther depthOf exp c w i).card

set_option maxHeartbeats 1500000 in
theorem block_avg {a j z : Nat} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) :
    avg (fun x : (ι → Fin a) × (κ → Fin z × Fin a) => indic (blockCovered depthOf exp c x.1 x.2)) =
      ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : ℚ) ^ s.card *
        ((sameMiss exp c s : ℚ) / a) ^ Fintype.card ι *
        ((otherMiss depthOf exp c s : ℚ) / ((z : ℚ) * a)) ^ Fintype.card κ := by
  have ie (x : (ι → Fin a) × (κ → Fin z × Fin a)) :=
    indic_exists_cover (fun i : Fin j => (∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)
  calc
    _ = avg (fun x : (ι → Fin a) × (κ → Fin z × Fin a) =>
      ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : ℚ) ^ s.card *
        indic (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i))) :=
      avg_congr (fun x => by
        convert ie x using 1
        · exact congrArg (fun d => @indic _ d) (Subsingleton.elim _ _)
        · apply Finset.sum_congr rfl
          intro s _
          congr 1
          by_cases h : ∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)
          · simp only [indic, if_pos h]
          · simp only [indic, if_neg h])
    _ = _ := ?_
  rw [avg_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [avg_mul]
  rw [mul_assoc]
  congr 1
  have he (x : (ι → Fin a) × (κ → Fin z × Fin a)) :
      (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)) ↔
      (∀ t, ∀ i ∈ s, ¬ blockSame exp c (x.1 t) i) ∧
        ∀ t, ∀ i ∈ s, ¬ blockOther depthOf exp c (x.2 t) i := by
    constructor
    · intro h
      exact ⟨fun t i hi hh => h i hi (Or.inl ⟨t, hh⟩), fun t i hi hh => h i hi (Or.inr ⟨t, hh⟩)⟩
    · rintro ⟨h₁,h₂⟩ i hi (⟨t,ht⟩ | ⟨t,ht⟩)
      · exact h₁ t i hi ht
      · exact h₂ t i hi ht
  have hp {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
      indic (∀ t, p t) = ∏ t, indic (p t) := by
    simpa only [Finset.mem_univ, true_implies] using indic_all Finset.univ p
  let A (_t : ι) (w : Fin a) := indic (∀ i ∈ s, ¬ blockSame exp c w i)
  let B (_t : κ) (w : Fin z × Fin a) := indic (∀ i ∈ s, ¬ blockOther depthOf exp c w i)
  have he' (x : (ι → Fin a) × (κ → Fin z × Fin a)) :
      indic (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)) =
      (∏ t, A t (x.1 t)) * ∏ t, B t (x.2 t) := by
    calc
      _ = indic ((∀ t, ∀ i ∈ s, ¬ blockSame exp c (x.1 t) i) ∧
          (∀ t, ∀ i ∈ s, ¬ blockOther depthOf exp c (x.2 t) i)) := indic_iff (he x)
      _ = _ := by
        rw [indic_and]
        exact congrArg₂ (· * ·) (hp (fun t => ∀ i ∈ s, ¬ blockSame exp c (x.1 t) i))
          (hp (fun t => ∀ i ∈ s, ¬ blockOther depthOf exp c (x.2 t) i))
  have heAvg : (avg fun x : (ι → Fin a) × (κ → Fin z × Fin a) =>
      indic (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i))) =
      avg (fun x : (ι → Fin a) × (κ → Fin z × Fin a) => (∏ t, A t (x.1 t)) * ∏ t, B t (x.2 t)) :=
    avg_congr he'
  have hA (t : ι) : avg (A t) = (sameMiss exp c s : ℚ) / a := by
    simpa only [A, sameMiss, Fintype.card_fin] using
      avg_indic (fun w : Fin a => ∀ i ∈ s, ¬ blockSame exp c w i)
  have hB (t : κ) : avg (B t) = (otherMiss depthOf exp c s : ℚ) / ((z : ℚ) * a) := by
    unfold B otherMiss
    rw [avg_indic]
    simp
  have hu : (avg fun x : ι → Fin a => ∏ t, A t (x t)) =
      (sameMiss exp c s / (a : ℚ)) ^ Fintype.card ι :=
    (avg_pi_prod A).trans (by simp only [hA, Finset.prod_const, Finset.card_univ])
  have hv : (avg fun x : κ → Fin z × Fin a => ∏ t, B t (x t)) =
      (otherMiss depthOf exp c s / ((z : ℚ) * a : ℚ)) ^ Fintype.card κ :=
    (avg_pi_prod B).trans (by simp only [hB, Finset.prod_const, Finset.card_univ])
  exact heAvg.trans ((avg_prod_mul (fun x : ι → Fin a => ∏ t, A t (x t))
    (fun x : κ → Fin z × Fin a => ∏ t, B t (x t))).trans (congrArg₂ (· * ·) hu hv))

def blockCount {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (m v : Nat) : Int :=
  ∑ c : Fin a, ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : Int) ^ s.card *
    (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m - v)

private theorem block_count_avg {a j z : Nat} [NeZero z] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (ha : 0 < a) :
    avg (fun y : Fin a × ((ι → Fin a) × (κ → Fin z × Fin a)) =>
        indic (blockCovered depthOf exp y.1 y.2.1 y.2.2)) =
      (blockCount depthOf exp (Fintype.card ι + Fintype.card κ) (Fintype.card ι) : ℚ) /
        ((a : ℚ) ^ (Fintype.card ι + Fintype.card κ + 1) * (z : ℚ) ^ Fintype.card κ) := by
  rw [avg_prod, avg_congr (fun c => block_avg (ι := ι) (κ := κ) depthOf exp c)]
  simp only [avg, blockCount, Fintype.card_fin, Nat.add_sub_cancel_left]
  push_cast
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hz : (z : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne z
  simp only [Finset.sum_div, div_pow]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pow_succ, pow_add, mul_pow]
  field_simp


private def prodFunctionEquiv (ι α β : Type) :
    (ι → α × β) ≃ (ι → α) × (ι → β) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_fun_prod {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (f : (ι → α) → (ι → β) → ℚ) :
    avg (fun x : ι → α × β => f (fun i => (x i).1) (fun i => (x i).2)) =
      avg (fun x => avg (f x)) :=
  (avg_equiv (prodFunctionEquiv ι α β) (fun x => f x.1 x.2)).trans (avg_prod _)

private def restrictFunEquiv {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (α : Type) :
    (ι → α) ≃ (s → α) × (↥sᶜ → α) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => α)).trans
    (Equiv.prodCongr (Equiv.refl _) <| Equiv.piCongrLeft (fun _ => α)
      (Equiv.subtypeEquiv (Equiv.refl _) (fun i => (Finset.mem_compl (a := i) (s := s)).symm)))

theorem avg_restrict {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (s : Finset ι) (f : (s → α) → ℚ) :
    avg (fun x : ι → α => f (fun i => x i)) = avg f := by
  calc
    _ = avg (fun x : (s → α) × (↥sᶜ → α) => f x.1) :=
      avg_equiv (restrictFunEquiv s α) _
    _ = _ := by rw [avg_prod]; simp only [avg_const]

private theorem avg_split_indices {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : Finset ι) (f : (s → α) → (↥sᶜ → α) → ℚ) :
    avg (fun x : ι → α => f (fun i => x i) (fun i => x i)) = avg (fun x => avg (f x)) := by
  calc
    _ = avg (fun x : (s → α) × (↥sᶜ → α) => f x.1 x.2) :=
      avg_equiv (restrictFunEquiv s α) _
    _ = _ := avg_prod _

private def sumLeft {α β : Type} : α ≃ {x : α ⊕ β // x.isLeft = true} where
  toFun a := ⟨Sum.inl a, rfl⟩
  invFun x := match x with
    | ⟨Sum.inl a, _⟩ => a
    | ⟨Sum.inr _, h⟩ => nomatch h
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a | b, h⟩; rfl; contradiction

private def sumRight {α β : Type} : β ≃ {x : α ⊕ β // ¬ x.isLeft = true} where
  toFun b := ⟨Sum.inr b, Bool.noConfusion⟩
  invFun x := match x with
    | ⟨Sum.inr b, _⟩ => b
    | ⟨Sum.inl _, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a | b, h⟩; exact (h rfl).elim; rfl

private def mergeSum {ι α β : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (x : s → α) (y : ↥sᶜ → β) (i : ι) : α ⊕ β :=
  if h : i ∈ s then Sum.inl (x ⟨i, h⟩) else Sum.inr (y ⟨i, Finset.mem_compl.mpr h⟩)

private theorem avg_sum_cases {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Nonempty α] (f : (ι → α ⊕ β) → ℚ) :
    avg f = ∑ s : Finset ι,
      ((Fintype.card α : ℚ) / (Fintype.card α + Fintype.card β)) ^ s.card *
        ((Fintype.card β : ℚ) / (Fintype.card α + Fintype.card β)) ^ (Fintype.card ι - s.card) *
        avg (fun xy : (s → α) × (↥sᶜ → β) => f (mergeSum s xy.1 xy.2)) := by
  let p : α ⊕ β → Prop := (·.isLeft = true)
  let : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ = true))
  rw [avg_hits p]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h₁ : Fintype.card {a // p a} = Fintype.card α := Fintype.card_congr sumLeft.symm
  have h₂ : Fintype.card {a // ¬ p a} = Fintype.card β := Fintype.card_congr sumRight.symm
  rw [h₁, h₂, Fintype.card_sum, Nat.cast_add]
  congr 1
  let e := Equiv.prodCongr (Equiv.piCongrRight (fun _ : s => @sumLeft α β))
    (Equiv.piCongrRight (fun _ : ↥sᶜ => @sumRight α β))
  refine (avg_equiv e (fun xy => f (joinHits p s xy))).symm.trans ?_
  refine avg_congr (fun xy => congrArg f ?_)
  funext i
  by_cases h : i ∈ s <;> simp [e, joinHits, mergeSum, h, sumLeft, sumRight]

abbrev LeafWord := Fin 64 × Fin 7640

abbrev RoundDraw (ι : Type) := (ι → LeafWord) × Fin 7640

def coversRound {ι : Type} (s : Finset ι) (lf : Fin 64) (x : RoundDraw ι) : Prop :=
  ∀ j, ∃ i ∈ s, bgsCoord6CoveredBy lf x.2 j (x.1 i).1 (x.1 i).2

instance {ι : Type} (s : Finset ι) (lf : Fin 64) (x : RoundDraw ι) :
    Decidable (coversRound s lf x) := by
  unfold coversRound
  infer_instance

def leafHits {ι : Type} [Fintype ι] (lf : Fin 64) (f : ι → LeafWord) : Finset ι :=
  hitSet (fun w : LeafWord => w.1 = lf) f

private theorem coversRound_hasHit {ι : Type} [Fintype ι] (s : Finset ι) (lf : Fin 64)
    (x : RoundDraw ι) (h : coversRound s lf x) : ∃ i ∈ s, i ∈ leafHits lf x.1 := by
  obtain ⟨i, hi, hc⟩ := h (6 : Fin 7)
  refine ⟨i, hi, (mem_hitSet _ _ _).mpr ?_⟩
  exact (show (x.1 i).1 = lf ∧ _ from hc).1

private noncomputable def activeMass {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) (v : Nat) : ℚ :=
  avg (fun x : RoundDraw ι =>
    indic (coversRound Finset.univ lf x) * indic ((leafHits lf x.1).card = v))

private theorem avg_active_weighted {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) (g : Nat → ℚ) :
    avg (fun x : RoundDraw ι => indic (coversRound Finset.univ lf x) * g (leafHits lf x.1).card) =
      ∑ v ∈ Finset.range (Fintype.card ι + 1), activeMass (ι := ι) lf v * g v := by
  unfold activeMass
  simp only [← avg_mul_right, ← avg_sum]
  apply avg_congr
  intro x
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (leafHits lf x.1).card]
  · simp [indic]
  · intro v _ hv
    simp [indic, Ne.symm hv]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))).elim

private theorem leafHits_split_card {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (lf : Fin 64) (f : ι → LeafWord) :
    (leafHits lf f).card = (leafHits (ι := s) lf (fun i => f i)).card +
      (leafHits (ι := ↥sᶜ) lf (fun i => f i)).card := by
  let L := leafHits lf f
  have h₁ : (L ∩ s).card = (leafHits (ι := s) lf (fun i => f i)).card := by
    refine Finset.card_bij (fun i hi => (⟨i, (Finset.mem_inter.mp hi).2⟩ : s)) ?_ ?_ ?_
    · intro i hi
      exact (mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp (Finset.mem_inter.mp hi).1)
    · intro i _ j _ h
      exact congrArg Subtype.val h
    · intro i hi
      exact ⟨i.val, Finset.mem_inter.mpr ⟨(mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp hi), i.2⟩, rfl⟩
  have h₂ : (L \ s).card = (leafHits (ι := ↥sᶜ) lf (fun i => f i)).card := by
    refine Finset.card_bij (fun i hi => (⟨i, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2⟩ : ↥sᶜ)) ?_ ?_ ?_
    · intro i hi
      exact (mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp (Finset.mem_sdiff.mp hi).1)
    · intro i _ j _ h
      exact congrArg Subtype.val h
    · intro i hi
      exact ⟨i.val, Finset.mem_sdiff.mpr ⟨(mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp hi),
        Finset.mem_compl.mp i.2⟩, rfl⟩
  rw [← h₁, ← h₂, add_comm, Finset.card_sdiff_add_card_inter]

private theorem avg_leaf_count {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) (g : Nat → ℚ) :
    avg (fun x : ι → LeafWord => g (leafHits lf x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), binom (1 / 64) (Fintype.card ι) k * g k := by
  have h := avg_hit_count_eq (ι := ι) lf (by simp) g
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have he (x : ι → LeafWord) :
      leafHits lf x = hitSet (· = lf) (fun i => (x i).1) := by
    ext i
    simp [leafHits]
  rw [avg_congr (fun x => congrArg (fun t : Finset ι => g t.card) (he x))]
  rw [avg_fun_prod (fun f : ι → Fin 64 => fun _ : ι → Fin 7640 => g (hitSet (· = lf) f).card)]
  simpa only [avg_const] using h

private theorem round_motion {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (lf : Fin 64) (g : Nat → ℚ) :
    avg (fun x : RoundDraw ι => indic (coversRound s lf x) * g (leafHits lf x.1).card) =
      ∑ v ∈ Finset.range (s.card + 1), activeMass (ι := s) lf v *
        (∑ e ∈ Finset.range (Fintype.card ι - s.card + 1),
          binom (1 / 64) (Fintype.card ι - s.card) e * g (v + e)) := by
  have he (x : RoundDraw ι) : coversRound s lf x ↔
      coversRound (ι := s) Finset.univ lf (fun i => x.1 i, x.2) := by
    constructor
    · intro h j
      obtain ⟨i, hi, hp⟩ := h j
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, hp⟩
    · intro h j
      obtain ⟨i, _, hp⟩ := h j
      exact ⟨i, i.2, hp⟩
  let F (a : s → LeafWord) (b : ↥sᶜ → LeafWord) (c : Fin 7640) :=
    indic (coversRound Finset.univ lf (a,c)) * g ((leafHits lf a).card + (leafHits lf b).card)
  calc
    _ = avg (fun all : ι → LeafWord => avg (fun c => F (fun i => all i) (fun i => all i) c)) := by
      rw [avg_prod]
      apply avg_congr
      intro all
      exact avg_congr (fun c => congrArg₂ (· * ·) (indic_iff (he (all,c)))
        (congrArg g (leafHits_split_card s lf all)))
    _ = avg (fun a : s → LeafWord => avg (fun c : Fin 7640 => avg (fun b => F a b c))) := by
      rw [avg_split_indices s (fun a b => avg (F a b))]
      exact avg_congr (fun a => avg_swap (F a))
    _ = avg (fun x : RoundDraw s => indic (coversRound Finset.univ lf x) *
        avg (fun b : ↥sᶜ → LeafWord => g ((leafHits lf x.1).card + (leafHits lf b).card))) := by
      rw [avg_prod]
      refine avg_congr fun a => avg_congr fun c => ?_
      exact avg_mul _ _
    _ = _ := by
      rw [avg_active_weighted lf (fun v => avg (fun b : ↥sᶜ → LeafWord => g (v + (leafHits lf b).card)))]
      simp only [Fintype.card_coe]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      simpa only [Fintype.card_coe, Finset.card_compl] using
        (avg_leaf_count (ι := ↥sᶜ) lf (fun e => g (v + e)))

private theorem xor_eq_iff (x y z : Nat) : x ^^^ y = z ↔ x = z ^^^ y := by
  constructor <;> intro h
  · rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private abbrev CodeA := Fin 20
private abbrev CodeB := Fin 382
private abbrev CodePair := CodeA × CodeB
private abbrev Near := Fin 7
private abbrev Far := Fin 7 × Fin 8
private abbrev LeafClass := Fin 1 ⊕ Near ⊕ Far

private def classes : Fin 64 ≃ LeafClass :=
  (finSumFinEquiv (m := 1) (n := 63)).symm.trans <| Equiv.sumCongr (Equiv.refl _) <|
    (finSumFinEquiv (m := 7) (n := 56)).symm.trans <|
      Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv (m := 7) (n := 8)).symm

private def leafXor (lf : Fin 64) : Fin 64 ≃ Fin 64 where
  toFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 6) x.isLt lf.isLt⟩
  invFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 6) x.isLt lf.isLt⟩
  left_inv x := Fin.ext (by simp [Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [Nat.xor_assoc])

private def depth : LeafClass → Nat
  | .inl _ => 7
  | .inr (.inl r) => 3 + zone r
  | .inr (.inr r) => zone r.1

private def relativeCovered (r : Fin 64) (j : Fin 7) (compare : Bool) : Prop :=
  if j.val = 6 then r = 0 ∧ compare = true
  else
    (r.val / 2 ^ (5 - j.val) = 0 ∧ compare = true) ∨ r.val / 2 ^ (5 - j.val) = 1

instance (r : Fin 64) (j : Fin 7) (compare : Bool) :
    Decidable (relativeCovered r j compare) := by unfold relativeCovered; infer_instance

private theorem relativeCovered_depth (r : Fin 64) (j : Fin 7) (b : Bool) :
    relativeCovered r j b ↔ j.val = depth (classes r) ∨ (j.val < depth (classes r) ∧ b = true) := by
  revert r j b
  decide

private theorem classes_same (r : Fin 64) : (classes r).isLeft = true ↔ r = 0 := by
  revert r
  decide

private theorem leaf_class_coverage (cand src : Fin 64) (cc sc : Fin 7640) (j : Fin 7) :
    bgsCoord6CoveredBy cand cc j src sc ↔
      j.val = depth (classes (leafXor cand src)) ∨
        (j.val < depth (classes (leafXor cand src)) ∧ unrankCw6 cc j ≤ unrankCw6 sc j) := by
  have he := relativeCovered_depth (leafXor cand src) j (decide (unrankCw6 cc j ≤ unrankCw6 sc j))
  simp only [decide_eq_true_eq] at he
  rw [← he]
  unfold bgsCoord6CoveredBy relativeCovered
  by_cases hj : j.val = 6
  · rw [if_pos hj, if_pos hj, decide_eq_true_eq]
    have hn : leafXor cand src = 0 ↔ src = cand := by
      constructor
      · intro h
        apply Fin.ext
        exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
      · intro h
        subst src
        apply Fin.ext
        exact Nat.xor_self _
    rw [hn]
  · rw [if_neg hj, if_neg hj, decide_eq_true_eq]
    dsimp only [leafXor, Equiv.coe_fn_mk]
    rw [show (src.val ^^^ cand.val) / 2 ^ (5 - j.val) =
        src.val / 2 ^ (5 - j.val) ^^^ (cand.val / 2 ^ (5 - j.val)) by
      simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib],
      xor_eq_iff _ _ 0, xor_eq_iff _ _ 1, Nat.zero_xor, Nat.xor_comm 1]

private def codePair : Fin 7640 ≃ CodePair := (finProdFinEquiv (m := 20) (n := 382)).symm

private theorem unrank_codeA (w : Fin 7640) (j : Fin 3) :
    unrankCw6 w (j.castLE (by decide)) = unrankA6 (codePair w).1 j := by
  simp only [unrankCw6, Fin.val_castLE, dif_pos j.isLt]
  rfl

private theorem unrank_codeB (w : Fin 7640) (j : Fin 4) :
    unrankCw6 w (j.natAdd 3) = unrankB6 (codePair w).2 j := by
  simp only [unrankCw6, Fin.val_natAdd, dif_neg (show ¬ 3 + j.val < 3 by omega), Nat.add_sub_cancel_left]
  rfl

private def sourceEquiv (lf : Fin 64) : LeafWord ≃ LeafClass × CodePair :=
  Equiv.prodCongr ((leafXor lf).trans classes) codePair

private theorem sourceEquiv_hit (lf : Fin 64) (p : LeafWord) :
    (sourceEquiv lf p).1.isLeft = true ↔ p.1 = lf := by
  rw [show (sourceEquiv lf p).1 = classes (leafXor lf p.1) from rfl, classes_same]
  constructor
  · intro h
    apply Fin.ext
    exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
  · intro h
    apply Fin.ext
    change p.1.val ^^^ lf.val = 0
    rw [h, Nat.xor_self]

private abbrev SplitDraw := CodePair ⊕ (Near × CodePair) ⊕ (Far × CodePair)

private def splitDraw : LeafClass × CodePair ≃ SplitDraw where
  toFun x := match x with
    | (.inl _, c) => .inl c
    | (.inr (.inl l), c) => .inr (.inl (l,c))
    | (.inr (.inr l), c) => .inr (.inr (l,c))
  invFun x := match x with
    | .inl c => (.inl 0,c)
    | .inr (.inl (l,c)) => (.inr (.inl l),c)
    | .inr (.inr (l,c)) => (.inr (.inr l),c)
  left_inv x := by
    rcases x with ⟨(i | i | i), c⟩
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl
    · rfl
  right_inv x := by rcases x with (a | a | a) <;> rfl

private def coordClass (cand : CodePair) (j : Fin 7) (src : SplitDraw) : Prop :=
  let p := splitDraw.symm src
  j.val = depth p.1 ∨ (j.val < depth p.1 ∧
    unrankCw6 (codePair.symm cand) j ≤ unrankCw6 (codePair.symm p.2) j)

instance (cand : CodePair) (j : Fin 7) (src : SplitDraw) :
    Decidable (coordClass cand j src) := by unfold coordClass; infer_instance

private abbrev coveredClass {ι : Type} (x : ι → SplitDraw) (c : CodePair) : Prop :=
  ∀ j, ∃ i, coordClass c j (x i)

private theorem exist_mergeSum {ι α β : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (x : s → α) (y : ↥sᶜ → β) (p : α ⊕ β → Prop) :
    (∃ i, p (mergeSum s x y i)) ↔ (∃ i, p (Sum.inl (x i))) ∨ ∃ i, p (Sum.inr (y i)) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i ∈ s
    · exact Or.inl ⟨⟨i,h⟩, by simpa [mergeSum,h] using hi⟩
    · exact Or.inr ⟨⟨i,Finset.mem_compl.mpr h⟩, by simpa [mergeSum,h] using hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨i, by simpa [mergeSum,i.2] using hi⟩
    · exact ⟨i, by simpa [mergeSum,Finset.mem_compl.mp i.2] using hi⟩

private abbrev TripleInput (S H L : Type) :=
  CodePair × (S → CodePair) × (H → Near × CodePair) × (L → Far × CodePair)

private abbrev BlockInput (a : Nat) (S D : Type) :=
  Fin a × (S → Fin a) × (D → Fin 7 × Fin a)

private def splitTriple (S H L : Type) : TripleInput S H L ≃
    BlockInput 20 (S ⊕ H) L × BlockInput 382 S H × (L → Fin 8 × CodeB) where
  toFun p :=
    ((p.1.1, Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1),
      fun i => ((p.2.2.2 i).1.1, (p.2.2.2 i).2.1)),
     (p.1.2, fun i => (p.2.1 i).2, fun i => ((p.2.2.1 i).1, (p.2.2.1 i).2.2)),
     fun i => ((p.2.2.2 i).1.2, (p.2.2.2 i).2.2))
  invFun p :=
    ((p.1.1,p.2.1.1), fun i => (p.1.2.1 (Sum.inl i), p.2.1.2.1 i),
      fun i => ((p.2.1.2.2 i).1,(p.1.2.1 (Sum.inr i),(p.2.1.2.2 i).2)),
      fun i => (((p.1.2.2 i).1,(p.2.2 i).1), (p.1.2.2 i).2,(p.2.2 i).2))
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext i
    cases i <;> rfl

private def tripleCovered {S H L : Type} (p : TripleInput S H L) : Prop :=
  ∀ j, (∃ i, coordClass p.1 j (.inl (p.2.1 i))) ∨
    (∃ i, coordClass p.1 j (.inr (.inl (p.2.2.1 i)))) ∨
    ∃ i, coordClass p.1 j (.inr (.inr (p.2.2.2 i)))

instance {S H L : Type} [Fintype S] [Fintype H] [Fintype L] (p : TripleInput S H L) :
    Decidable (tripleCovered p) := by unfold tripleCovered; infer_instance

theorem depth_bounds (z : Fin 7) : zone z < 3 := by unfold zone; split <;> (first | decide | split <;> decide)

private theorem tripleCovered_blocks {S H L : Type} (p : TripleInput S H L) :
    tripleCovered p ↔
      blockCovered zone unrankA6 ((splitTriple S H L p).1.1) ((splitTriple S H L p).1.2.1)
        ((splitTriple S H L p).1.2.2) ∧
      blockCovered zone unrankB6 ((splitTriple S H L p).2.1.1) ((splitTriple S H L p).2.1.2.1)
        ((splitTriple S H L p).2.1.2.2) := by
  have hA (j : Fin 3) : ((∃ i, coordClass p.1 (j.castLE (by decide)) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass p.1 (j.castLE (by decide)) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass p.1 (j.castLE (by decide)) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S ⊕ H, blockSame unrankA6 p.1.1
        (Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1) t) j) ∨
      ∃ t : L, blockOther zone unrankA6 p.1.1 ((p.2.2.2 t).1.1, (p.2.2.2 t).2.1) j := by
    simp only [coordClass, splitDraw, Equiv.coe_fn_symm_mk, depth, Fin.val_castLE,
      unrank_codeA, Equiv.apply_symm_apply, blockOther, blockSame, Sum.exists,
      Sum.elim_inl, Sum.elim_inr, show j.val ≠ 7 by omega, show j.val < 7 by omega,
      show ∀ z, j.val ≠ 3 + zone z by intro z; omega,
      show ∀ z, j.val < 3 + zone z by intro z; omega, false_or, true_and, or_assoc]
  have hB (j : Fin 4) : ((∃ i, coordClass p.1 (j.natAdd 3) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass p.1 (j.natAdd 3) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass p.1 (j.natAdd 3) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S, blockSame unrankB6 p.1.2 (p.2.1 t).2 j) ∨
      ∃ t : H, blockOther zone unrankB6 p.1.2 ((p.2.2.1 t).1, (p.2.2.1 t).2.2) j := by
    simp only [coordClass, splitDraw, Equiv.coe_fn_symm_mk, depth, Fin.val_natAdd,
      unrank_codeB, Equiv.apply_symm_apply, blockOther, blockSame, show 3 + j.val ≠ 7 by omega,
      show 3 + j.val < 7 by omega, Nat.add_left_cancel_iff, Nat.add_lt_add_iff_left,
      show ∀ z, 3 + j.val ≠ zone z by intro z; have := depth_bounds z; omega,
      show ∀ z, ¬ 3 + j.val < zone z by intro z; have := depth_bounds z; omega,
      false_or, true_and, false_and, exists_false, or_false]
  constructor
  · intro h
    exact ⟨fun j => (hA j).mp (h _), fun j => (hB j).mp (h _)⟩
  · rintro ⟨h₁,h₂⟩ j
    by_cases hj : j.val < 3
    · exact (hA ⟨j.val, hj⟩).mpr (h₁ _)
    · have he : (⟨j.val - 3, by omega⟩ : Fin 4).natAdd 3 = j := by
        apply Fin.ext
        simp
        omega
      exact he ▸ (hB ⟨j.val - 3, by omega⟩).mpr (h₂ _)

def blockRate {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (m v : Nat) : ℚ :=
  (blockCount depthOf exp m v : ℚ) / ((a : ℚ) ^ (m + 1) * (z : ℚ) ^ (m - v))

private theorem avg_triple {S H L : Type} [Fintype S] [Fintype H] [Fintype L]
    [DecidableEq S] [DecidableEq H] [DecidableEq L] :
    avg (fun p : TripleInput S H L => indic (tripleCovered p)) =
      blockRate zone unrankA6 (Fintype.card S + Fintype.card H + Fintype.card L) (Fintype.card S + Fintype.card H) *
        blockRate zone unrankB6 (Fintype.card S + Fintype.card H) (Fintype.card S) := by
  have he (p : TripleInput S H L) := (indic_iff (tripleCovered_blocks p)).trans (indic_and _ _)
  let F (a : BlockInput 20 (S ⊕ H) L) := indic (blockCovered zone unrankA6 a.1 a.2.1 a.2.2)
  let G (b : BlockInput 382 S H) := indic (blockCovered zone unrankB6 b.1 b.2.1 b.2.2)
  calc
    _ = avg (fun p : BlockInput 20 (S ⊕ H) L × BlockInput 382 S H × (L → Fin 8 × CodeB) =>
        F p.1 * G p.2.1) :=
      (avg_congr he).trans (avg_equiv (splitTriple S H L) (fun p => F p.1 * G p.2.1))
    _ = avg F * avg G := by
      rw [avg_prod]
      change (avg fun a => avg fun p : BlockInput 382 S H × (L → Fin 8 × CodeB) =>
        F a * G p.1) = _
      simp_rw [avg_prod (fun p : BlockInput 382 S H × (L → Fin 8 × CodeB) => _ * G p.1),
        avg_const, avg_mul, avg_mul_right]
    _ = _ := by
      unfold F G
      rw [block_count_avg zone unrankA6 (by decide), block_count_avg zone unrankB6 (by decide)]
      simp [blockRate, Fintype.card_sum]

private def coveredTwo {S O : Type} (c : CodePair) (s : S → CodePair)
    (o : O → (Near × CodePair) ⊕ (Far × CodePair)) : Prop :=
  ∀ j, (∃ i, coordClass c j (.inl (s i))) ∨ ∃ i, coordClass c j (.inr (o i))

instance {S O : Type} [Fintype S] [Fintype O] (c : CodePair) (s : S → CodePair)
    (o : O → (Near × CodePair) ⊕ (Far × CodePair)) :
    Decidable (coveredTwo c s o) := by unfold coveredTwo; infer_instance

private def mixedRate (m v : Nat) : ℚ :=
  ∑ b ∈ Finset.range (m - v + 1), binom (1 / 9) (m - v) b *
    blockRate zone unrankA6 m (v + b) * blockRate zone unrankB6 (v + b) v

private theorem avg_mixed {S O : Type} [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O] :
    avg (fun c : CodePair => avg (fun s : S → CodePair =>
      avg (fun o : O → (Near × CodePair) ⊕ (Far × CodePair) => indic (coveredTwo c s o)))) =
      mixedRate (Fintype.card S + Fintype.card O) (Fintype.card S) := by
  let G (c : CodePair) (s : S → CodePair) (b : Finset O) :=
    avg (fun x : (b → Near × CodePair) × (↥bᶜ → Far × CodePair) =>
      indic (tripleCovered (c,s,x.1,x.2)))
  have he (c : CodePair) (s : S → CodePair) :
      avg (fun o : O → (Near × CodePair) ⊕ (Far × CodePair) => indic (coveredTwo c s o)) =
        ∑ b : Finset O, (1 / 9 : ℚ) ^ b.card * (8 / 9 : ℚ) ^ (Fintype.card O - b.card) *
          G c s b := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h₁ : ((Fintype.card (Near × CodePair) : ℚ) /
        (Fintype.card (Near × CodePair) + Fintype.card (Far × CodePair))) = 1 / 9 := by
      norm_num [Fintype.card_prod]
    have h₂ : ((Fintype.card (Far × CodePair) : ℚ) /
        (Fintype.card (Near × CodePair) + Fintype.card (Far × CodePair))) = 8 / 9 := by
      norm_num [Fintype.card_prod]
    rw [h₁,h₂]
    congr 1
    apply avg_congr
    intro x
    apply indic_iff
    unfold coveredTwo tripleCovered
    exact forall_congr' (fun j => or_congr Iff.rfl (exist_mergeSum b x.1 x.2
      (fun p => coordClass c j (.inr p))))
  have hG (b : Finset O) : avg (fun c => avg (fun s => G c s b)) =
      blockRate zone unrankA6 (Fintype.card S + Fintype.card O) (Fintype.card S + b.card) *
        blockRate zone unrankB6 (Fintype.card S + b.card) (Fintype.card S) := by
    have hc : Fintype.card S + b.card + (Fintype.card O - b.card) =
        Fintype.card S + Fintype.card O := by have := Finset.card_le_univ b; omega
    rw [← hc]
    have h := avg_triple (S := S) (H := b) (L := ↥bᶜ)
    simp only [Fintype.card_coe, Finset.card_compl] at h
    rw [← h]
    exact (avg_congr (fun c : CodePair => (avg_prod (fun p : (S → CodePair) × (b → Near × CodePair) ×
      (↥bᶜ → Far × CodePair) => indic (tripleCovered (c,p.1,p.2.1,p.2.2)))).symm)).trans
      (avg_prod (fun p : TripleInput S b ↥bᶜ => indic (tripleCovered p))).symm
  rw [avg_congr (fun c => avg_congr (he c))]
  simp only [avg_sum, avg_mul, hG]
  rw [sum_card_sets (fun k =>
    (1 / 9 : ℚ) ^ k * (8 / 9 : ℚ) ^ (Fintype.card O - k) *
      (blockRate zone unrankA6 (Fintype.card S + Fintype.card O) (Fintype.card S + k) *
        blockRate zone unrankB6 (Fintype.card S + k) (Fintype.card S)))]
  unfold mixedRate
  rw [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binom
  rw [show (1 : ℚ) - 1 / 9 = 8 / 9 by norm_num]
  ring

private theorem activeMass_eq {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64)
    (v : Nat) (hv : v ≤ Fintype.card ι) :
    activeMass (ι := ι) lf v = binom (1 / 64) (Fintype.card ι) v * mixedRate (Fintype.card ι) v := by
  let E := (sourceEquiv lf).trans splitDraw
  have hh (p : LeafWord) : (E p).isLeft = true ↔ p.1 = lf := by
    rw [← sourceEquiv_hit]
    rcases h : sourceEquiv lf p with ⟨l,c⟩
    rcases l with (l | l | l) <;> simp [E, h, splitDraw]
  let F (c : CodePair) (x : ι → SplitDraw) :=
    indic (coveredClass x c) * indic ((hitSet (fun p : SplitDraw => p.isLeft = true) x).card = v)
  have he (p : RoundDraw ι) : coversRound Finset.univ lf p ↔
      coveredClass (fun i => E (p.1 i)) (codePair p.2) := by
    unfold coversRound
    simp only [Finset.mem_univ, true_and]
    refine forall_congr' fun j => exists_congr fun i => ?_
    simpa [coordClass, E, sourceEquiv] using leaf_class_coverage lf (p.1 i).1 p.2 (p.1 i).2 j
  have hcard (x : ι → LeafWord) :
      leafHits lf x = hitSet (fun p : SplitDraw => p.isLeft = true) (fun i => E (x i)) := by
    ext i
    simp only [leafHits, mem_hitSet, hh]
  have hprep : activeMass (ι := ι) lf v = avg (fun c : CodePair => avg (F c)) := by
    unfold activeMass
    let e := Equiv.prodCongr codePair (Equiv.piCongrRight (fun _ : ι => E))
    calc
      _ = avg (fun p : Fin 7640 × (ι → LeafWord) => F (codePair p.1) (fun i => E (p.2 i))) := by
        rw [← avg_equiv (Equiv.prodComm _ _)]
        exact avg_congr (fun p => congrArg₂ (· * ·) (indic_iff (he (p.2,p.1)))
          (indic_iff (by change (leafHits lf p.2).card = v ↔ _; rw [hcard])))
      _ = _ := (avg_equiv e (fun p => F p.1 p.2)).trans (avg_prod _)
  rw [hprep]
  let W (s : Finset ι) (c : CodePair) := avg (fun xy :
      (s → CodePair) × (↥sᶜ → (Near × CodePair) ⊕ (Far × CodePair)) =>
        indic (coveredTwo c xy.1 xy.2))
  have hs (c : CodePair) : avg (F c) =
      ∑ s : Finset ι, (1 / 64 : ℚ) ^ s.card * (63 / 64 : ℚ) ^ (Fintype.card ι - s.card) *
        (indic (s.card = v) * W s c) := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₁ : ((Fintype.card CodePair : ℚ) /
        (Fintype.card CodePair + Fintype.card ((Near × CodePair) ⊕ (Far × CodePair)))) = 1 / 64 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    have h₂ : ((Fintype.card ((Near × CodePair) ⊕ (Far × CodePair)) : ℚ) /
        (Fintype.card CodePair + Fintype.card ((Near × CodePair) ⊕ (Far × CodePair)))) = 63 / 64 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    rw [h₁,h₂]
    congr 1
    rw [← avg_mul]
    refine avg_congr fun xy => ?_
    have hhit :
        hitSet (fun p : SplitDraw => p.isLeft = true) (mergeSum s xy.1 xy.2) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [mergeSum, hi]
    unfold F
    rw [hhit, mul_comm]
    congr 1
    exact indic_iff (forall_congr' (fun j => exist_mergeSum s xy.1 xy.2 (coordClass c j)))
  have hW (s : Finset ι) :
      avg (W s) = mixedRate (Fintype.card ι) s.card := by
    have hc : s.card + (Fintype.card ι - s.card) = Fintype.card ι :=
      Nat.add_sub_of_le (Finset.card_le_univ s)
    have h := avg_mixed (S := s) (O := ↥sᶜ)
    simp only [Fintype.card_coe, Finset.card_compl, hc] at h
    calc
      _ = avg (fun c : CodePair => avg (fun s' : s → CodePair => avg (fun o =>
        indic (coveredTwo c s' o)))) :=
        avg_congr (fun c => avg_prod (fun xy => indic (coveredTwo c xy.1 xy.2)))
      _ = _ := h
  rw [avg_congr hs, avg_sum]
  simp only [avg_mul, hW]
  rw [sum_card_sets (fun k =>
    (1 / 64 : ℚ) ^ k * (63 / 64 : ℚ) ^ (Fintype.card ι - k) *
      (indic (k = v) * mixedRate (Fintype.card ι) k))]
  rw [Finset.sum_eq_single v]
  · unfold binom
    rw [show (1 : ℚ) - 1 / 64 = 63 / 64 by norm_num]
    simp only [indic, if_true, one_mul]
    ring
  · intro k _ h
    simp [indic, h]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))).elim


/-! ## The 32-leaf final round -/

abbrev LeafWord5 := Fin 32 × Fin 3150

abbrev RoundDraw5 (ι : Type) := (ι → LeafWord5) × Fin 3150

def coversRound5 {ι : Type} (s : Finset ι) (lf : Fin 32) (x : RoundDraw5 ι) : Prop :=
  ∀ j, ∃ i ∈ s, bgsCoord5CoveredBy lf x.2 j (x.1 i).1 (x.1 i).2

instance {ι : Type} (s : Finset ι) (lf : Fin 32) (x : RoundDraw5 ι) :
    Decidable (coversRound5 s lf x) := by
  unfold coversRound5
  infer_instance

def leafHits5 {ι : Type} [Fintype ι] (lf : Fin 32) (f : ι → LeafWord5) : Finset ι :=
  hitSet (fun w : LeafWord5 => w.1 = lf) f

theorem coversRound5_hasHit {ι : Type} [Fintype ι] (s : Finset ι) (lf : Fin 32)
    (x : RoundDraw5 ι) (h : coversRound5 s lf x) : ∃ i ∈ s, i ∈ leafHits5 lf x.1 := by
  obtain ⟨i, hi, hc⟩ := h (5 : Fin 6)
  refine ⟨i, hi, (mem_hitSet _ _ _).mpr ?_⟩
  exact (show (x.1 i).1 = lf ∧ _ from hc).1

noncomputable def activeMass5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) (v : Nat) : ℚ :=
  avg (fun x : RoundDraw5 ι =>
    indic (coversRound5 Finset.univ lf x) * indic ((leafHits5 lf x.1).card = v))

private abbrev CodeA5 := Fin 35
private abbrev CodeB5 := Fin 90
private abbrev CodePair5 := CodeA5 × CodeB5
private abbrev Near5 := Fin 3
private abbrev Far5 := Fin 7 × Fin 4
private abbrev LeafClass5 := Fin 1 ⊕ Near5 ⊕ Far5

private def classes5 : Fin 32 ≃ LeafClass5 :=
  (finSumFinEquiv (m := 1) (n := 31)).symm.trans <| Equiv.sumCongr (Equiv.refl _) <|
    (finSumFinEquiv (m := 3) (n := 28)).symm.trans <|
      Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv (m := 7) (n := 4)).symm

private def leafXor5 (lf : Fin 32) : Fin 32 ≃ Fin 32 where
  toFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 5) x.isLt lf.isLt⟩
  invFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 5) x.isLt lf.isLt⟩
  left_inv x := Fin.ext (by simp [Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [Nat.xor_assoc])

private def depth5 : LeafClass5 → Nat
  | .inl _ => 6
  | .inr (.inl r) => 3 + nearZone5 r
  | .inr (.inr r) => zone r.1

private def relativeCovered5 (r : Fin 32) (j : Fin 6) (compare : Bool) : Prop :=
  if j.val = 5 then r = 0 ∧ compare = true
  else
    (r.val / 2 ^ (4 - j.val) = 0 ∧ compare = true) ∨ r.val / 2 ^ (4 - j.val) = 1

instance (r : Fin 32) (j : Fin 6) (compare : Bool) :
    Decidable (relativeCovered5 r j compare) := by unfold relativeCovered5; infer_instance

private theorem relativeCovered_depth5 (r : Fin 32) (j : Fin 6) (b : Bool) :
    relativeCovered5 r j b ↔ j.val = depth5 (classes5 r) ∨ (j.val < depth5 (classes5 r) ∧ b = true) := by
  revert r j b
  decide

private theorem classes_same5 (r : Fin 32) : (classes5 r).isLeft = true ↔ r = 0 := by
  revert r
  decide

private theorem leaf_class_coverage5 (cand src : Fin 32) (cc sc : Fin 3150) (j : Fin 6) :
    bgsCoord5CoveredBy cand cc j src sc ↔
      j.val = depth5 (classes5 (leafXor5 cand src)) ∨
        (j.val < depth5 (classes5 (leafXor5 cand src)) ∧ unrankCw5 cc j ≤ unrankCw5 sc j) := by
  have he := relativeCovered_depth5 (leafXor5 cand src) j (decide (unrankCw5 cc j ≤ unrankCw5 sc j))
  simp only [decide_eq_true_eq] at he
  rw [← he]
  unfold bgsCoord5CoveredBy relativeCovered5
  by_cases hj : j.val = 5
  · rw [if_pos hj, if_pos hj, decide_eq_true_eq]
    have hn : leafXor5 cand src = 0 ↔ src = cand := by
      constructor
      · intro h
        apply Fin.ext
        exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
      · intro h
        subst src
        apply Fin.ext
        exact Nat.xor_self _
    rw [hn]
  · rw [if_neg hj, if_neg hj, decide_eq_true_eq]
    dsimp only [leafXor5, Equiv.coe_fn_mk]
    rw [show (src.val ^^^ cand.val) / 2 ^ (4 - j.val) =
        src.val / 2 ^ (4 - j.val) ^^^ (cand.val / 2 ^ (4 - j.val)) by
      simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib],
      xor_eq_iff _ _ 0, xor_eq_iff _ _ 1, Nat.zero_xor, Nat.xor_comm 1]

private def codePair5 : Fin 3150 ≃ CodePair5 := (finProdFinEquiv (m := 35) (n := 90)).symm

private theorem unrank_codeA5 (w : Fin 3150) (j : Fin 3) :
    unrankCw5 w (j.castLE (by decide)) = unrankA5 (codePair5 w).1 j := by
  simp only [unrankCw5, Fin.val_castLE, dif_pos j.isLt]
  rfl

private theorem unrank_codeB5 (w : Fin 3150) (j : Fin 3) :
    unrankCw5 w (j.natAdd 3) = unrankB5 (codePair5 w).2 j := by
  simp only [unrankCw5, Fin.val_natAdd, dif_neg (show ¬ 3 + j.val < 3 by omega), Nat.add_sub_cancel_left]
  rfl

private def sourceEquiv5 (lf : Fin 32) : LeafWord5 ≃ LeafClass5 × CodePair5 :=
  Equiv.prodCongr ((leafXor5 lf).trans classes5) codePair5

private theorem sourceEquiv_hit5 (lf : Fin 32) (p : LeafWord5) :
    (sourceEquiv5 lf p).1.isLeft = true ↔ p.1 = lf := by
  rw [show (sourceEquiv5 lf p).1 = classes5 (leafXor5 lf p.1) from rfl, classes_same5]
  constructor
  · intro h
    apply Fin.ext
    exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
  · intro h
    apply Fin.ext
    change p.1.val ^^^ lf.val = 0
    rw [h, Nat.xor_self]

private abbrev SplitDraw5 := CodePair5 ⊕ (Near5 × CodePair5) ⊕ (Far5 × CodePair5)

private def splitDraw5 : LeafClass5 × CodePair5 ≃ SplitDraw5 where
  toFun x := match x with
    | (.inl _, c) => .inl c
    | (.inr (.inl l), c) => .inr (.inl (l,c))
    | (.inr (.inr l), c) => .inr (.inr (l,c))
  invFun x := match x with
    | .inl c => (.inl 0,c)
    | .inr (.inl (l,c)) => (.inr (.inl l),c)
    | .inr (.inr (l,c)) => (.inr (.inr l),c)
  left_inv x := by
    rcases x with ⟨(i | i | i), c⟩
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl
    · rfl
  right_inv x := by rcases x with (a | a | a) <;> rfl

private def coordClass5 (cand : CodePair5) (j : Fin 6) (src : SplitDraw5) : Prop :=
  let p := splitDraw5.symm src
  j.val = depth5 p.1 ∨ (j.val < depth5 p.1 ∧
    unrankCw5 (codePair5.symm cand) j ≤ unrankCw5 (codePair5.symm p.2) j)

instance (cand : CodePair5) (j : Fin 6) (src : SplitDraw5) :
    Decidable (coordClass5 cand j src) := by unfold coordClass5; infer_instance

private abbrev coveredClass5 {ι : Type} (x : ι → SplitDraw5) (c : CodePair5) : Prop :=
  ∀ j, ∃ i, coordClass5 c j (x i)

private abbrev TripleInput5 (S H L : Type) :=
  CodePair5 × (S → CodePair5) × (H → Near5 × CodePair5) × (L → Far5 × CodePair5)

private abbrev BlockInput5 (a z : Nat) (S D : Type) :=
  Fin a × (S → Fin a) × (D → Fin z × Fin a)

private def splitTriple5 (S H L : Type) : TripleInput5 S H L ≃
    BlockInput5 35 7 (S ⊕ H) L × BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) where
  toFun p :=
    ((p.1.1, Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1),
      fun i => ((p.2.2.2 i).1.1, (p.2.2.2 i).2.1)),
     (p.1.2, fun i => (p.2.1 i).2, fun i => ((p.2.2.1 i).1, (p.2.2.1 i).2.2)),
     fun i => ((p.2.2.2 i).1.2, (p.2.2.2 i).2.2))
  invFun p :=
    ((p.1.1,p.2.1.1), fun i => (p.1.2.1 (Sum.inl i), p.2.1.2.1 i),
      fun i => ((p.2.1.2.2 i).1,(p.1.2.1 (Sum.inr i),(p.2.1.2.2 i).2)),
      fun i => (((p.1.2.2 i).1,(p.2.2 i).1), (p.1.2.2 i).2,(p.2.2 i).2))
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext i
    cases i <;> rfl

private def tripleCovered5 {S H L : Type} (p : TripleInput5 S H L) : Prop :=
  ∀ j, (∃ i, coordClass5 p.1 j (.inl (p.2.1 i))) ∨
    (∃ i, coordClass5 p.1 j (.inr (.inl (p.2.2.1 i)))) ∨
    ∃ i, coordClass5 p.1 j (.inr (.inr (p.2.2.2 i)))

instance {S H L : Type} [Fintype S] [Fintype H] [Fintype L] (p : TripleInput5 S H L) :
    Decidable (tripleCovered5 p) := by unfold tripleCovered5; infer_instance

private theorem depth_bounds5 (z : Fin 7) : zone z < 3 := by unfold zone; split <;> (first | decide | split <;> decide)

private theorem tripleCovered_blocks5 {S H L : Type} (p : TripleInput5 S H L) :
    tripleCovered5 p ↔
      blockCovered zone unrankA5 ((splitTriple5 S H L p).1.1) ((splitTriple5 S H L p).1.2.1)
        ((splitTriple5 S H L p).1.2.2) ∧
      blockCovered nearZone5 unrankB5 ((splitTriple5 S H L p).2.1.1) ((splitTriple5 S H L p).2.1.2.1)
        ((splitTriple5 S H L p).2.1.2.2) := by
  have hA (j : Fin 3) : ((∃ i, coordClass5 p.1 (j.castLE (by decide)) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass5 p.1 (j.castLE (by decide)) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass5 p.1 (j.castLE (by decide)) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S ⊕ H, blockSame unrankA5 p.1.1
        (Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1) t) j) ∨
      ∃ t : L, blockOther zone unrankA5 p.1.1 ((p.2.2.2 t).1.1, (p.2.2.2 t).2.1) j := by
    simp only [coordClass5, splitDraw5, Equiv.coe_fn_symm_mk, depth5, Fin.val_castLE,
      unrank_codeA5, Equiv.apply_symm_apply, blockOther, blockSame, Sum.exists,
      Sum.elim_inl, Sum.elim_inr, show j.val ≠ 6 by omega, show j.val < 6 by omega,
      show ∀ z, j.val ≠ 3 + nearZone5 z by intro z; omega,
      show ∀ z, j.val < 3 + nearZone5 z by intro z; omega, false_or, true_and, or_assoc]
  have hB (j : Fin 3) : ((∃ i, coordClass5 p.1 (j.natAdd 3) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass5 p.1 (j.natAdd 3) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass5 p.1 (j.natAdd 3) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S, blockSame unrankB5 p.1.2 (p.2.1 t).2 j) ∨
      ∃ t : H, blockOther nearZone5 unrankB5 p.1.2 ((p.2.2.1 t).1, (p.2.2.1 t).2.2) j := by
    simp only [coordClass5, splitDraw5, Equiv.coe_fn_symm_mk, depth5, Fin.val_natAdd,
      unrank_codeB5, Equiv.apply_symm_apply, blockOther, blockSame, show 3 + j.val ≠ 6 by omega,
      show 3 + j.val < 6 by omega, Nat.add_left_cancel_iff, Nat.add_lt_add_iff_left,
      show ∀ z, 3 + j.val ≠ zone z by intro z; have := depth_bounds5 z; omega,
      show ∀ z, ¬ 3 + j.val < zone z by intro z; have := depth_bounds5 z; omega,
      false_or, true_and, false_and, exists_false, or_false]
  constructor
  · intro h
    exact ⟨fun j => (hA j).mp (h _), fun j => (hB j).mp (h _)⟩
  · rintro ⟨h₁,h₂⟩ j
    by_cases hj : j.val < 3
    · exact (hA ⟨j.val, hj⟩).mpr (h₁ _)
    · have he : (⟨j.val - 3, by omega⟩ : Fin 3).natAdd 3 = j := by
        apply Fin.ext
        simp
        omega
      exact he ▸ (hB ⟨j.val - 3, by omega⟩).mpr (h₂ _)

private theorem avg_triple5 {S H L : Type} [Fintype S] [Fintype H] [Fintype L]
    [DecidableEq S] [DecidableEq H] [DecidableEq L] :
    avg (fun p : TripleInput5 S H L => indic (tripleCovered5 p)) =
      blockRate zone unrankA5 (Fintype.card S + Fintype.card H + Fintype.card L) (Fintype.card S + Fintype.card H) *
        blockRate nearZone5 unrankB5 (Fintype.card S + Fintype.card H) (Fintype.card S) := by
  have he (p : TripleInput5 S H L) := (indic_iff (tripleCovered_blocks5 p)).trans (indic_and _ _)
  let F (a : BlockInput5 35 7 (S ⊕ H) L) := indic (blockCovered zone unrankA5 a.1 a.2.1 a.2.2)
  let G (b : BlockInput5 90 3 S H) := indic (blockCovered nearZone5 unrankB5 b.1 b.2.1 b.2.2)
  calc
    _ = avg (fun p : BlockInput5 35 7 (S ⊕ H) L × BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) =>
        F p.1 * G p.2.1) :=
      (avg_congr he).trans (avg_equiv (splitTriple5 S H L) (fun p => F p.1 * G p.2.1))
    _ = avg F * avg G := by
      rw [avg_prod]
      change (avg fun a => avg fun p : BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) =>
        F a * G p.1) = _
      simp_rw [avg_prod (fun p : BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) => _ * G p.1),
        avg_const, avg_mul, avg_mul_right]
    _ = _ := by
      unfold F G
      rw [block_count_avg zone unrankA5 (by decide), block_count_avg nearZone5 unrankB5 (by decide)]
      simp [blockRate, Fintype.card_sum]

private def coveredTwo5 {S O : Type} (c : CodePair5) (s : S → CodePair5)
    (o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5)) : Prop :=
  ∀ j, (∃ i, coordClass5 c j (.inl (s i))) ∨ ∃ i, coordClass5 c j (.inr (o i))

instance {S O : Type} [Fintype S] [Fintype O] (c : CodePair5) (s : S → CodePair5)
    (o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5)) :
    Decidable (coveredTwo5 c s o) := by unfold coveredTwo5; infer_instance

def mixedRate5 (m v : Nat) : ℚ :=
  ∑ b ∈ Finset.range (m - v + 1), binom (3 / 31) (m - v) b *
    blockRate zone unrankA5 m (v + b) * blockRate nearZone5 unrankB5 (v + b) v

private theorem avg_mixed5 {S O : Type} [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O] :
    avg (fun c : CodePair5 => avg (fun s : S → CodePair5 =>
      avg (fun o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5) => indic (coveredTwo5 c s o)))) =
      mixedRate5 (Fintype.card S + Fintype.card O) (Fintype.card S) := by
  let G (c : CodePair5) (s : S → CodePair5) (b : Finset O) :=
    avg (fun x : (b → Near5 × CodePair5) × (↥bᶜ → Far5 × CodePair5) =>
      indic (tripleCovered5 (c,s,x.1,x.2)))
  have he (c : CodePair5) (s : S → CodePair5) :
      avg (fun o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5) => indic (coveredTwo5 c s o)) =
        ∑ b : Finset O, (3 / 31 : ℚ) ^ b.card * (28 / 31 : ℚ) ^ (Fintype.card O - b.card) *
          G c s b := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h₁ : ((Fintype.card (Near5 × CodePair5) : ℚ) /
        (Fintype.card (Near5 × CodePair5) + Fintype.card (Far5 × CodePair5))) = 3 / 31 := by
      norm_num [Fintype.card_prod]
    have h₂ : ((Fintype.card (Far5 × CodePair5) : ℚ) /
        (Fintype.card (Near5 × CodePair5) + Fintype.card (Far5 × CodePair5))) = 28 / 31 := by
      norm_num [Fintype.card_prod]
    rw [h₁,h₂]
    congr 1
    apply avg_congr
    intro x
    apply indic_iff
    unfold coveredTwo5 tripleCovered5
    exact forall_congr' (fun j => or_congr Iff.rfl (exist_mergeSum b x.1 x.2
      (fun p => coordClass5 c j (.inr p))))
  have hG (b : Finset O) : avg (fun c => avg (fun s => G c s b)) =
      blockRate zone unrankA5 (Fintype.card S + Fintype.card O) (Fintype.card S + b.card) *
        blockRate nearZone5 unrankB5 (Fintype.card S + b.card) (Fintype.card S) := by
    have hc : Fintype.card S + b.card + (Fintype.card O - b.card) =
        Fintype.card S + Fintype.card O := by have := Finset.card_le_univ b; omega
    rw [← hc]
    have h := avg_triple5 (S := S) (H := b) (L := ↥bᶜ)
    simp only [Fintype.card_coe, Finset.card_compl] at h
    rw [← h]
    exact (avg_congr (fun c : CodePair5 => (avg_prod (fun p : (S → CodePair5) × (b → Near5 × CodePair5) ×
      (↥bᶜ → Far5 × CodePair5) => indic (tripleCovered5 (c,p.1,p.2.1,p.2.2)))).symm)).trans
      (avg_prod (fun p : TripleInput5 S b ↥bᶜ => indic (tripleCovered5 p))).symm
  rw [avg_congr (fun c => avg_congr (he c))]
  simp only [avg_sum, avg_mul, hG]
  rw [sum_card_sets (fun k =>
    (3 / 31 : ℚ) ^ k * (28 / 31 : ℚ) ^ (Fintype.card O - k) *
      (blockRate zone unrankA5 (Fintype.card S + Fintype.card O) (Fintype.card S + k) *
        blockRate nearZone5 unrankB5 (Fintype.card S + k) (Fintype.card S)))]
  unfold mixedRate5
  rw [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binom
  rw [show (1 : ℚ) - 3 / 31 = 28 / 31 by norm_num]
  ring

theorem activeMass_eq5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32)
    (v : Nat) (hv : v ≤ Fintype.card ι) :
    activeMass5 (ι := ι) lf v = binom (1 / 32) (Fintype.card ι) v * mixedRate5 (Fintype.card ι) v := by
  let E := (sourceEquiv5 lf).trans splitDraw5
  have hh (p : LeafWord5) : (E p).isLeft = true ↔ p.1 = lf := by
    rw [← sourceEquiv_hit5]
    rcases h : sourceEquiv5 lf p with ⟨l,c⟩
    rcases l with (l | l | l) <;> simp [E, h, splitDraw5]
  let F (c : CodePair5) (x : ι → SplitDraw5) :=
    indic (coveredClass5 x c) * indic ((hitSet (fun p : SplitDraw5 => p.isLeft = true) x).card = v)
  have he (p : RoundDraw5 ι) : coversRound5 Finset.univ lf p ↔
      coveredClass5 (fun i => E (p.1 i)) (codePair5 p.2) := by
    unfold coversRound5
    simp only [Finset.mem_univ, true_and]
    refine forall_congr' fun j => exists_congr fun i => ?_
    simpa [coordClass5, E, sourceEquiv5] using leaf_class_coverage5 lf (p.1 i).1 p.2 (p.1 i).2 j
  have hcard (x : ι → LeafWord5) :
      leafHits5 lf x = hitSet (fun p : SplitDraw5 => p.isLeft = true) (fun i => E (x i)) := by
    ext i
    simp only [leafHits5, mem_hitSet, hh]
  have hprep : activeMass5 (ι := ι) lf v = avg (fun c : CodePair5 => avg (F c)) := by
    unfold activeMass5
    let e := Equiv.prodCongr codePair5 (Equiv.piCongrRight (fun _ : ι => E))
    calc
      _ = avg (fun p : Fin 3150 × (ι → LeafWord5) => F (codePair5 p.1) (fun i => E (p.2 i))) := by
        rw [← avg_equiv (Equiv.prodComm _ _)]
        exact avg_congr (fun p => congrArg₂ (· * ·) (indic_iff (he (p.2,p.1)))
          (indic_iff (by change (leafHits5 lf p.2).card = v ↔ _; rw [hcard])))
      _ = _ := (avg_equiv e (fun p => F p.1 p.2)).trans (avg_prod _)
  rw [hprep]
  let W (s : Finset ι) (c : CodePair5) := avg (fun xy :
      (s → CodePair5) × (↥sᶜ → (Near5 × CodePair5) ⊕ (Far5 × CodePair5)) =>
        indic (coveredTwo5 c xy.1 xy.2))
  have hs (c : CodePair5) : avg (F c) =
      ∑ s : Finset ι, (1 / 32 : ℚ) ^ s.card * (31 / 32 : ℚ) ^ (Fintype.card ι - s.card) *
        (indic (s.card = v) * W s c) := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₁ : ((Fintype.card CodePair5 : ℚ) /
        (Fintype.card CodePair5 + Fintype.card ((Near5 × CodePair5) ⊕ (Far5 × CodePair5)))) = 1 / 32 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    have h₂ : ((Fintype.card ((Near5 × CodePair5) ⊕ (Far5 × CodePair5)) : ℚ) /
        (Fintype.card CodePair5 + Fintype.card ((Near5 × CodePair5) ⊕ (Far5 × CodePair5)))) = 31 / 32 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    rw [h₁,h₂]
    congr 1
    rw [← avg_mul]
    refine avg_congr fun xy => ?_
    have hhit :
        hitSet (fun p : SplitDraw5 => p.isLeft = true) (mergeSum s xy.1 xy.2) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [mergeSum, hi]
    unfold F
    rw [hhit, mul_comm]
    congr 1
    exact indic_iff (forall_congr' (fun j => exist_mergeSum s xy.1 xy.2 (coordClass5 c j)))
  have hW (s : Finset ι) :
      avg (W s) = mixedRate5 (Fintype.card ι) s.card := by
    have hc : s.card + (Fintype.card ι - s.card) = Fintype.card ι :=
      Nat.add_sub_of_le (Finset.card_le_univ s)
    have h := avg_mixed5 (S := s) (O := ↥sᶜ)
    simp only [Fintype.card_coe, Finset.card_compl, hc] at h
    calc
      _ = avg (fun c : CodePair5 => avg (fun s' : s → CodePair5 => avg (fun o =>
        indic (coveredTwo5 c s' o)))) :=
        avg_congr (fun c => avg_prod (fun xy => indic (coveredTwo5 c xy.1 xy.2)))
      _ = _ := h
  rw [avg_congr hs, avg_sum]
  simp only [avg_mul, hW]
  rw [sum_card_sets (fun k =>
    (1 / 32 : ℚ) ^ k * (31 / 32 : ℚ) ^ (Fintype.card ι - k) *
      (indic (k = v) * mixedRate5 (Fintype.card ι) k))]
  rw [Finset.sum_eq_single v]
  · unfold binom
    rw [show (1 : ℚ) - 1 / 32 = 31 / 32 by norm_num]
    simp only [indic, if_true, one_mul]
    ring
  · intro k _ h
    simp [indic, h]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))).elim

def areaCounts : Array Nat := #[
  20, 18932, 2290, 4081628, 606652, 74462, 694108502, 105747120, 14803856, 1870294,
  108937788896, 16536775534, 2383308836, 329517460, 42615230,
  16459460957222, 2478022630500, 359465676374, 50970136176, 7041640832, 926756590]

def guardCounts : Array Nat := #[
  382, 37738543, 8253486, 208556839657, 46104775955, 6772828888, 759035186938303,
  165452015072485, 26643554517577, 3660801324570, 2421821204784209353,
  514046886201939143, 84682468288875115, 12558074586029639, 1704751622965432,
  7278250890667717938223, 1507351031721292274989, 248698266797334997465,
  37772752797983864665, 5443373464740731713, 739747773524613906]

def countAt (table : Array Nat) (m v : Nat) : Nat :=
  table.getD (m * (m - 1) / 2 + (v - 1)) 0

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_eq (n : Nat) (f : Nat → Nat) :
    sumNat n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

def fastChoose (n k : Nat) : Nat := n.descFactorial k / k.factorial

theorem fastChoose_eq (n k : Nat) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def roundWays (m v : Nat) : Nat :=
  if v = 0 then 0 else
    fastChoose m v * sumNat (m - v + 1) (fun b =>
      fastChoose (m - v) b * countAt areaCounts m (v + b) * countAt guardCounts (v + b) v *
        (8 * 382) ^ (m - v - b))


def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

theorem div_le_ceilDiv (n d : Nat) (hd : 0 < d) :
    (n : ℚ) / d ≤ ceilDiv n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast (show n ≤ ceilDiv n d * d by
    have h := Nat.mod_add_div (n + d - 1) d
    have hl := Nat.mod_lt (n + d - 1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega)

def smoothNat (b : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => f i
  | n + 1, i => b * smoothNat b f n i + smoothNat b f n (i + 1)

def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by cases n <;> rfl

def pack (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + B * pack B n (fun i => f (i + 1))

def lane (B x i : Nat) : Nat := x / B ^ i % B

def packedSmooth (B b : Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => withNat (packedSmooth B b x n) fun p => b * p + p / B

theorem pack_add (B n : Nat) (f g : Nat → Nat) :
    pack B n (fun i => f i + g i) = pack B n f + pack B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ih]; ring

private theorem pack_mul (B n b : Nat) (f : Nat → Nat) :
    pack B n (fun i => b * f i) = b * pack B n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ih]; ring

theorem pack_last (B n : Nat) (f : Nat → Nat) :
    pack B (n + 1) f = pack B n f + B ^ n * f n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    conv_lhs => rw [pack, ih]
    rw [pack, pow_succ]
    ring

theorem pack_congr (B n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    pack B n f = pack B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, h 0 (Nat.zero_lt_succ n), ih _ _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem pack_lane (B n : Nat) (f : Nat → Nat) (hB : 0 < B) (hf : ∀ i < n, f i < B)
    (i : Nat) (hi : i < n) :
    lane B (pack B n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [lane, pack, pow_zero, Nat.div_one, Nat.mul_comm B, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ n))
    | succ i =>
      have hdiv : pack B (n + 1) f / B = pack B n (fun i => f (i + 1)) := by
        rw [pack, Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      rw [lane, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih _ (fun j hj => hf (j + 1) (by omega)) i (by omega)

def laneBase (q : Nat) : Nat := 2 ^ (130 + 6 * q)

private theorem laneBase_pos (q : Nat) : 0 < laneBase q := by unfold laneBase; positivity

private theorem smoothNat_zero (b q : Nat) (f : Nat → Nat) (hf : ∀ i, q < i → f i = 0)
    (n i : Nat) (hi : q < i) : smoothNat b f n i = 0 := by
  induction n generalizing i with
  | zero => exact hf i hi
  | succ n ih => simp [smoothNat, ih i hi, ih (i + 1) (by omega)]

private theorem smoothNat_bound (b c : Nat) (f : Nat → Nat) (hf : ∀ i, f i ≤ c) (n i : Nat) :
    smoothNat b f n i ≤ c * (b + 1) ^ n := by
  induction n generalizing i with
  | zero => simpa [smoothNat] using hf i
  | succ n ih =>
    rw [smoothNat, pow_succ]
    calc
      _ ≤ b * (c * (b + 1) ^ n) + c * (b + 1) ^ n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (ih _)
      _ = _ := by ring

private theorem packedSmooth_eq (B b q : Nat) (f : Nat → Nat) (n : Nat)
    (hB : 0 < B) (hf : ∀ i, q < i → f i = 0)
    (hc : ∀ r ≤ n, ∀ i, smoothNat b f r i < B) :
    packedSmooth B b (pack B (q + 1) f) n = pack B (q + 1) (smoothNat b f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packedSmooth, withNat_eq, ih (fun r hr => hc r (Nat.le_succ_of_le hr))]
    have hdiv : pack B (q + 1) (smoothNat b f n) / B =
        pack B (q + 1) (fun i => smoothNat b f n (i + 1)) := by
      conv_lhs => rw [pack, Nat.mul_comm B, Nat.add_mul_div_right _ _ hB,
        Nat.div_eq_of_lt (hc n (Nat.le_succ n) 0), zero_add]
      rw [pack_last B q (fun i => smoothNat b f n (i + 1)), smoothNat_zero b q f hf n (q+1) (by omega),
        mul_zero, add_zero]
    rw [hdiv, ← pack_mul, ← pack_add]
    rfl

theorem scaledDen_pos : 0 < scaledDen := by unfold scaledDen; decide

private theorem smooth_fits (q b : Nat) (hb : b + 1 ≤ 64) (f : Nat → Nat)
    (hf : ∀ i, f i ≤ scaledDen) (r : Nat) (hr : r ≤ q) (i : Nat) :
    smoothNat b f r i < laneBase q := by
  apply (smoothNat_bound b scaledDen f hf r i).trans_lt
  calc
    _ ≤ scaledDen * 64 ^ q := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hb r).trans (Nat.pow_le_pow_right (by decide : 0 < 64) hr))
    _ = 2 ^ (128 + 6 * q) := by
      rw [scaledDen, pow_add, pow_mul]
      rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

private def padded (q : Nat) (f : Nat → Nat) (i : Nat) : Nat := if i ≤ q then f i else 0

private theorem pack_padded (B q : Nat) (f : Nat → Nat) :
    pack B (q + 1) (padded q f) = pack B (q + 1) f :=
  pack_congr _ _ _ _ (fun i hi => if_pos (by omega))

theorem lane_smooth (q b : Nat) (hb : b + 1 ≤ 64) (f : Nat → Nat)
    (hf : ∀ i, f i ≤ scaledDen) (r i : Nat) (h : i + r ≤ q) :
    lane (laneBase q) (packedSmooth (laneBase q) b (pack (laneBase q) (q + 1) f) r) i =
      smoothNat b f r i := by
  have hn : r ≤ q := by omega
  have hf' (i : Nat) : padded q f i ≤ scaledDen := by
    unfold padded
    split
    · exact hf i
    · exact Nat.zero_le _
  have hz : ∀ i, q < i → padded q f i = 0 := fun j hj => if_neg (by omega)
  have hc : ∀ n ≤ r, ∀ j, smoothNat b (padded q f) n j < laneBase q :=
    fun n hnr j => smooth_fits q b hb _ hf' n (hnr.trans hn) j
  rw [← pack_padded, packedSmooth_eq _ _ q (padded q f) r (laneBase_pos q) hz hc,
    pack_lane _ _ _ (laneBase_pos q) (fun j _ => hc r le_rfl j) _ (by omega)]
  clear hc hn
  induction r generalizing i with
  | zero => exact if_pos (by omega)
  | succ r ih => rw [smoothNat, smoothNat, ih i (by omega), ih (i + 1) (by omega)]

private theorem smoothNat_sum (b : Nat) (f : Nat → Nat) (n i : Nat) :
    smoothNat b f n i = ∑ k ∈ Finset.range (n + 1), n.choose k * b ^ (n - k) * f (i + k) := by
  induction n generalizing i with
  | zero => simp [smoothNat]
  | succ n ih =>
    rw [smoothNat, ih, ih, Finset.mul_sum]
    let term (j k t : Nat) := j.choose k * b ^ (j - k) * f (t + k)
    have h (k : Nat) (hk : k ∈ Finset.range (n + 1 + 1)) :
        term (n + 1) k i =
          (if k < n + 1 then b * term n k i else 0) +
            (if k = 0 then 0 else term n (k - 1) (i + 1)) := by
      have hk := Finset.mem_range.mp hk
      cases k with
      | zero => simp [term, pow_succ]; ring
      | succ k =>
        by_cases hl : k + 1 < n + 1
        · rw [if_pos hl, if_neg (Nat.succ_ne_zero _)]
          simp only [term, Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.add_sub_cancel]
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
          rw [show i + 1 + k = i + (k + 1) by omega]
          ring
        · have hk' : k = n := by omega
          subst k
          simp [term, Nat.add_left_comm, Nat.add_comm]
    rw [show (∑ k ∈ Finset.range (n + 1 + 1), (n+1).choose k * b ^ (n + 1 - k) * f (i + k)) =
        ∑ k ∈ Finset.range (n + 1 + 1), term (n + 1) k i by rfl, Finset.sum_congr rfl h,
      Finset.sum_add_distrib]
    congr 1
    · symm
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, if_false, add_zero]
      exact Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk))
    · symm
      rw [Finset.sum_range_succ']
      simp only [if_true, add_zero]
      exact Finset.sum_congr rfl (fun k _ => by simp [term])

theorem binom_as_nat (b n k : Nat) (hk : k ≤ n) :
    binom (1 / (b + 1 : ℚ)) n k =
      (n.choose k * b ^ (n - k) : Nat) / ((b + 1 : ℚ) ^ n) := by
  unfold binom
  have hn : (b + 1 : ℚ) ≠ 0 := by positivity
  rw [show (1 : ℚ) - 1 / (b + 1 : ℚ) = b / (b + 1 : ℚ) by field_simp; ring]
  push_cast
  rw [div_pow, div_pow, one_pow, mul_div_assoc, mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
  simp

theorem smooth_weighted (b n i : Nat) (f : Nat → Nat) :
    ∑ k ∈ Finset.range (n + 1), binom (1 / (b + 1 : ℚ)) n k *
        ((f (i + k) : ℚ) / scaledDen) =
      (smoothNat b f n i : ℚ) / ((b + 1 : ℚ) ^ n * scaledDen) := by
  rw [smoothNat_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [binom_as_nat _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), div_mul_div_comm]
  push_cast
  rfl

def tablesCorrect : Prop :=
  ∀ m v : Nat, 1 ≤ v → v ≤ m → m ≤ 6 →
    blockCount zone unrankA6 m v = (countAt areaCounts m v : Int) ∧
    blockCount zone unrankB6 m v = (countAt guardCounts m v : Int)

private theorem roundWays_eq (ht : tablesCorrect) (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m)
    (hm : m ≤ 6) :
    (roundWays m v : ℚ) / (64 ^ m * 7640 ^ (m + 1)) =
      binom (1 / 64) m v * mixedRate m v := by
  rw [roundWays, if_neg (by omega), sumNat_eq]
  push_cast
  rw [fastChoose_eq, Finset.mul_sum, Finset.sum_div, mixedRate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ m - v := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  have he : v + b + (m - v - b) = m := by omega
  have he₁ : v + b - v = b := by omega
  have he₂ : m - (v + b) = m - v - b := by omega
  have he₃ : m - v - b + b = m - v := by omega
  rw [fastChoose_eq, blockRate, blockRate, (ht m (v+b) (by omega) (by omega) hm).1,
    (ht (v+b) v hv (by omega) (by omega)).2, he₁, he₂]
  have hw₁ : binom (1 / 64) m v = ((m.choose v * 63 ^ (m-v) : Nat) : ℚ) / 64 ^ m := by
    simpa only [Nat.cast_ofNat, show (63 : ℚ) + 1 = 64 by norm_num] using binom_as_nat 63 m v hvm
  have hw₂ : binom (1 / 9) (m-v) b = (((m-v).choose b * 8 ^ (m-v-b) : Nat) : ℚ) / 9 ^ (m-v) := by
    simpa only [Nat.cast_ofNat, show (8 : ℚ) + 1 = 9 by norm_num] using binom_as_nat 8 (m-v) b hb'
  rw [hw₁, hw₂]
  push_cast
  rw [show (3056 : ℚ) ^ (m - v - b) = 8 ^ (m - v - b) * 382 ^ (m - v - b) by rw [← mul_pow]; norm_num,
    show (7640 : ℚ) ^ (m + 1) = 20 ^ (m + 1) * 382 ^ (m + 1) by rw [← mul_pow]; norm_num,
    show (63 : ℚ) ^ (m - v) = 7 ^ (m - v) * 9 ^ (m - v) by rw [← mul_pow]; norm_num,
    show (382 : ℚ) ^ (m + 1) = 382 ^ (v + b + 1) * 382 ^ (m - v - b) by
      rw [← pow_add]; congr 1; omega,
    show (7 : ℚ) ^ (m - v) = 7 ^ (m - v - b) * 7 ^ b by rw [← pow_add, he₃]]
  field_simp

private theorem activeMass_zero {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) :
    activeMass (ι := ι) lf 0 = 0 := by
  unfold activeMass
  calc
    _ = avg (fun _ : RoundDraw ι => 0) := by
      refine avg_congr fun x => ?_
      by_cases h : coversRound Finset.univ lf x
      · obtain ⟨i, _, hi⟩ := coversRound_hasHit Finset.univ lf x h
        have hc : (leafHits lf x.1).card ≠ 0 :=
          (Finset.card_pos.mpr ⟨i,hi⟩).ne'
        simp [indic, h, hc]
      · simp [indic,h]
    _ = _ := avg_const 0

def upperStepNat (q : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if m ≤ 6 then
    ceilDiv (sumNat (m + 1) (fun v => roundWays m v * smoothNat 63 f (q - m) v))
      (64 ^ q * 7640 ^ (m + 1))
  else
    ceilDiv (smoothNat 63 f q 0 - 63 ^ m * smoothNat 63 f (q - m) 0) (64 ^ q)

private theorem smooth_weighted64 (f : Nat → Nat) (n i : Nat) :
    ∑ k ∈ Finset.range (n + 1), binom (1 / 64) n k * ((f (i+k) : ℚ) / scaledDen) =
      (smoothNat 63 f n i : ℚ) / (64 ^ n * scaledDen) :=
  by simpa only [Nat.cast_ofNat, show (63 : ℚ) + 1 = 64 by norm_num] using smooth_weighted 63 n i f

private theorem round_nohit {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (lf : Fin 64)
    (g : Nat → ℚ) :
    avg (fun z : ι → LeafWord => indic ((leafHits (ι := s) lf (fun i => z i)).card = 0) *
        g (leafHits lf z).card) =
      (63 / 64 : ℚ) ^ s.card * avg (fun y : ↥sᶜ → LeafWord => g (leafHits lf y).card) := by
  calc
    _ = avg (fun z : ι → LeafWord => indic ((leafHits (ι := s) lf (fun i => z i)).card = 0) *
        g (leafHits (ι := ↥sᶜ) lf (fun i => z i)).card) := by
      refine avg_congr fun z => ?_
      by_cases h : (leafHits (ι := s) lf (fun i => z i)).card = 0
      · rw [leafHits_split_card s lf z, h, zero_add]
      · simp [indic, h]
    _ = _ := by
      rw [avg_split_indices s (fun a b => indic ((leafHits lf a).card = 0) * g (leafHits lf b).card)]
      simp only [avg_mul, avg_mul_right]
      congr 1
      rw [avg_leaf_count (ι := s) lf (fun k => indic (k = 0))]
      rw [Finset.sum_eq_single 0]
      · simp [indic, binom, Fintype.card_coe]
        norm_num
      · intro k _ hk
        simp [indic, hk]
      · simp

theorem round_bound_nat {ι : Type} [Fintype ι] [DecidableEq ι] (ht : tablesCorrect)
    (s : Finset ι) (lf : Fin 64) (f : Nat → Nat) :
    avg (fun x : RoundDraw ι => indic (coversRound s lf x) *
        ((f (leafHits lf x.1).card : ℚ) / scaledDen)) ≤
      (upperStepNat (Fintype.card ι) f s.card : ℚ) / scaledDen := by
  let q := Fintype.card ι
  let m := s.card
  have hmq : m ≤ q := Finset.card_le_univ s
  have hD : (0 : ℚ) < scaledDen := by exact_mod_cast scaledDen_pos
  by_cases hm : m ≤ 6
  · rw [round_motion s lf (fun i => (f i : ℚ) / scaledDen), upperStepNat, if_pos hm]
    have hmass (v : Nat) (hv : v ∈ Finset.range (m+1)) :
        activeMass (ι := s) lf v = (roundWays m v : ℚ) / (64 ^ m * 7640 ^ (m+1)) := by
      cases v with
      | zero => rw [activeMass_zero, roundWays, if_pos rfl, Nat.cast_zero, zero_div]
      | succ v =>
        rw [activeMass_eq _ _ (by rw [Fintype.card_coe]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hv)),
          Fintype.card_coe, roundWays_eq ht _ _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hm]
    have he : (∑ v ∈ Finset.range (m+1), activeMass (ι := s) lf v *
          (∑ e ∈ Finset.range (q-m+1), binom (1/64) (q-m) e * (f (v+e) / (scaledDen : ℚ)))) =
        ((sumNat (m+1) (fun v => roundWays m v * smoothNat 63 f (q-m) v) : ℚ) /
          (64 ^ q * 7640 ^ (m+1))) / scaledDen := by
      rw [sumNat_eq]
      push_cast
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hmass v hv, smooth_weighted64, div_mul_div_comm, div_div]
      congr 1
      calc
        _ = ((64 : ℚ) ^ m * 64 ^ (q - m)) * 7640 ^ (m+1) * scaledDen := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hmq]
    rw [he]
    apply div_le_div_of_nonneg_right _ hD.le
    have h := div_le_ceilDiv (sumNat (m+1) (fun v => roundWays m v * smoothNat 63 f (q-m) v))
      (64 ^ q * 7640 ^ (m+1)) (by positivity)
    push_cast at h
    exact h
  · let g (j : Nat) : ℚ := f j / scaledDen
    let bad (z : ι → LeafWord) : Prop := (leafHits (ι := s) lf (fun i => z i)).card = 0
    have hcov (x : RoundDraw ι) : coversRound s lf x → ¬ bad x.1 := by
      intro h hz
      obtain ⟨i,hi,hleaf⟩ := coversRound_hasHit s lf x h
      have he := (mem_hitSet (fun p : LeafWord => p.1 = lf) x.1 i).mp hleaf
      have hh : (⟨i,hi⟩ : s) ∈ leafHits lf (fun i : s => x.1 i) := (mem_hitSet _ _ _).mpr he
      exact (Finset.card_pos.mpr ⟨_,hh⟩).ne' hz
    have ha :
        avg (fun z : ι → LeafWord => indic (¬ bad z) * g (leafHits lf z).card) =
          (smoothNat 63 f q 0 : ℚ) / (64 ^ q * scaledDen) -
          (63 / 64 : ℚ) ^ m * ((smoothNat 63 f (q-m) 0 : ℚ) / (64 ^ (q-m) * scaledDen)) := by
      simp only [indic_not, sub_mul, one_mul, avg_sub]
      rw [round_nohit s lf g, avg_leaf_count (ι := ι) lf g, avg_leaf_count (ι := ↥sᶜ) lf g]
      simp only [Fintype.card_coe, Finset.card_compl, g]
      have h0 (n : Nat) := smooth_weighted64 f n 0
      simp only [zero_add] at h0
      rw [h0, h0]
    calc
      _ ≤ avg (fun x : RoundDraw ι => indic (¬ bad x.1) * g (leafHits lf x.1).card) :=
        avg_mono (fun x => mul_le_mul_of_nonneg_right (indic_mono (hcov x))
          (div_nonneg (Nat.cast_nonneg _) hD.le))
      _ = avg (fun z : ι → LeafWord => indic (¬ bad z) * g (leafHits lf z).card) := by
        rw [avg_prod]
        exact avg_congr (fun z => avg_const (α := Fin 7640)
          (indic (¬ bad z) * g (leafHits lf z).card))
      _ = _ - _ := ha
      _ ≤ _ := by
        rw [upperStepNat, if_neg hm]
        have he : (63 / 64 : ℚ) ^ m *
            ((smoothNat 63 f (q-m) 0 : ℚ) / (64 ^ (q-m) * scaledDen)) =
            ((63 ^ m * smoothNat 63 f (q-m) 0 : Nat) : ℚ) / (64 ^ q * scaledDen) := by
          rw [div_pow, div_mul_div_comm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmq]
          push_cast
          rfl
        rw [he, ← sub_div, ← div_div]
        apply div_le_div_of_nonneg_right _ hD.le
        let a := smoothNat 63 f q 0
        let b := 63 ^ m * smoothNat 63 f (q - m) 0
        apply le_trans _ (div_le_ceilDiv (a-b) (64^q) (by positivity))
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        apply div_le_div_of_nonneg_right _ (by positivity)
        change (a : ℚ) - b ≤ ((a-b : Nat) : ℚ)
        by_cases hab : b ≤ a
        · rw [Nat.cast_sub hab]
        · rw [Nat.sub_eq_zero_of_le (show a ≤ b by omega), Nat.cast_zero]
          exact sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega))


def areaCounts5 : Array Nat := #[
  35, 90585, 11625, 36079267,
  5477595, 678569, 10953597057, 1694179777,
  238054845, 30157917, 3040637339347, 466867227447,
  67504803043, 9348852891, 1211155145, 809384592141225,
  122939861352217, 17881217456553, 2539411646953, 351304700805,
  46324633605]

def guardCounts5 : Array Nat := #[
  90, 486467, 179198, 211359509,
  91511439, 27804114, 67792117175, 30264395121,
  10701795167, 3221925422, 20010497434157, 8907833261631,
  3271138031981, 1102458621855, 335626843290, 5695285591522487,
  2520341034604929, 933631069825907, 324605872173753, 107708727534767,
  33216003368678]


def roundWays5 (m v : Nat) : Nat :=
  if v = 0 then 0 else
    fastChoose m v * sumNat (m - v + 1) (fun b =>
      fastChoose (m - v) b * countAt areaCounts5 m (v + b) * countAt guardCounts5 (v + b) v *
        (4 * 90) ^ (m - v - b))

def finalRoundUpper (m : Nat) : Nat :=
  min scaledDen <|
    if m ≤ 6 then
      ceilDiv (sumNat (m + 1) (roundWays5 m) * scaledDen) (32 ^ m * 3150 ^ (m + 1))
    else
      ceilDiv ((32 ^ m - 31 ^ m) * scaledDen) (32 ^ m)


theorem avg_acceptance (n : Nat) :
    Pr[fun p : (Fin n → HMsgDecoded) × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCovered (List.ofFn p.1) (decodeHMsg p.2) |
      do let hist ← $ᵗ (Fin n → HMsgDecoded); let x ← $ᵗ BitVec 256; pure (hist, x)] =
      ENNReal.ofReal ((acceptRate * avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
        indic (bgsCovered (List.ofFn p.1) p.2)) : ℚ) : ℝ) := by
  let : DecidableEq (Fin n → HMsgDecoded) := Classical.decEq _
  let p (x : (Fin n → HMsgDecoded) × BitVec 256) :=
    hmsgAccept x.2 = true ∧ bgsCovered (List.ofFn x.1) (decodeHMsg x.2)
  change Pr[p | _] = _
  rw [prob_sample_pair p, avg_prob p]
  apply congrArg (fun t : ℚ => ENNReal.ofReal (t : ℝ))
  rw [avg_prod]
  have hi (hist : Fin n → HMsgDecoded) :
      avg (fun x => indic (p (hist,x))) =
        acceptRate * avg (fun d => indic (bgsCovered (List.ofFn hist) d)) := by
    let f (d : HMsgDecoded) := indic (bgsCovered (List.ofFn hist) d)
    calc
      _ = avg (fun x : BitVec 256 => indic (hmsgAccept x = true) * f (decodeHMsg x)) := by
        apply avg_congr
        intro x
        exact indic_and (hmsgAccept x = true) (bgsCovered (List.ofFn hist) (decodeHMsg x))
      _ = _ := by
        rw [@avg_accept f, show (HMSG_ACCEPT_COUNT : ℚ) / 2 ^ 256 = acceptRate by
          unfold acceptRate; rw [show HMSG_ACCEPT_COUNT = Occupancy.hmsgAcceptCount by decide]]
  rw [avg_congr hi, avg_mul]
  exact congrArg (fun r : ℚ => acceptRate * r)
    (avg_prod (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
      indic (bgsCovered (List.ofFn p.1) p.2))).symm

theorem avg_history_mono {n N : Nat} (hn : n ≤ N) :
    avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded => indic (bgsCovered (List.ofFn p.1) p.2)) ≤
      avg (fun p : (Fin N → HMsgDecoded) × HMsgDecoded => indic (bgsCovered (List.ofFn p.1) p.2)) := by
  classical
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he (f : Fin N → HMsgDecoded) (c : HMsgDecoded) :
      indic (bgsCovered (List.ofFn (fun i : Fin n => f (Fin.castLE hn i))) c) ≤
        indic (bgsCovered (List.ofFn f) c) := by
    apply indic_mono
    apply bgsCovered_mono
    intro d hd
    rcases List.mem_ofFn.mp hd with ⟨i, rfl⟩
    exact List.mem_ofFn.mpr ⟨Fin.castLE hn i, rfl⟩
  have hs (i : Fin n) : Fin.castLE hn i = e (.inl i) := by
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_left]
  let extEquiv : (Fin N → HMsgDecoded) ≃ (Fin n → HMsgDecoded) × (Fin (N - n) → HMsgDecoded) :=
    (Equiv.piCongrLeft (fun _ => HMsgDecoded) e.symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hfst (f : Fin N → HMsgDecoded) : (extEquiv f).1 = fun i => f (Fin.castLE hn i) := by
    funext i
    rw [hs i]
    simp [extEquiv, Equiv.piCongrLeft_apply]
  rw [avg_prod, avg_prod]
  calc
    _ = avg (fun x : (Fin n → HMsgDecoded) × (Fin (N - n) → HMsgDecoded) =>
          avg (fun c : HMsgDecoded => indic (bgsCovered (List.ofFn x.1) c))) := by
      rw [avg_prod (fun x : (Fin n → HMsgDecoded) × (Fin (N - n) → HMsgDecoded) =>
          avg (fun c : HMsgDecoded => indic (bgsCovered (List.ofFn x.1) c)))]
      exact avg_congr (fun a => (avg_const _).symm)
    _ = avg (fun f : Fin N → HMsgDecoded => avg (fun c : HMsgDecoded =>
          indic (bgsCovered (List.ofFn (fun i : Fin n => f (Fin.castLE hn i))) c))) := by
      rw [← avg_equiv extEquiv (fun x => avg (fun c : HMsgDecoded =>
          indic (bgsCovered (List.ofFn x.1) c)))]
      exact avg_congr (fun f => by rw [hfst])
    _ ≤ _ := avg_mono (fun f => avg_mono (he f))

private def coversSixTape {ι : Type} [Fintype ι] : (r : Nat) → Finset ι →
    (Fin r → Fin 64) → (Fin r → RoundDraw ι) → Prop
  | 0, _, _, _ => True
  | r + 1, s, cand, x =>
    coversRound s (cand 0) (x 0) ∧
      coversSixTape r (leafHits (cand 0) (x 0).1) (fun i => cand i.succ) (fun i => x i.succ)

instance coversSixTapeDec {ι : Type} [Fintype ι] : (r : Nat) → (s : Finset ι) →
    (cand : Fin r → Fin 64) → (x : Fin r → RoundDraw ι) →
    Decidable (coversSixTape r s cand x)
  | 0, _, _, _ => isTrue trivial
  | r + 1, s, cand, x => by
      letI := coversSixTapeDec r (leafHits (cand 0) (x 0).1) (fun i => cand i.succ) (fun i => x i.succ)
      exact inferInstanceAs (Decidable (coversRound s (cand 0) (x 0) ∧
        coversSixTape r (leafHits (cand 0) (x 0).1) (fun i => cand i.succ) (fun i => x i.succ)))

private theorem coversSixTape_iff {ι : Type} [Fintype ι] (r : Nat) (s : Finset ι)
    (cand : Fin r → Fin 64) (x : Fin r → RoundDraw ι) :
    coversSixTape r s cand x ↔ ∀ (i : Fin r),
      coversRound (if _h : i.val = 0 then s
        else leafHits (cand ⟨i.val - 1, by omega⟩) (x ⟨i.val - 1, by omega⟩).1) (cand i) (x i) := by
  induction r generalizing s with
  | zero => simp [coversSixTape]
  | succ r ih =>
    rw [coversSixTape, ih, Fin.forall_fin_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    apply and_congr Iff.rfl
    apply forall_congr'
    intro i
    by_cases h : i.val = 0
    · have h0 : i = ⟨0, by have := i.isLt; omega⟩ := Fin.ext h
      rw [dif_pos h]
      have hz : (⟨i.val, by omega⟩ : Fin (r+1)) = 0 := Fin.ext h
      rw [hz]
    · rw [dif_neg h]
      have he : (⟨i.val - 1, by omega⟩ : Fin r).succ = ⟨i.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [he]

/-! ## Coverage across rounds -/

abbrev RoundTape (ι : Type) (r : Nat) := (Fin r → RoundDraw ι) × RoundDraw5 ι

private def finalOwnerHits {ι : Type} [Fintype ι] {r : Nat} (s : Finset ι)
    (cand : Fin r → Fin 64) (x : Fin r → RoundDraw ι) : Finset ι :=
  if h : 0 < r then leafHits (cand ⟨r - 1, by omega⟩) (x ⟨r - 1, by omega⟩).1 else s

def coversTape {ι : Type} [Fintype ι] {r : Nat} (s : Finset ι)
    (cand : Fin r → Fin 64) (lf : Fin 32) (x : RoundTape ι r) : Prop :=
  coversSixTape r s cand x.1 ∧ coversRound5 (finalOwnerHits s cand x.1) lf x.2

instance {ι : Type} [Fintype ι] {r : Nat} (s : Finset ι)
    (cand : Fin r → Fin 64) (lf : Fin 32) (x : RoundTape ι r) :
    Decidable (coversTape s cand lf x) := by
  unfold coversTape
  infer_instance

theorem coversTape_zero {ι : Type} [Fintype ι] (s : Finset ι)
    (cand : Fin 0 → Fin 64) (lf : Fin 32) (x : RoundTape ι 0) :
    coversTape s cand lf x ↔ coversRound5 s lf x.2 := by
  simp [coversTape, coversSixTape, finalOwnerHits]

private theorem coversTape_succ {ι : Type} [Fintype ι] (r : Nat) (s : Finset ι)
    (cand : Fin (r + 1) → Fin 64) (lf : Fin 32) (x : RoundTape ι (r + 1)) :
    coversTape s cand lf x ↔ coversRound s (cand 0) (x.1 0) ∧
      coversTape (leafHits (cand 0) (x.1 0).1) (fun i : Fin r => cand i.succ)
        lf ((fun i => x.1 i.succ), x.2) := by
  have he : finalOwnerHits s cand x.1 =
      finalOwnerHits (leafHits (cand 0) (x.1 0).1)
        (fun i : Fin r => cand i.succ) (fun i => x.1 i.succ) := by
    cases r with
    | zero => rfl
    | succ r =>
      unfold finalOwnerHits
      rw [dif_pos (by omega : 0 < r + 1 + 1), dif_pos (by omega : 0 < r + 1)]
      have hj : (⟨r + 1 - 1, by omega⟩ : Fin (r + 1)).succ =
          (⟨r + 1 + 1 - 1, by omega⟩ : Fin (r + 1 + 1)) := Fin.ext (by simp)
      rw [← hj]
  simp only [coversTape, coversSixTape, he]
  exact and_assoc

theorem coversTape_avg_succ {ι : Type} [Fintype ι] [DecidableEq ι] (r : Nat)
    (s : Finset ι) (cand : Fin (r + 1) → Fin 64) (lf : Fin 32) :
    avg (fun x : RoundTape ι (r + 1) => indic (coversTape s cand lf x)) =
      avg (fun head : RoundDraw ι => indic (coversRound s (cand 0) head) *
        avg (fun tail : RoundTape ι r =>
          indic (coversTape (leafHits (cand 0) head.1) (fun i => cand i.succ) lf tail))) := by
  let e : RoundDraw ι × RoundTape ι r ≃ RoundTape ι (r + 1) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (r+1) => RoundDraw ι)) (Equiv.refl _))
  rw [← avg_equiv e, avg_prod]
  apply avg_congr
  intro head
  rw [← avg_mul]
  apply avg_congr
  intro tail
  calc
    _ = indic (coversRound s (cand 0) head ∧
        coversTape (leafHits (cand 0) head.1) (fun i => cand i.succ) lf tail) := by
      apply indic_iff
      rw [coversTape_succ]
      simp [e, Fin.consEquiv]
    _ = _ := indic_and _ _

abbrev TreeIndex := Fin HT_TOTAL_TREES
abbrev OwnerIndex := Fin 16
abbrev CandidateFields := TreeIndex × OwnerIndex × (Fin 7 → Fin 64) × Fin 32
abbrev TapeFields (ι : Type) := (ι → TreeIndex) × (ι → OwnerIndex) × RoundTape ι 7

def rearrangeHist (ι : Type) :
    (ι → HMsgDecoded) × HMsgDecoded ≃ CandidateFields × TapeFields ι where
  toFun p :=
    ((p.2.treeIdx, p.2.uIdx, p.2.leaves6, p.2.leaf7), (fun i => (p.1 i).treeIdx), (fun i => (p.1 i).uIdx),
      (fun r => (fun i => ((p.1 i).leaves6 r, (p.1 i).cws6 r), p.2.cws6 r)),
      (fun i => ((p.1 i).leaf7, (p.1 i).cw7), p.2.cw7))
  invFun x :=
    ((fun i => ⟨x.2.1 i, x.2.2.1 i, (fun r => (x.2.2.2.1 r).1 i |>.1),
      (x.2.2.2.2.1 i).1, (fun r => (x.2.2.2.1 r).1 i |>.2), (x.2.2.2.2.1 i).2⟩),
      ⟨x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,fun r => (x.2.2.2.1 r).2,x.2.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem bgs_as_tape {n : Nat} (h : Fin n → HMsgDecoded) (d : HMsgDecoded) :
    let T := hitSet (· = d.treeIdx) (fun i => (h i).treeIdx)
    let s := hitSet (· = d.uIdx) (fun i : T => (h i).uIdx)
    bgsCovered (List.ofFn h) d ↔
      coversTape s d.leaves6 d.leaf7
        ((fun r => (fun i : T => ((h i).leaves6 r,(h i).cws6 r), d.cws6 r)),
          (fun i : T => ((h i).leaf7, (h i).cw7), d.cw7)) := by
  dsimp only
  let T := hitSet (· = d.treeIdx) (fun i => (h i).treeIdx)
  let s := hitSet (· = d.uIdx) (fun i : T => (h i).uIdx)
  let active (r : Fin 8) : Finset T :=
    if hr : r.val = 0 then s
    else leafHits (d.leaves6 ⟨r.val-1, by omega⟩)
      (fun i => ((h i).leaves6 ⟨r.val-1, by omega⟩, (h i).cws6 ⟨r.val-1, by omega⟩))
  have howner (r : Fin 8) (i : T) : i ∈ active r ↔ bgsOwnerOf (h i) r = bgsOwnerOf d r := by
    by_cases hr : r.val = 0
    · simp only [active, dif_pos hr, s, mem_hitSet, bgsOwnerOf, Fin.mk.injEq, Fin.val_inj]
    · simp only [active, dif_neg hr, leafHits, mem_hitSet, bgsOwnerOf]
  have hmap {α : Type} (r : Fin 8) (w : HMsgDecoded → α) (P : α → Prop) :
      (∃ p ∈ ((List.ofFn h).filter (fun a =>
        decide (a.treeIdx = d.treeIdx ∧ bgsOwnerOf a r = bgsOwnerOf d r))).map w, P p) ↔
        ∃ i ∈ active r, P (w (h i)) := by
    constructor
    · rintro ⟨p,hp,hP⟩
      rw [List.mem_map] at hp
      obtain ⟨a,ha,rfl⟩ := hp
      rw [List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at ha
      obtain ⟨⟨i,rfl⟩,ht,ho⟩ := ha
      let k : T := ⟨i,(mem_hitSet _ _ _).mpr ht⟩
      exact ⟨k, (howner r k).mpr ho, hP⟩
    · rintro ⟨i,hi,hP⟩
      have ht := (mem_hitSet (· = d.treeIdx) (fun k : Fin n => (h k).treeIdx) i.val).mp i.2
      refine ⟨w (h i), List.mem_map.mpr ⟨h i, ?_, rfl⟩, hP⟩
      rw [List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
      exact ⟨⟨i.val,rfl⟩,ht,(howner r i).mp hi⟩
  rw [coversTape, coversSixTape_iff]
  unfold bgsCovered bgsRound6Covered bgsRound5Covered
  refine and_congr (forall_congr' fun r => forall_congr' fun j => ?_)
    (forall_congr' fun j => ?_)
  · exact hmap ⟨r.val, by omega⟩ (fun a => (a.leaves6 r, a.cws6 r))
      (fun p => bgsCoord6CoveredBy (d.leaves6 r) (d.cws6 r) j p.1 p.2)
  · exact hmap ⟨7, by decide⟩ (fun a => (a.leaf7, a.cw7))
      (fun p => bgsCoord5CoveredBy d.leaf7 d.cw7 j p.1 p.2)

def restrictTape (ι : Type) :
    RoundTape ι 7 ≃ (ι → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 7640) × Fin 3150) where
  toFun p := ((fun i => ((fun r => (p.1 r).1 i), p.2.1 i)), (fun r => (p.1 r).2), p.2.2)
  invFun p := ((fun r => ((fun i => (p.1 i).1 r), p.2.1 r)), (fun i => (p.1 i).2), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl


end ShrincsGolfCandidate.R2a.BgsOccupancy
