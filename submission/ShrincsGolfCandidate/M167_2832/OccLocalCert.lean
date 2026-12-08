import ShrincsGolfCandidate.M167_2832.OccLocalCertL

/-!
# `M167_2832` Certified Local Coverage Bounds (`OccLocalCert.lean`), weighted `0ML` codeword law

Connects the exact inclusion-exclusion machinery in `OccLocal`, the kernel-checked `2^160`
tables in `OccLocalDataL` (`locGL160`, `tvL160`), and the isolated per-round Horner kernel
certificates (`OccLocalCert0`, `OccLocalCertM`, `OccLocalCertL`) to:
1. **Weighted guardless rounds** (`shape0` for `r = 0`, `Wt0 = 512`; `shapeM` for `r = 1..10`, `WtM = 2048`):
   `guardlessLocalBoundW0` / `guardlessLocalBoundWM` (card form) and `guardless_local_avg_W0` / `_WM`
   (`umean` form): 3-population Model E coverage fraction `≤ locGL160 is0 v o u / 2^160`.
2. **Weighted terminal round** (`shapeL` for `r = 11`, Mode 3 `L = 2` guarded + `lgt`, `WtL = 512`):
   `lgtLocalEqW` and `lgtLocalBoundW`, averaged over `Fin 4 × R`, coverage fraction `≤ tvL160 m / 2^160`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

/-! ### 2. Classical Local Coverage Proofs (`guardlessLocalBound` & `lgtLocalBound`) -/

section ClassicalCert
attribute [local instance] Classical.decEq Classical.propDecidable

private abbrev f40 : Fin 4 := ⟨0, by decide⟩
private abbrev f41 : Fin 4 := ⟨1, by decide⟩
private abbrev f42 : Fin 4 := ⟨2, by decide⟩
private abbrev f43 : Fin 4 := ⟨3, by decide⟩

private theorem foldl_add_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem neg_one_pow_eq_if (k : Nat) :
    (if k % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]

private theorem unit_pos_q : (0 : ℚ) < (UNIT : ℚ) := by
  unfold UNIT UNIT_BITS; positivity

/-! #### 2a. Guardless Local Counting (`shape0` and `shapeM`) -/

def hitMeetsGL {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) (a : ValidCW sh) (d : Fin 4) : Prop :=
  (w.val ⟨d.val, by omega⟩).val ≤ (a.val ⟨d.val, by omega⟩).val

def otherMeetsGL {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) (w : ValidCW sh)
    (p : {x : Fin 16 // x ≠ l} × ValidCW sh) (d : Fin 4) : Prop :=
  priorMeetsGL l (fun i => (w.val ⟨i.val, by omega⟩).val) p.1.val (fun i => (p.2.val ⟨i.val, by omega⟩).val) d

def shapeMissGL {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) (S : Finset (Fin 4)) (dCut : Nat) : Nat :=
  if _h : ∃ j ∈ S, j.val = dCut then 0
  else Coeff.coeff sh.E (∏ i : Fin sh.m,
    Coeff.geom (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < dCut then (w.val i).val else sh.caps i + 1))

def pairAD_GL {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) (S : Finset (Fin 4)) : Nat × Nat :=
  (shapeMissGL hm w S 4, ∑ j : Fin 4, 2 ^ (3 - j.val) * shapeMissGL hm w S j.val)

theorem card_allMiss_hitMeetsGL {sh : BgsShape} (hm : sh.m = 4)
    (hsmall : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base)
    (w : ValidCW sh) (S : Finset (Fin 4)) :
    (allMiss (hitMeetsGL hm w) S).card = shapeMissGL hm w S 4 := by
  have hno : ¬ ∃ j ∈ S, j.val = 4 := by rintro ⟨j, _, hj⟩; omega
  unfold shapeMissGL
  rw [dif_neg hno]
  have hf : allMiss (hitMeetsGL hm w) S =
      boundedCW sh (fun i => if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < 4 then (w.val i).val else sh.caps i + 1) := by
    ext a
    simp only [allMiss, boundedCW, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hitMeetsGL]
    constructor
    · intro h i
      by_cases hi : (⟨i.val, by omega⟩ : Fin 4) ∈ S
      · have hlt : i.val < 4 := by omega
        simp only [hi, hlt, and_self, ↓reduceIte]
        have hnot := h ⟨i.val, hlt⟩ hi
        have heq_i : (⟨(⟨i.val, hlt⟩ : Fin 4).val, by omega⟩ : Fin sh.m) = i := Fin.ext rfl
        rw [heq_i] at hnot
        omega
      · simp only [hi, false_and, ↓reduceIte]
        exact Nat.lt_succ_of_le (a.property.1 i)
    · intro h j hj
      have hi := h ⟨j.val, by omega⟩
      have hlt : j.val < 4 := j.isLt
      simp only [hj, hlt, and_self, ↓reduceIte] at hi
      omega
  rw [hf]
  refine card_boundedCW sh hsmall _ (fun i => ?_)
  split_ifs
  · exact Nat.le_succ_of_le (w.property.1 i)
  · exact le_rfl

/-! #### 2a'. Shared sibling-block identity, weighted miss sums, weighted local tables -/

section WeightedGL

theorem wsum_comp_card_fiber {R S M : Type*} [Fintype R] [Fintype S] [DecidableEq S]
    [AddCommMonoid M] (φ : R → S) (g : S → M) :
    ∑ r, g (φ r) = ∑ s, (Finset.univ.filter (fun r => φ r = s)).card • g s := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ => Finset.mem_univ _) (fun r => g (φ r))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]

/-- Multiplicity (fiber card) of word `a` under a rank map `word`. -/
noncomputable def mult {sh : BgsShape} {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (a : ValidCW sh) : ℕ :=
  (Finset.univ.filter (fun r => word r = a)).card

theorem card_allMiss_comp {K : Type*} [Fintype K] [DecidableEq K] {A' A : Type*} [Fintype A']
    [Fintype A] (φ : A' → A) (p : A → K → Prop) (S : Finset K) :
    (allMiss (fun a d => p (φ a) d) S).card =
      ∑ a ∈ allMiss p S, (Finset.univ.filter (fun a' => φ a' = a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := allMiss p S)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext a'
    simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact ha, h⟩
  · intro a' ha'
    simpa [allMiss] using ha'

theorem card_fiber_prodMap {sh : BgsShape} {X R : Type*} [Fintype X] [Fintype R]
    (word : R → ValidCW sh) (p : X × ValidCW sh) :
    (Finset.univ.filter (fun q : X × R => (q.1, word q.2) = p)).card = mult word p.2 := by
  have h : (Finset.univ.filter (fun q : X × R => (q.1, word q.2) = p)) =
      ({p.1} : Finset X) ×ˢ (Finset.univ.filter (fun r => word r = p.2)) := by
    ext ⟨x, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Prod.ext_iff]
  rw [h, Finset.card_product, Finset.card_singleton, one_mul]
  rfl

theorem sum_comp_mult {sh : BgsShape} {R M : Type*} [Fintype R] [AddCommMonoid M]
    (word : R → ValidCW sh) (g : ValidCW sh → M) :
    ∑ r, g (word r) = ∑ w, mult word w • g w := by
  unfold mult
  convert wsum_comp_card_fiber word g using 3

variable {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16)

/-- Rank-form numerator of the guardless local table. -/
noncomputable def locNumR {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] : ℕ :=
  ∑ r : R, (jointGames3 H O U R ({x : Fin 16 // x ≠ l} × R) {x : Fin 16 // x ≠ l}
    (fun a d => hitMeetsGL hm (word r) (word a) d)
    (fun p d => otherMeetsGL hm l (word r) (p.1, word p.2) d)
    (crossCoversBlock l)).card

/-- Weighted hit-miss sum. -/
noncomputable def wHit (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) : ℕ :=
  ∑ a ∈ allMiss (hitMeetsGL hm w) S, M a

/-- Weighted other-leaf miss sum (leaf uniform over 15, codeword weighted). -/
noncomputable def wOther (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) : ℕ :=
  ∑ p ∈ allMiss (otherMeetsGL hm l w) S, M p.2

/-- Cross-leaf count (leaf indices only: unchanged by the weighted law). -/
noncomputable def crossCnt (U : Type*) [Fintype U] (S : Finset (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun f : U → {x : Fin 16 // x ≠ l} => ∀ i ∈ S, ¬ crossCoversBlock l f i)).card

/-- Weighted inclusion-exclusion numerator. -/
noncomputable def wLocNum (M : ValidCW sh → ℕ) (v o : ℕ) (U : Type*) [Fintype U] : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℤ) ^ S.card *
    ((∑ w : ValidCW sh, (M w : ℤ) * (wHit hm M w S : ℤ) ^ v * (wOther hm l M w S : ℤ) ^ o) *
      (crossCnt l U S : ℤ))

theorem locNumR_expand {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℤ) =
      wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U := by
  have hh : ∀ (r : R) (S : Finset (Fin 4)),
      (allMiss (fun a d => hitMeetsGL hm (word r) (word a) d) S).card =
        wHit hm (mult word) (word r) S := by
    intro r S
    unfold wHit mult
    convert card_allMiss_comp word (hitMeetsGL hm (word r)) S using 3
    all_goals (ext r'; simp)
  have ho : ∀ (r : R) (S : Finset (Fin 4)),
      (allMiss (fun (p : {x : Fin 16 // x ≠ l} × R) d => otherMeetsGL hm l (word r) (p.1, word p.2) d)
        S).card =
        wOther hm l (mult word) (word r) S := by
    intro r S
    unfold wOther
    rw [card_allMiss_comp (fun q : {x : Fin 16 // x ≠ l} × R => (q.1, word q.2))
      (otherMeetsGL hm l (word r)) S]
    refine Finset.sum_congr rfl fun p _ => ?_
    convert card_fiber_prodMap word p using 3
  unfold locNumR wLocNum
  rw [Nat.cast_sum]
  simp_rw [jointGames3_card, hh, ho]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 2
  · rw [sum_comp_mult word (fun w => ((wHit hm (mult word) w S : ℕ) : ℤ) ^ Fintype.card H *
      ((wOther hm l (mult word) w S : ℕ) : ℤ) ^ Fintype.card O)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nsmul_eq_mul]
    ring
  · unfold crossCnt
    congr 2; ext f; simp

/-- **Weighted local-table lemma** (rank form), given the cross-multiplied table check `hcert`. -/
theorem guardlessLocalBoundR {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] (T : ℕ)
    (hcert : wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U *
        (OccLocalDataL.UNIT : ℤ) ≤
      (T : ℤ) * ((Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ)) :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T : ℚ) / (OccLocalDataL.UNIT : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (OccLocalDataL.UNIT : ℚ) := by
    unfold OccLocalDataL.UNIT; positivity
  rw [div_le_div_iff₀ hden hU]
  have hq : ((wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U : ℤ) : ℚ) *
      (OccLocalDataL.UNIT : ℚ) ≤
      (T : ℚ) * (((Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hcert
  rw [← locNumR_expand hm l word H O U] at hq
  push_cast at hq
  exact hq

/-- The rank-form numerator never exceeds the denominator. -/
theorem locNumR_le_total {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    locNumR hm l word H O U ≤
      Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) * 15 ^ (Fintype.card O + Fintype.card U) := by
  have hcard_other : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold locNumR
  calc _ ≤ ∑ _r : R, Fintype.card (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
            (U → {x : Fin 16 // x ≠ l})) := by
        apply Finset.sum_le_sum; intro r _; exact Finset.card_le_univ _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
          Fintype.card_fun, hcard_other]
        rw [mul_pow]; ring

/-- Out-of-range cells: the weighted bound with `T = UNIT` holds unconditionally. -/
theorem guardlessLocalBoundR_unit {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (OccLocalDataL.UNIT : ℚ) / (OccLocalDataL.UNIT : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (OccLocalDataL.UNIT : ℚ) := by
    unfold OccLocalDataL.UNIT; positivity
  rw [div_self (ne_of_gt hU), div_le_one hden]
  exact_mod_cast locNumR_le_total hm l word H O U

/-- Consumer (average) form over ranks: the `umean` of `OccFirewall`, unfolded. -/
theorem guardless_local_avgR {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) =
      (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) := by
  have hcard_other : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold locNumR
  rw [Fintype.sum_prod_type, Nat.cast_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_boole]; congr 1; congr 1
    unfold jointGames3; ext q; simp
  · simp only [Fintype.card_prod, Fintype.card_fun, hcard_other, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring

/-! ### 2. Shared set identities and the weighted miss sums -/

/-- Hit side: the all-miss set is a box (`a_i < w_i` on the mask digits). -/
theorem allMiss_hitMeetsGL_eq_box (w : ValidCW sh) (S : Finset (Fin 4)) :
    allMiss (hitMeetsGL hm w) S =
      Finset.univ.filter (fun a : ValidCW sh => ∀ i : Fin 4, i ∈ S → dgt hm a i < dgt hm w i) := by
  ext a
  simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and, hitMeetsGL, not_le]

/-- Other side: the sibling-block partition (shared by the card and the weighted versions). -/
theorem allMiss_otherMeetsGL_eq_blocks (w : ValidCW sh) (S : Finset (Fin 4)) :
    allMiss (otherMeetsGL hm l w) S = (Finset.univ : Finset (Fin 4)).biUnion fun d =>
      (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => inSibBlock d l x.val) ×ˢ
      (Finset.univ.filter fun a : ValidCW sh =>
        (¬ ∃ j ∈ S, j.val = d.val) ∧ ∀ i : Fin 4, i ∈ S → i.val < d.val → dgt hm a i < dgt hm w i) := by
  ext ⟨x, a⟩
  simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_product]
  simp only [otherMeetsGL, priorMeetsGL]
  obtain ⟨dx, hdx⟩ := inSibBlock_exists_of_ne l x.val x.property
  have huniq : ∀ d, inSibBlock d l x.val → d = dx := fun d hd => inSibBlock_disjoint d dx l x.val hd hdx
  constructor
  · intro h
    refine ⟨dx, hdx, ?_, ?_⟩
    · rintro ⟨j, hj, hjd⟩
      have hjeq : j = dx := Fin.ext hjd
      exact h j hj (Or.inl (hjeq ▸ hdx))
    · intro i hi hlt
      have hsame : inSameSubtree i l x.val := divDepth_before_gl l x.val dx i hdx hlt
      have hnot := h i hi
      by_contra hge
      push Not at hge
      exact hnot (Or.inr ⟨hsame, hge⟩)
  · rintro ⟨d, hd, hno, hlt⟩ j hj hmeet
    have hdd : d = dx := huniq d hd
    subst hdd
    rcases lt_trichotomy j.val d.val with hlt_d | heq_d | hgt_d
    · rcases hmeet with hsib | ⟨_, hle⟩
      · have := huniq j hsib
        rw [this] at hlt_d; omega
      · have := hlt j hj hlt_d
        simp only [dgt] at this; omega
    · exact hno ⟨j, hj, heq_d⟩
    · have hafter := divDepth_after_gl l x.val d j hd hgt_d
      rcases hmeet with hsib | ⟨hsame, _⟩
      · exact hafter.1 hsib
      · exact hafter.2 hsame

theorem card_sibBlock_subtype (d : Fin 4) :
    (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => inSibBlock d l x.val).card = 2 ^ (3 - d.val) := by
  rw [← sibBlock_card l d]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro y hy
    have hsy : inSibBlock d l y := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y, ne_of_inSibBlock d l y hsy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩, rfl⟩

theorem wHit_eq_box (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wHit hm M w S = ∑ a, if (∀ i : Fin 4, i ∈ S → dgt hm a i < dgt hm w i) then M a else 0 := by
  unfold wHit
  rw [allMiss_hitMeetsGL_eq_box hm w S, Finset.sum_filter]

theorem wOther_eq_cuts (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wOther hm l M w S = ∑ d : Fin 4, 2 ^ (3 - d.val) *
      (if (∃ j ∈ S, j.val = d.val) then 0 else
        ∑ a, if (∀ i : Fin 4, i ∈ S → i.val < d.val → dgt hm a i < dgt hm w i) then M a else 0) := by
  unfold wOther
  rw [allMiss_otherMeetsGL_eq_blocks hm l w S, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, smul_eq_mul]
    rw [card_sibBlock_subtype l d]
    congr 1
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [if_pos hno]
      refine Finset.sum_eq_zero fun a ha => ?_
      exact absurd hno (Finset.mem_filter.mp ha).2.1
    · rw [if_neg hno, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hno, not_false_eq_true, true_and]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hne (inSibBlock_disjoint d₁ d₂ l p.1.val h1 h2)

end WeightedGL

theorem card_allMiss_otherMeetsGL {sh : BgsShape} (hm : sh.m = 4)
    (hsmall : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base)
    (l : Fin 16) (w : ValidCW sh) (S : Finset (Fin 4)) :
    (allMiss (otherMeetsGL hm l w) S).card = (pairAD_GL hm w S).2 := by
  rw [allMiss_otherMeetsGL_eq_blocks hm l w S, Finset.card_biUnion]
  · unfold pairAD_GL
    dsimp only
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_product, card_sibBlock_subtype l d]
    congr 1
    unfold shapeMissGL
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [dif_pos hno]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ h => h.1 hno)
    · rw [dif_neg hno]
      have hf : (Finset.univ.filter fun a : ValidCW sh =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧ ∀ i : Fin 4, i ∈ S → i.val < d.val → dgt hm a i < dgt hm w i) =
        boundedCW sh (fun i =>
          if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then (w.val i).val else sh.caps i + 1) := by
        ext a
        simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, hno, not_false_eq_true]
        constructor
        · intro h i
          split_ifs with hi
          · exact h ⟨i.val, by omega⟩ hi.1 hi.2
          · exact Nat.lt_succ_of_le (a.property.1 i)
        · intro h i hi hlt
          have := h ⟨i.val, by omega⟩
          simp only [hi, hlt, and_self, ↓reduceIte] at this
          exact this
      rw [hf]
      refine card_boundedCW sh hsmall _ (fun i => ?_)
      split_ifs
      · exact Nat.le_succ_of_le (w.property.1 i)
      · exact le_rfl
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hne (inSibBlock_disjoint d₁ d₂ l p.1.val h1 h2)

section Reader
variable {sh : BgsShape} (hm : sh.m = 4)

theorem wHit_eq_cutK (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (mask : ℕ) (w : ValidCW sh) :
    wHit hm W w (finsetOfMask mask) =
      cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 4 (digOf hm w) := by
  rw [cutK_eq hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall, if_neg (by omega),
    wHit_eq_box]
  refine Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl
  simp only [mem_finsetOfMask_iff]
  exact ⟨fun h i hb _ => h i hb, fun h i hb => h i hb i.isLt⟩

theorem wOther_eq_cutK (l : Fin 16) (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (mask : ℕ) (w : ValidCW sh) :
    wOther hm l W w (finsetOfMask mask) =
      8 * cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 0 (digOf hm w) +
      4 * cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 1 (digOf hm w) +
      2 * cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 2 (digOf hm w) +
      cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 3 (digOf hm w) := by
  rw [wOther_eq_cuts, Fin.sum_univ_four]
  have key : ∀ d : Fin 4,
      (if (∃ j ∈ finsetOfMask (n := 4) mask, j.val = d.val) then 0 else
        ∑ a, if (∀ i : Fin 4, i ∈ finsetOfMask (n := 4) mask → i.val < d.val → dgt hm a i < dgt hm w i)
          then W a else 0) =
      cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask d.val (digOf hm w) := by
    intro d
    rw [cutK_eq hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall]
    have hiff : (∃ j ∈ finsetOfMask (n := 4) mask, j.val = d.val) ↔ (d.val < 4 ∧ bitOn mask d.val) := by
      constructor
      · rintro ⟨j, hj, hjd⟩
        have := (mem_finsetOfMask_iff mask j).mp hj
        rw [hjd] at this
        exact ⟨d.isLt, this⟩
      · rintro ⟨_, hb⟩
        exact ⟨d, (mem_finsetOfMask_iff mask d).mpr hb, rfl⟩
    by_cases hb : d.val < 4 ∧ bitOn mask d.val
    · rw [if_pos (hiff.mpr hb), if_pos hb]
    · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
      refine Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl
      simp only [mem_finsetOfMask_iff]
  rw [key 0, key 1, key 2, key 3]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [e0, e1, e2, e3]
  ring

/-! ### 3. Size bounds for the injectivity step -/

theorem wHit_le_total (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wHit hm M w S ≤ ∑ a, M a := by
  unfold wHit
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem wOther_le_total (l : Fin 16) (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wOther hm l M w S ≤ 15 * ∑ a, M a := by
  have hco : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold wOther
  calc ∑ p ∈ allMiss (otherMeetsGL hm l w) S, M p.2
      ≤ ∑ p : {x : Fin 16 // x ≠ l} × ValidCW sh, M p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 15 * ∑ a, M a := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, hco]

theorem cell_le (l : Fin 16) (M : ValidCW sh → ℕ) (S : Finset (Fin 4)) (v o : ℕ) (hvo : v + o ≤ 6) :
    ∑ w, M w * wHit hm M w S ^ v * wOther hm l M w S ^ o ≤ (∑ a, M a) ^ 7 * 15 ^ 6 := by
  set Wt := ∑ a, M a
  calc ∑ w, M w * wHit hm M w S ^ v * wOther hm l M w S ^ o
      ≤ ∑ w, M w * Wt ^ v * (15 * Wt) ^ o := by
        apply Finset.sum_le_sum; intro w _
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wHit_le_total hm M w S) _))
          (Nat.pow_le_pow_left (wOther_le_total hm l M w S) _)
    _ = Wt ^ (1 + v + o) * 15 ^ o := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_pow]; ring
    _ ≤ Wt ^ 7 * 15 ^ 6 := by
        rcases Nat.eq_zero_or_pos Wt with h0 | hpos
        · rw [h0, zero_pow (by omega)]; simp
        · exact Nat.mul_le_mul (Nat.pow_le_pow_right hpos (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### 4. The weighted sVo identity -/

/-- **Weighted `sVoVal_eq_sum`.** One kernel equality `hchk` per shape certifies every weighted cell. -/
theorem sVo_identity (l : Fin 16) (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsv : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (mask : ℕ) (hmask : mask < 16) (v o : ℕ) (hvo : v + o ≤ 6) :
    ∑ w, W w * wHit hm W w (finsetOfMask mask) ^ v * wOther hm l W w (finsetOfMask mask) ^ o =
      sv mask v o := by
  have hWt : ∑ a, W a = V.sum := wsum_total hm L hL V hlen henum W hW
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  set PG := PGL c0 c1 c2 c3 (L.zip V)
  let FL3 : ℕ × ℕ × ℕ → ℕ := fun x =>
    ∑ w, W w * wHit hm W w (finsetOfMask x.1) ^ x.2.1 * wOther hm l W w (finsetOfMask x.1) ^ x.2.2
  have hpack : placeB B schedAll FL3 = placeB B schedAll (fun x => sv x.1 x.2.1 x.2.2) := by
    have h1 : placeB B schedAll FL3 = ∑ w, W w * placeB B schedAll (fun x =>
        wHit hm W w (finsetOfMask x.1) ^ x.2.1 * wOther hm l W w (finsetOfMask x.1) ^ x.2.2) := by
      rw [← placeB_wsum]
      congr 1; funext x
      refine Finset.sum_congr rfl fun w _ => by ring
    have h2 : ∀ w : ValidCW sh, placeB B schedAll (fun x =>
        wHit hm W w (finsetOfMask x.1) ^ x.2.1 * wOther hm l W w (finsetOfMask x.1) ^ x.2.2) =
        allMasksB B (fun m j => cutK c0 c1 c2 c3 PG m j (digOf hm w)) := by
      intro w
      rw [allMasksB_eq]
      refine congrArg (placeB B schedAll) (funext fun x => ?_)
      rw [wHit_eq_cutK hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall,
        wOther_eq_cutK hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall]
    rw [h1]
    simp_rw [h2]
    rw [wsum_eq_zip hm L hL V hlen henum W hW
      (fun e => allMasksB B (fun m j => cutK c0 c1 c2 c3 PG m j e)), hchk]
    unfold schedAll
    rw [placeB_flat]
  have hlt1 : ∀ x ∈ schedAll, FL3 x < B := by
    intro x hx
    have hb := List.all_eq_true.mp schedAll_bounds x hx
    simp only [decide_eq_true_eq] at hb
    calc FL3 x ≤ (∑ a, W a) ^ 7 * 15 ^ 6 := cell_le hm l W _ _ _ hb.2
      _ < B := by rw [hWt]; exact hB
  have := placeB_injective hB0 hlt1 hsv hpack (mask, v, o) (mem_schedAll hmask hvo)
  exact this
end Reader

section Num
variable {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16)

/-- **Weighted numerator = packed IE numerator**, given the weighted sVo cells for every mask. -/
theorem wLocNum_eq_locNumOf (W : ValidCW sh → ℕ) (sv : ℕ → ℕ → ℕ → ℕ) (v o : ℕ)
    (hsv : ∀ mask, mask < 16 →
      ∑ w, W w * wHit hm W w (finsetOfMask mask) ^ v * wOther hm l W w (finsetOfMask mask) ^ o =
        sv mask v o)
    (U : Type*) [Fintype U] (hu : Fintype.card U ≤ ZC) :
    wLocNum hm l W v o U = locNumOf sv v o (Fintype.card U) := by
  unfold wLocNum locNumOf
  rw [sum_powerset_eq_range_mask 4 (Or.inr rfl), foldl_add_range_int]
  rw [show (1 <<< 4 : ℕ) = 16 from rfl]
  refine Finset.sum_congr rfl fun mask hmask => ?_
  have hmlt : mask < 16 := Finset.mem_range.mp hmask
  rw [finsetOfMask_card_eq_pop 4 (Or.inr rfl) mask hmlt, ← neg_one_pow_eq_if]
  have hcross : crossCnt l U (finsetOfMask mask) = pcL4Arr25.getD (mask * (ZC + 1) + Fintype.card U) 0 := by
    unfold crossCnt
    have hcard_dec : ∀ (d1 d2 : DecidablePred (fun f : U → {x : Fin 16 // x ≠ l} =>
        ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock l f i)),
        (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card := by
      intro d1 d2; congr 1; ext f; simp
    rw [hcard_dec _ _, card_nonSurj_L4 l (finsetOfMask mask) ZC hu]
    rw [maskOfFinset_finsetOfMask_4_cert ⟨mask, hmlt⟩, pcL4Arr25_spec mask (Fintype.card U) hmlt hu]
  rw [hcross, ← hsv mask hmlt]
  push_cast
  ring

theorem card_eq_sum_mult {R : Type*} [Fintype R] (word : R → ValidCW sh) :
    Fintype.card R = ∑ a, mult word a := by
  unfold mult
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (word r))

/-- **Weighted local bound, row-generic.** All hypotheses are row data checked by `decide +kernel`
    (caps, enumeration, weight list, radix, the packed sVo equality `hchk`, the cell bounds `hsv`, and the
    cross-multiplied table check `hcert`); `hW` / `hword` link the weights to the consumer's rank map. -/
theorem guardlessLocalBoundW_gen (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsvB : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (T : ℕ → ℕ → ℕ → ℕ) (hT : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → T v o u = UNIT)
    (hcert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
      locNumOf sv v o u * (UNIT : ℤ) ≤ (T v o u : ℤ) * ((V.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ))
    {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh) (hword : ∀ a, mult word a = W a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  have hmult : mult word = W := funext hword
  have hR : Fintype.card R = V.sum := by
    rw [card_eq_sum_mult word, hmult, wsum_total hm L hL V hlen henum W hW]
  by_cases hrange : Fintype.card H + Fintype.card O ≤ 6 ∧ Fintype.card U ≤ ZC
  · obtain ⟨hvo, hu⟩ := hrange
    refine guardlessLocalBoundR hm l word H O U _ ?_
    rw [hmult, hR, wLocNum_eq_locNumOf hm l W sv _ _ ?_ U hu]
    · exact hcert _ _ _ hvo hu
    · intro mask hmask
      exact sVo_identity hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall B hB sv hchk hsvB
        mask hmask _ _ hvo
  · rw [hT _ _ _ hrange]
    exact guardlessLocalBoundR_unit hm l word H O U

/-- **Weighted local bound, average (`umean`) form, row-generic.** -/
theorem guardless_local_avg_W_gen (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsvB : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (T : ℕ → ℕ → ℕ → ℕ) (hT : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → T v o u = UNIT)
    (hcert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
      locNumOf sv v o u * (UNIT : ℤ) ≤ (T v o u : ℤ) * ((V.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ))
    {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh) (hword : ∀ a, mult word a = W a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (T (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  rw [guardless_local_avgR hm l word H O U]
  exact guardlessLocalBoundW_gen hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall B hB sv
    hchk hsvB T hT hcert word hword H O U
end Num


/-! #### 2b. Terminal Round-11 Mode 3 `L = 2` Guarded + `lgt` (`shapeL`) -/

def hitMeetsLGT (w a : ValidCW shapeL) (j : Fin 3) : Prop :=
  (w.val j).val ≤ (a.val j).val

def otherMeetsLGT (l : Fin 4) (w : ValidCW shapeL) (p : {x : Fin 4 // x ≠ l} × ValidCW shapeL) (j : Fin 3) : Prop :=
  priorMeetsLGT l (fun k => (w.val k).val) p.1.val (fun k => (p.2.val k).val) j

def pairAD_LGT (w : ValidCW shapeL) (S : Finset (Fin 3)) : Nat × Nat :=
  let a := Coeff.coeff 20 (∏ j : Fin 3, Coeff.geom (if j ∈ S then (w.val j).val else shapeL.caps j + 1))
  let opp := if f30 ∈ S then 0 else 2 * 143
  let sib := if f31 ∈ S then 0 else
    Coeff.coeff 20
      (Coeff.geom (if f30 ∈ S then (w.val f30).val else 10) *
       Coeff.geom (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15) *
       Coeff.geom 20)
  (a, opp + sib)

theorem card_allMiss_hitMeetsLGT (w : ValidCW shapeL) (S : Finset (Fin 3)) :
    (allMiss (hitMeetsLGT w) S).card = (pairAD_LGT w S).1 := by
  let bd : Fin 3 → Nat := fun j => if j ∈ S then (w.val j).val else shapeL.caps j + 1
  have hf : allMiss (hitMeetsLGT w) S = boundedCW shapeL bd := by
    ext a
    simp only [allMiss, boundedCW, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hitMeetsLGT, bd]
    constructor
    · intro h j
      let j3 : Fin 3 := j
      change (a.val j3).val < (if j3 ∈ S then (w.val j3).val else shapeL.caps j3 + 1)
      by_cases hj : j3 ∈ S
      · rw [if_pos hj]; have := h j3 hj; omega
      · rw [if_neg hj]; exact Nat.lt_succ_of_le (a.property.1 j3)
    · intro h j hj
      have h' : (a.val j).val < (if j ∈ S then (w.val j).val else shapeL.caps j + 1) := h j
      rw [if_pos hj] at h'
      omega
  rw [hf]
  exact (card_boundedCW shapeL shapeL_small bd (fun j => by
    let j3 : Fin 3 := j
    change bd j3 ≤ shapeL.caps j3 + 1
    dsimp only [bd]
    by_cases hj : j3 ∈ S
    · rw [if_pos hj]; exact Nat.le_succ_of_le (w.property.1 j3)
    · rw [if_neg hj])).trans rfl

theorem card_allMiss_otherMeetsLGT (l : Fin 4) (w : ValidCW shapeL) (S : Finset (Fin 3)) :
    (allMiss (otherMeetsLGT l w) S).card = (pairAD_LGT w S).2 := by
  let oppSet : Finset ({x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val / 2 = (l.val / 2) ^^^ 1) ×ˢ
    (if f30 ∈ S then ∅ else Finset.univ)
  let sibSet : Finset ({x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val = l.val ^^^ 1) ×ˢ
    (if f31 ∈ S then ∅ else
      boundedCW shapeL (fun j : Fin 3 =>
        if j.val = 0 then (if f30 ∈ S then (w.val f30).val else 10)
        else if j.val = 1 then (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15)
        else 20))
  have hpart : allMiss (otherMeetsLGT l w) S = oppSet ∪ sibSet := by
    ext ⟨x, a⟩
    simp only [allMiss, oppSet, sibSet, boundedCW,
      Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [otherMeetsLGT, priorMeetsLGT]
    rcases fin4_ne_split l x.val x.property with ⟨hopp, hnsib, hnsame⟩ | ⟨hsib, hsame, hnopp⟩
    · constructor
      · intro h
        left; refine ⟨hopp, ?_⟩
        have h0 : f30 ∉ S := fun h0in => h f30 h0in (Or.inl hopp)
        rw [if_neg h0]; exact Finset.mem_univ _
      · rintro (⟨_, hmem⟩ | ⟨hbad, _⟩)
        · have h0 : f30 ∉ S := by
            by_contra h0in; rw [if_pos h0in] at hmem; exact Finset.notMem_empty _ hmem
          intro j hj
          fin_cases j
          · exact absurd hj h0
          · simp only [↓reduceIte]
            rintro (h1 | ⟨h2, _⟩)
            · exact hnsib h1
            · exact x.property (Fin.ext h2)
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
            · exact x.property (Fin.ext h1)
            · exact hnsib h2
        · exact absurd hbad hnsib
    · constructor
      · intro h
        right; refine ⟨hsib, ?_⟩
        have h1 : f31 ∉ S := fun h1in => by
          have := h f31 h1in
          simp only [↓reduceIte] at this
          exact this (Or.inl hsib)
        rw [if_neg h1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rcases j with ⟨jv, hjv⟩; change jv < 3 at hjv
        interval_cases jv
        · change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 10)
          by_cases h0 : f30 ∈ S
          · simp only [h0, ↓reduceIte]
            have := h f30 h0
            simp only [↓reduceIte] at this
            have : ¬ ((w.val f30).val ≤ (a.val f30).val) := fun hle => this (Or.inr ⟨hsame, hle⟩)
            omega
          · simp only [h0, ↓reduceIte]; exact Nat.lt_succ_of_le (a.property.1 f30)
        · change (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15)
          by_cases h2 : f32 ∈ S ∧ (w.val f32).val = 0
          · rw [if_pos h2]
            have := h f32 h2.1
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
            have hne12 : (a.val f31).val ≠ 14 := fun heq => this (Or.inr ⟨h2.2, hsib, heq⟩)
            have hle12 : (a.val f31).val ≤ 14 := a.property.1 f31
            exact Nat.lt_of_le_of_ne hle12 hne12
          · rw [if_neg h2]; exact Nat.lt_succ_of_le (a.property.1 f31)
        · change (a.val f32).val < 20
          exact Nat.lt_succ_of_le (a.property.1 f32)
      · rintro (⟨hbad, _⟩ | ⟨_, hmem⟩)
        · exact absurd hbad hnopp
        · have h1 : f31 ∉ S := by
            by_contra h1in; rw [if_pos h1in] at hmem; exact Finset.notMem_empty _ hmem
          rw [if_neg h1] at hmem
          have hbd := (Finset.mem_filter.mp hmem).2
          intro j hj
          fin_cases j
          · simp only [↓reduceIte]
            have h0 : (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 10) := hbd f30
            have hj0 : f30 ∈ S := hj
            rw [if_pos hj0] at h0
            rintro (hbad | ⟨_, hle⟩)
            · exact hnopp hbad
            · exact absurd hle (Nat.not_le.mpr h0)
          · exact absurd hj h1
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨hbad, _⟩ | ⟨hw0, _, ha12⟩)
            · exact x.property (Fin.ext hbad)
            · have h2 : (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15) := hbd f31
              have hj2 : f32 ∈ S := hj
              have hcond2 : f32 ∈ S ∧ (w.val f32).val = 0 := ⟨hj2, hw0⟩
              rw [if_pos hcond2] at h2
              have ha12' : (a.val f31).val = 14 := ha12
              exact absurd ha12' (Nat.ne_of_lt h2)
  have hdisj : Disjoint oppSet sibSet := by
    rw [Finset.disjoint_left]; intro ⟨x, a⟩ ho hs
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    rcases fin4_ne_split l x.val x.property with ⟨_, hnsib, _⟩ | ⟨_, _, hnopp⟩
    · exact hnsib h2
    · exact hnopp h1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  unfold pairAD_LGT; dsimp only
  congr 1
  · simp only [oppSet, Finset.card_product, fin4_oppHalf_card l]
    by_cases h0 : f30 ∈ S
    · rw [if_pos h0, if_pos h0, Finset.card_empty, mul_zero]
    · rw [if_neg h0, if_neg h0, Finset.card_univ, card_validCW_shapeL]
  · simp only [sibSet, Finset.card_product, fin4_sibLeaf_card l, one_mul]
    by_cases h1 : f31 ∈ S
    · rw [if_pos h1, if_pos h1, Finset.card_empty]
    · rw [if_neg h1, if_neg h1]
      let bd : Fin 3 → Nat := fun j =>
        if j.val = 0 then (if f30 ∈ S then (w.val f30).val else 10)
        else if j.val = 1 then (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15)
        else 20
      change (boundedCW shapeL bd).card = _
      rw [card_boundedCW shapeL shapeL_small bd (fun j => by
        rcases j with ⟨jv, hjv⟩; change jv < 3 at hjv
        dsimp only [bd]
        interval_cases jv
        · change (if f30 ∈ S then (w.val f30).val else 10) ≤ 10
          by_cases h0 : f30 ∈ S
          · rw [if_pos h0]; exact Nat.le_succ_of_le (w.property.1 f30)
          · rw [if_neg h0]
        · change (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15) ≤ 15
          by_cases h2 : f32 ∈ S ∧ (w.val f32).val = 0
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]
        · change 20 ≤ 20; exact le_rfl)]
      congr 1; change (∏ i : Fin 3, Coeff.geom (bd i)) = _; rw [Fin.prod_univ_three]; rfl

private theorem pairAD_LGT3_eq (w : ValidCW shapeL) (mask : Nat) :
    pairAD_LGT3 mask [(w.val f30).val, (w.val f31).val, (w.val f32).val] =
      pairAD_LGT w (finsetOfMask mask) := by
  unfold pairAD_LGT3 pairAD_LGT
  have h0 : ((mask &&& 1) != 0) = true ↔ f30 ∈ finsetOfMask (n := 3) mask :=
    (mem_finsetOfMask mask f30).symm
  have h1 : ((mask &&& 2) != 0) = true ↔ f31 ∈ finsetOfMask (n := 3) mask :=
    (mem_finsetOfMask mask f31).symm
  have h2 : ((mask &&& 4) != 0) = true ↔ f32 ∈ finsetOfMask (n := 3) mask :=
    (mem_finsetOfMask mask f32).symm
  have hprod : (∏ j : Fin 3, Coeff.geom (if j ∈ finsetOfMask mask then (w.val j).val else shapeL.caps j + 1)) =
      Coeff.geom (if f30 ∈ finsetOfMask mask then (w.val f30).val else 10) *
      Coeff.geom (if f31 ∈ finsetOfMask mask then (w.val f31).val else 15) *
      Coeff.geom (if f32 ∈ finsetOfMask mask then (w.val f32).val else 20) := by
    rw [Fin.prod_univ_three]; rfl
  rw [hprod]
  dsimp only
  have e0 : (if ((mask &&& 1) != 0) = true then (w.val f30).val else 10) =
      (if f30 ∈ finsetOfMask (n := 3) mask then (w.val f30).val else 10) := by
    by_cases b : f30 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h0.mpr b), if_pos b]
    · rw [if_neg (mt h0.mp b), if_neg b]
  have e1 : (if ((mask &&& 2) != 0) = true then (w.val f31).val else 15) =
      (if f31 ∈ finsetOfMask (n := 3) mask then (w.val f31).val else 15) := by
    by_cases b : f31 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h1.mpr b), if_pos b]
    · rw [if_neg (mt h1.mp b), if_neg b]
  have e2 : (if ((mask &&& 4) != 0) = true then (w.val f32).val else 20) =
      (if f32 ∈ finsetOfMask (n := 3) mask then (w.val f32).val else 20) := by
    by_cases b : f32 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h2.mpr b), if_pos b]
    · rw [if_neg (mt h2.mp b), if_neg b]
  have eopp : (if ((mask &&& 1) != 0) = true then 0 else 2 * 143) =
      (if f30 ∈ finsetOfMask (n := 3) mask then 0 else 2 * 143) := by
    by_cases b : f30 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h0.mpr b), if_pos b]
    · rw [if_neg (mt h0.mp b), if_neg b]
  have e20 : (if (((mask &&& 4) != 0) && ((w.val f32).val == 0)) = true then 14 else 15) =
      (if f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0 then 14 else 15) := by
    by_cases b : f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0
    · rw [if_pos (by simp [h2.mpr b.1, b.2]), if_pos b]
    · rw [if_neg (by intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact b ⟨h2.mp hc.1, hc.2⟩), if_neg b]
  have esib : (if ((mask &&& 2) != 0) = true then 0 else
      Coeff.coeff 20 (Coeff.geom (if ((mask &&& 1) != 0) = true then (w.val f30).val else 10) *
        Coeff.geom (if (((mask &&& 4) != 0) && ((w.val f32).val == 0)) = true then 14 else 15) *
        Coeff.geom 20)) =
      (if f31 ∈ finsetOfMask (n := 3) mask then 0 else
      Coeff.coeff 20 (Coeff.geom (if f30 ∈ finsetOfMask (n := 3) mask then (w.val f30).val else 10) *
        Coeff.geom (if f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0 then 14 else 15) *
        Coeff.geom 20)) := by
    rw [e0, e20]
    by_cases b : f31 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h1.mpr b), if_pos b]
    · rw [if_neg (mt h1.mp b), if_neg b]
  rw [esib, e0, e1, e2, eopp]

private theorem mem_finsetOfMask_iff3 (mask : ℕ) (i : Fin 3) :
    i ∈ finsetOfMask (n := 3) mask ↔ bitOn mask i.val := by
  rw [mem_finsetOfMask]; simp [bitOn]

private theorem forall_fin3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P f30 ∧ P f31 ∧ P f32 := by
  constructor
  · intro h; exact ⟨h f30, h f31, h f32⟩
  · rintro ⟨h0, h1, h2⟩ i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2

/-- Weighted Round-11 hit-miss sum. -/
noncomputable def wHitL (M : ValidCW shapeL → ℕ) (w : ValidCW shapeL) (S : Finset (Fin 3)) : ℕ :=
  ∑ a ∈ allMiss (hitMeetsLGT w) S, M a

/-- Weighted Round-11 other-leaf miss sum (leaf uniform over 3, codeword weighted). -/
noncomputable def wOtherL (l : Fin 4) (M : ValidCW shapeL → ℕ) (w : ValidCW shapeL) (S : Finset (Fin 3)) : ℕ :=
  ∑ p ∈ allMiss (otherMeetsLGT l w) S, M p.2

/-- Rank-form Round-11 numerator at fixed `(H, O)`. -/
noncomputable def lgtNumR (l : Fin 4) {R : Type*} [Fintype R] (word : R → ValidCW shapeL)
    (H O : Type*) [Fintype H] [Fintype O] : ℕ :=
  ∑ r : R, (jointGames H O R ({x : Fin 4 // x ≠ l} × R)
    (fun a j => hitMeetsLGT (word r) (word a) j)
    (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card

private theorem wHitL_eq_pairAD3W (V : List ℕ) (hlen : enumCWL.length = V.length)
    (W : ValidCW shapeL → ℕ) (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0)
    (hsmall : V.sum * ((9 + 1) * (14 + 1) * ((19 + 1) * (0 + 1))) < Coeff.base)
    (mask : ℕ) (w : ValidCW shapeL) :
    wHitL W w (finsetOfMask mask) =
      (pairAD_LGT3W (PGL 9 14 19 0 (enumCWL.zip V)) V.sum mask (digOfL w)).1 := by
  have hbox : allMiss (hitMeetsLGT w) (finsetOfMask mask) =
      Finset.univ.filter (fun a : ValidCW shapeL =>
        ∀ j : Fin 3, bitOn mask j.val → (a.val j).val < (w.val j).val) := by
    ext a
    simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and, hitMeetsLGT, not_le,
      mem_finsetOfMask_iff3]
  unfold wHitL pairAD_LGT3W
  dsimp only
  rw [hbox, Finset.sum_filter]
  simp only [digOfL, List.getD_cons_zero, List.getD_cons_succ]
  split_ifs with hz
  · refine Finset.sum_eq_zero fun a _ => if_neg fun hall => ?_
    rcases hz with ⟨hb, h0⟩ | ⟨hb, h1⟩ | ⟨hb, h2⟩
    · have := hall f30 hb; omega
    · have := hall f31 hb; omega
    · have := hall f32 hb; omega
  · push Not at hz
    obtain ⟨hz0, hz1, hz2⟩ := hz
    have hw0 : (w.val f30).val ≤ 9 := w.property.1 f30
    have hw1 : (w.val f31).val ≤ 14 := w.property.1 f31
    have hw2 : (w.val f32).val ≤ 19 := w.property.1 f32
    rw [pqL_eq V hlen W hW hsmall _ _ _ (coord_le hw0) (coord_le hw1) (coord_le hw2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha0 : (a.val f30).val ≤ 9 := a.property.1 f30
    have ha1 : (a.val f31).val ≤ 14 := a.property.1 f31
    have ha2 : (a.val f32).val ≤ 19 := a.property.1 f32
    congr 1; apply propext
    rw [forall_fin3 (fun j => bitOn mask j.val → (a.val j).val < (w.val j).val),
      coord_iff ha0 hz0, coord_iff ha1 hz1, coord_iff ha2 hz2]

private theorem allMiss_otherMeetsLGT_part (l : Fin 4) (w : ValidCW shapeL) (S : Finset (Fin 3)) :
    let oppSet : Finset ({x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
      (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val / 2 = (l.val / 2) ^^^ 1) ×ˢ
      (if f30 ∈ S then ∅ else Finset.univ)
    let sibSet : Finset ({x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
      (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val = l.val ^^^ 1) ×ˢ
      (if f31 ∈ S then ∅ else
        boundedCW shapeL (fun j : Fin 3 =>
          if j.val = 0 then (if f30 ∈ S then (w.val f30).val else 10)
          else if j.val = 1 then (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15)
          else 20))
    allMiss (otherMeetsLGT l w) S = oppSet ∪ sibSet ∧ Disjoint oppSet sibSet := by
  dsimp only
  constructor
  · ext ⟨x, a⟩
    simp only [allMiss, boundedCW, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, otherMeetsLGT, priorMeetsLGT]
    rcases fin4_ne_split l x.val x.property with ⟨hopp, hnsib, hnsame⟩ | ⟨hsib, hsame, hnopp⟩
    · constructor
      · intro h
        left; refine ⟨hopp, ?_⟩
        have h0 : f30 ∉ S := fun h0in => h f30 h0in (Or.inl hopp)
        rw [if_neg h0]; exact Finset.mem_univ _
      · rintro (⟨_, hmem⟩ | ⟨hbad, _⟩)
        · have h0 : f30 ∉ S := by
            by_contra h0in; rw [if_pos h0in] at hmem; exact Finset.notMem_empty _ hmem
          intro j hj
          fin_cases j
          · exact absurd hj h0
          · simp only [↓reduceIte]
            rintro (h1 | ⟨h2, _⟩)
            · exact hnsib h1
            · exact x.property (Fin.ext h2)
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
            · exact x.property (Fin.ext h1)
            · exact hnsib h2
        · exact absurd hbad hnsib
    · constructor
      · intro h
        right; refine ⟨hsib, ?_⟩
        have h1 : f31 ∉ S := fun h1in => by
          have := h f31 h1in; simp only [↓reduceIte] at this; exact this (Or.inl hsib)
        rw [if_neg h1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rcases j with ⟨jv, hjv⟩; change jv < 3 at hjv
        interval_cases jv
        · change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 10)
          by_cases h0 : f30 ∈ S
          · simp only [h0, ↓reduceIte]
            have := h f30 h0; simp only [↓reduceIte] at this
            have : ¬ ((w.val f30).val ≤ (a.val f30).val) := fun hle => this (Or.inr ⟨hsame, hle⟩)
            omega
          · simp only [h0, ↓reduceIte]; exact Nat.lt_succ_of_le (a.property.1 f30)
        · change (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15)
          by_cases h2 : f32 ∈ S ∧ (w.val f32).val = 0
          · rw [if_pos h2]
            have := h f32 h2.1; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
            have hne12 : (a.val f31).val ≠ 14 := fun heq => this (Or.inr ⟨h2.2, hsib, heq⟩)
            exact Nat.lt_of_le_of_ne (a.property.1 f31) hne12
          · rw [if_neg h2]; exact Nat.lt_succ_of_le (a.property.1 f31)
        · change (a.val f32).val < 20; exact Nat.lt_succ_of_le (a.property.1 f32)
      · rintro (⟨hbad, _⟩ | ⟨_, hmem⟩)
        · exact absurd hbad hnopp
        · have h1 : f31 ∉ S := by
            by_contra h1in; rw [if_pos h1in] at hmem; exact Finset.notMem_empty _ hmem
          rw [if_neg h1] at hmem
          have hbd := (Finset.mem_filter.mp hmem).2
          intro j hj
          fin_cases j
          · simp only [↓reduceIte]
            have h0 : (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 10) := hbd f30
            have hj0 : f30 ∈ S := hj
            rw [if_pos hj0] at h0
            rintro (hbad | ⟨_, hle⟩)
            · exact hnopp hbad
            · exact absurd hle (Nat.not_le.mpr h0)
          · exact absurd hj h1
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨hbad, _⟩ | ⟨hw0, _, ha12⟩)
            · exact x.property (Fin.ext hbad)
            · have h2 : (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 14 else 15) := hbd f31
              have hj2 : f32 ∈ S := hj
              rw [if_pos ⟨hj2, hw0⟩] at h2
              have ha12' : (a.val f31).val = 14 := ha12
              exact absurd ha12' (Nat.ne_of_lt h2)
  · rw [Finset.disjoint_left]; intro ⟨x, a⟩ ho hs
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    rcases fin4_ne_split l x.val x.property with ⟨_, hnsib, _⟩ | ⟨_, _, hnopp⟩
    · exact hnsib h2
    · exact hnopp h1

private theorem wOtherL_eq_pairAD3W (l : Fin 4) (V : List ℕ) (hlen : enumCWL.length = V.length)
    (W : ValidCW shapeL → ℕ) (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0)
    (hsmall : V.sum * ((9 + 1) * (14 + 1) * ((19 + 1) * (0 + 1))) < Coeff.base)
    (mask : ℕ) (w : ValidCW shapeL) :
    wOtherL l W w (finsetOfMask mask) =
      (pairAD_LGT3W (PGL 9 14 19 0 (enumCWL.zip V)) V.sum mask (digOfL w)).2 := by
  obtain ⟨hpart, hdisj⟩ := allMiss_otherMeetsLGT_part l w (finsetOfMask (n := 3) mask)
  unfold wOtherL pairAD_LGT3W
  dsimp only
  rw [hpart, Finset.sum_union hdisj]
  simp only [digOfL, List.getD_cons_zero, List.getD_cons_succ]
  have hb0 : f30 ∈ finsetOfMask (n := 3) mask ↔ bitOn mask 0 := mem_finsetOfMask_iff3 mask f30
  have hb1 : f31 ∈ finsetOfMask (n := 3) mask ↔ bitOn mask 1 := mem_finsetOfMask_iff3 mask f31
  have hb2 : f32 ∈ finsetOfMask (n := 3) mask ↔ bitOn mask 2 := mem_finsetOfMask_iff3 mask f32
  congr 1
  · rw [Finset.sum_product]
    simp only [Finset.sum_const, smul_eq_mul, fin4_oppHalf_card l]
    by_cases h0 : bitOn mask 0
    · rw [if_pos (hb0.mpr h0), if_pos h0, Finset.sum_empty, mul_zero]
    · rw [if_neg (mt hb0.mp h0), if_neg h0, wsumL_total V hlen W hW]
  · rw [Finset.sum_product]
    simp only [Finset.sum_const, smul_eq_mul, fin4_sibLeaf_card l, one_mul]
    by_cases h1 : bitOn mask 1
    · rw [if_pos (hb1.mpr h1), if_pos h1, Finset.sum_empty]
    · rw [if_neg (mt hb1.mp h1), if_neg h1]
      unfold boundedCW
      rw [Finset.sum_filter]
      by_cases hz : bitOn mask 0 ∧ (w.val f30).val = 0
      · rw [if_pos hz]
        refine Finset.sum_eq_zero fun a _ => if_neg fun hall => ?_
        have h0 := hall f30
        simp only [hb0.mpr hz.1, ↓reduceIte] at h0
        omega
      · rw [if_neg hz]
        push Not at hz
        have hw0 : (w.val f30).val ≤ 9 := w.property.1 f30
        have hb1_le : (if bitOn mask 2 ∧ (w.val f32).val = 0 then 13 else 14) ≤ 14 := by
          split_ifs <;> omega
        rw [pqL_eq V hlen W hW hsmall _ _ _ (coord_le hw0) hb1_le le_rfl]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha0 : (a.val f30).val ≤ 9 := a.property.1 f30
        have ha1 : (a.val f31).val ≤ 14 := a.property.1 f31
        have ha2 : (a.val f32).val ≤ 19 := a.property.1 f32
        congr 1; apply propext
        change (∀ (i : Fin 3), _) ↔ _
        rw [forall_fin3]
        have hc0 : ((a.val f30).val < if f30 ∈ finsetOfMask (n := 3) mask then (w.val f30).val else 10) ↔
            (a.val f30).val ≤ thrB (bitOn mask 0) (w.val f30).val 9 := by
          rw [coord_iff ha0 hz]
          by_cases h0 : bitOn mask 0
          · rw [if_pos (hb0.mpr h0)]; simp only [h0, true_implies]
          · rw [if_neg (mt hb0.mp h0)]; simp only [h0, false_implies, iff_true]; exact Nat.lt_succ_of_le ha0
        have hc1 : ((a.val f31).val < if f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0 then 14 else 15) ↔
            (a.val f31).val ≤ (if bitOn mask 2 ∧ (w.val f32).val = 0 then 13 else 14) := by
          by_cases h2 : bitOn mask 2 ∧ (w.val f32).val = 0
          · have h2' : f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0 := ⟨hb2.mpr h2.1, h2.2⟩
            rw [if_pos h2', if_pos h2]; omega
          · have h2' : ¬ (f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0) :=
              fun hc => h2 ⟨hb2.mp hc.1, hc.2⟩
            rw [if_neg h2', if_neg h2]; omega
        have hc2 : (a.val f32).val < 20 ↔ (a.val f32).val ≤ 19 := by omega
        simp only [f30, f31, f32, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hc0 hc1 hc2 ⊢
        tauto

private noncomputable def lgtSumIntW (l : Fin 4) (W : ValidCW shapeL → ℕ) (c : Cell) : Int :=
  ∑ w : ValidCW shapeL,
    (W w : Int) *
      ∑ mask ∈ Finset.range 8,
        (if ((List.range 3).foldl (fun acc i => acc + ((mask >>> i) &&& 1)) 0) % 2 = 1 then (-1 : Int) else 1) *
        lgtMonomial (wHitL W w (finsetOfMask mask)) (wOtherL l W w (finsetOfMask mask)) c

private theorem lgtNumR_expand (l : Fin 4) {R : Type*} [Fintype R] (word : R → ValidCW shapeL)
    {v' o' : Nat} (H' O' : Type*) [Fintype H'] [Fintype O']
    (hv' : Fintype.card H' = v') (ho' : Fintype.card O' = o') :
    (lgtNumR l word H' O' : Int) = lgtSumIntW l (mult word) (v', o') := by
  have hh : ∀ (r : R) (S : Finset (Fin 3)),
      (allMiss (fun a j => hitMeetsLGT (word r) (word a) j) S).card =
        wHitL (mult word) (word r) S := by
    intro r S
    unfold wHitL mult
    convert card_allMiss_comp word (hitMeetsLGT (word r)) S using 3
    all_goals (ext r'; simp)
  have ho : ∀ (r : R) (S : Finset (Fin 3)),
      (allMiss (fun (p : {x : Fin 4 // x ≠ l} × R) j => otherMeetsLGT l (word r) (p.1, word p.2) j) S).card =
        wOtherL l (mult word) (word r) S := by
    intro r S
    unfold wOtherL
    rw [card_allMiss_comp (fun q : {x : Fin 4 // x ≠ l} × R => (q.1, word q.2))
      (otherMeetsLGT l (word r)) S]
    refine Finset.sum_congr rfl fun p _ => ?_
    convert card_fiber_prodMap word p using 3
  unfold lgtNumR lgtSumIntW
  rw [Nat.cast_sum]
  simp_rw [jointGames_card, hh, ho, sum_powerset_eq_range_mask 3 (Or.inl rfl)]
  rw [show (1 <<< 3 : Nat) = 8 by decide]
  rw [sum_comp_mult word (fun w =>
    ∑ mask ∈ Finset.range 8,
      (-1 : Int) ^ (finsetOfMask (n := 3) mask).card *
        (((wHitL (mult word) w (finsetOfMask mask) : ℕ) : Int) ^ Fintype.card H' *
         ((wOtherL l (mult word) w (finsetOfMask mask) : ℕ) : Int) ^ Fintype.card O'))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun mask hmask => ?_
  have hmlt : mask < 8 := Finset.mem_range.mp hmask
  rw [finsetOfMask_card_eq_pop 3 (Or.inl rfl) mask hmlt, ← neg_one_pow_eq_if, hv', ho']
  unfold lgtMonomial; push_cast; rfl

/-- Generic weighted Round-11 exact rational equality (symbolic in `V` so elaborator WHNF never
    reduces the Kronecker GMP table). -/
private theorem lgtLocalEqW_gen (V : List ℕ) (hlen : enumCWL.length = V.length)
    (hsum : V.sum = 512)
    (hsmall : V.sum * ((9 + 1) * (14 + 1) * ((19 + 1) * (0 + 1))) < Coeff.base)
    (hchk :
      let PG := PGL 9 14 19 0 (enumCWL.zip V)
      ((enumCWL.zip V).map (fun p => (p.2 : Int) * fastTermLGT3W PG V.sum p.1)).sum =
        placeLGT schedLGT (fun c => (lgtUnredNumW c : Int)))
    (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a)
    (H O : Type*) [Fintype H] [Fintype O]
    (h1 : 1 ≤ Fintype.card H + Fintype.card O) (h6 : Fintype.card H + Fintype.card O ≤ 6) :
    let v := Fintype.card H
    let o := Fintype.card O
    (lgtNumR l word H O : ℚ) / ((Fintype.card R : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o) =
      ((OccLocalTablesL.localFractionLGT (v + o) v).1 : ℚ) /
      ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) := by
  intro v o
  have hmult : mult word = W := funext hword
  have hR : Fintype.card R = 512 := by
    rw [card_eq_sum_mult word, hmult, wsumL_total V hlen W hW, hsum]
  have hplace : placeLGT schedLGT (lgtSumIntW l W) = placeLGT schedLGT (fun c => (lgtUnredNumW c : Int)) := by
    dsimp only at hchk
    obtain ⟨PG, hPG⟩ : ∃ PG, PG = PGL 9 14 19 0 (enumCWL.zip V) := ⟨_, rfl⟩
    rw [← hPG] at hchk
    rw [← hchk, ← wsumL_eq_zip_int V hlen W hW (fastTermLGT3W PG V.sum)]
    unfold lgtSumIntW
    rw [placeLGT_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [placeLGT_mul_const, placeLGT_sum]
    refine congrArg ((W w : Int) * ·) ?_
    unfold fastTermLGT3W
    rw [foldl_add_range_int]
    refine Finset.sum_congr rfl fun mask _ => ?_
    rw [placeLGT_mul_const, lgtSched_horner]
    have ha : wHitL W w (finsetOfMask mask) = (pairAD_LGT3W PG V.sum mask (digOfL w)).1 := by
      rw [hPG]; exact wHitL_eq_pairAD3W V hlen W hW hsmall mask w
    have hd : wOtherL l W w (finsetOfMask mask) = (pairAD_LGT3W PG V.sum mask (digOfL w)).2 := by
      rw [hPG]; exact wOtherL_eq_pairAD3W l V hlen W hW hsmall mask w
    rw [ha, hd]
  have hf_bounds : ∀ c ∈ schedLGT, 0 ≤ lgtSumIntW l W c ∧ lgtSumIntW l W c < placeBaseLGT := by
    intro c hc
    have hcb := of_decide_eq_true (List.all_eq_true.mp schedLGT_bounds c hc)
    rw [← hmult, ← lgtNumR_expand l word (Fin c.1) (Fin c.2) (Fintype.card_fin _) (Fintype.card_fin _)]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hco : Fintype.card ({x : Fin 4 // x ≠ l}) = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle : lgtNumR l word (Fin c.1) (Fin c.2) ≤ 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2 := by
      unfold lgtNumR
      calc _ ≤ ∑ _r : R, Fintype.card ((Fin c.1 → R) × (Fin c.2 → {x : Fin 4 // x ≠ l} × R)) := by
            apply Finset.sum_le_sum; intro r _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
        _ = 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
              Fintype.card_fun, Fintype.card_fin, hR, hco]
            rw [mul_pow]; ring
    have hlt : 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2 < placeBaseLGT := by
      calc 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2
          ≤ 512 ^ 7 * 3 ^ 6 := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < placeBaseLGT := lgt_bound_lt_placeBaseLGT
    exact Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hle hlt)
  have hg_bounds : ∀ c ∈ schedLGT, 0 ≤ (lgtUnredNumW c : Int) ∧ (lgtUnredNumW c : Int) < placeBaseLGT := by
    intro c hc
    have hok := of_decide_eq_true (List.all_eq_true.mp lgtUnredNumW_ok c hc)
    exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr hok.2.2⟩
  have hmem : (v, o) ∈ schedLGT := mem_schedLGT_of h1 h6
  have hfeq : lgtSumIntW l W (v, o) = (lgtUnredNumW (v, o) : Int) :=
    placeLGT_injective hf_bounds hg_bounds hplace (v, o) hmem
  have hok := of_decide_eq_true (List.all_eq_true.mp lgtUnredNumW_ok (v, o) hmem)
  have hnum_nat : lgtNumR l word H O = lgtUnredNumW (v, o) := by
    have h1 : (lgtNumR l word H O : Int) = lgtSumIntW l W (v, o) := by
      rw [← hmult]; exact lgtNumR_expand l word H O rfl rfl
    exact Int.ofNat.inj (h1.trans hfeq)
  rw [hnum_nat, hR]
  push_cast
  have hd1 : (0 : ℚ) < (512 : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o := by positivity
  have hd2 : (0 : ℚ) < ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) := by
    exact_mod_cast hok.1
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  exact_mod_cast hok.2.1

/-- Exact rational equality for weighted Mode 3 `L = 2` guarded + `lgt` local coverage at fixed `(v, o)`
    with `1 ≤ v + o ≤ 6` (`OccLocalWCutL.wtL`, `WtL = 512`). -/
theorem lgtLocalEqW (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a)
    (H O : Type*) [Fintype H] [Fintype O]
    (h1 : 1 ≤ Fintype.card H + Fintype.card O) (h6 : Fintype.card H + Fintype.card O ≤ 6) :
    let v := Fintype.card H
    let o := Fintype.card O
    (lgtNumR l word H O : ℚ) / ((Fintype.card R : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o) =
      ((OccLocalTablesL.localFractionLGT (v + o) v).1 : ℚ) /
      ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) :=
  lgtLocalEqW_gen OccLocalWCutL.wtL rowL_len rowL_sum rowL_small lgt_horner_ok_W
    W hW l word hword H O h1 h6

private theorem list_rat_sum_check (pairs : List (Nat × Nat))
    (hpos : ∀ p ∈ pairs, 0 < p.2) :
    let den : Nat := pairs.foldl (fun acc p => acc * p.2) 1
    let num : Nat := pairs.foldl (fun acc p => acc + p.1 * (den / p.2)) 0
    0 < den ∧ (pairs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = (num : ℚ) / (den : ℚ) := by
  have hprod_mul : ∀ (l : List (Nat × Nat)) (init : Nat),
      l.foldl (fun acc p => acc * p.2) init = init * (l.map Prod.snd).prod := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  have hden_eq : pairs.foldl (fun acc p => acc * p.2) 1 = (pairs.map Prod.snd).prod := by
    rw [hprod_mul, one_mul]
  have hden_pos : 0 < (pairs.map Prod.snd).prod := by
    have haux : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, 0 < p.2) → 0 < (l.map Prod.snd).prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl; simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (hl x (List.mem_cons_self ..)) (ih fun p hp => hl p (List.mem_cons_of_mem x hp))
    exact haux pairs hpos
  have hnum_gen : ∀ (l : List (Nat × Nat)) (D init : Nat),
      (∀ p ∈ l, p.2 ∣ D ∧ 0 < p.2) → 0 < D →
      ((l.foldl (fun acc p => acc + p.1 * (D / p.2)) init : Nat) : ℚ) / (D : ℚ) =
        (init : ℚ) / (D : ℚ) + (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
    intro l; induction l with
    | nil => intro D init _ _; simp
    | cons x xs ih =>
      intro D init hall hD
      have hx := hall x (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih D (init + x.1 * (D / x.2)) (fun p hp => hall p (List.mem_cons_of_mem x hp)) hD]
      have hterm : ((x.1 : ℚ) * ((D / x.2 : Nat) : ℚ)) / (D : ℚ) = (x.1 : ℚ) / (x.2 : ℚ) := by
        have hmul : x.2 * (D / x.2) = D := Nat.mul_div_cancel' hx.1
        have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
        have hxne : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.2.ne'
        rw [div_eq_div_iff hDne hxne]
        have hmulq : (x.2 : ℚ) * ((D / x.2 : Nat) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
        calc (x.1 : ℚ) * ((D / x.2 : Nat) : ℚ) * (x.2 : ℚ)
            = (x.1 : ℚ) * ((x.2 : ℚ) * ((D / x.2 : Nat) : ℚ)) := by ring
          _ = (x.1 : ℚ) * (D : ℚ) := by rw [hmulq]
      push_cast
      rw [add_div, hterm]
      ring
  dsimp only
  refine ⟨by rw [hden_eq]; exact hden_pos, ?_⟩
  rw [hden_eq]
  have hres := hnum_gen pairs (pairs.map Prod.snd).prod 0
    (fun p hp => ⟨List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩), hpos p hp⟩) hden_pos
  simp only [Nat.cast_zero, zero_div, zero_add] at hres
  exact hres.symm

private theorem mem_jointGames_iff {K H O A D : Type*} [Fintype K] [DecidableEq K]
    [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    {a : A → K → Prop} {d : D → K → Prop} {p : (H → A) × (O → D)} :
    p ∈ jointGames H O A D a d ↔ ∀ i : K, (∃ h, a (p.1 h) i) ∨ (∃ o, d (p.2 o) i) := by
  classical
  simp [jointGames]

/-- Complete weighted Mode 3 `L = 2` guarded + `lgt` terminal round-11 coverage upper bound,
    averaged uniformly over ranks `r : R` and `p : I → Fin 4 × R` (read through `word : R → ValidCW shapeL`
    whose fibers carry `OccLocalWCutL.wtL`, `WtL = 512`), for ALL `m = Fintype.card I`. -/
theorem lgtLocalBoundW (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a) (I : Type*) [Fintype I] :
    ((∑ r : R,
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card : ℚ) /
      ((4 * Fintype.card R : ℚ) ^ Fintype.card I * (Fintype.card R : ℚ))) ≤
      (tvL160 (Fintype.card I) : ℚ) / (UNIT : ℚ) := by
  let m := Fintype.card I
  have hR_pos : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden_pos : (0 : ℚ) < (4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ) := by positivity
  by_cases hm0 : m = 0
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hm0
    have hzero : ∀ r : R,
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card = 0 := by
      intro r; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨i, _⟩ := (Finset.mem_filter.mp hp).2 f30
      exact hEmpty.elim i
    simp only [hzero, Finset.sum_const_zero, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
  · by_cases hm6 : m ≤ 6
    · let covSet (r : R) :=
        Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)
      let hitOf (p : I → Fin 4 × R) : Finset I :=
        Finset.univ.filter fun i => (p i).1 = l
      have hfib_r (r : R) :
          (covSet r).card = ∑ S : Finset I,
            (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
              R ({x : Fin 4 // x ≠ l} × R)
              (fun a j => hitMeetsLGT (word r) (word a) j)
              (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := hitOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
        refine Finset.sum_congr rfl fun S _ => ?_
        let toPair (p : I → Fin 4 × R) (hp : hitOf p = S) :
            ({i : I // i ∈ S} → R) × ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × R) :=
          (fun i => (p i.val).2,
           fun i => (⟨(p i.val).1, fun heq => by
              have hmem : i.val ∈ hitOf p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              rw [hp] at hmem
              exact i.property hmem⟩,
                     (p i.val).2))
        let ofPair (q : ({i : I // i ∈ S} → R) ×
            ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × R)) : I → Fin 4 × R :=
          fun i => if hi : i ∈ S then (l, q.1 ⟨i, hi⟩) else ((q.2 ⟨i, hi⟩).1.val, (q.2 ⟨i, hi⟩).2)
        refine Finset.card_bij (fun q _ => ofPair q) ?_ ?_ ?_ |>.symm
        · intro q hq
          have hcov := mem_jointGames_iff.mp hq
          have hhit : hitOf (ofPair q) = S := by
            ext i; simp only [hitOf, ofPair, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hi
            · simp [hi]
            · simp [hi, (q.2 ⟨i, hi⟩).1.property]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, hhit⟩
          rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
          · refine ⟨i.val, ?_⟩
            simp only [ofPair, dif_pos i.property, priorMeetsLGT]
            fin_cases j
            · simp only [↓reduceIte]; exact Or.inr ⟨trivial, hi⟩
            · simp only [↓reduceIte]; exact Or.inr ⟨trivial, hi⟩
            · exact Or.inl ⟨trivial, hi⟩
          · refine ⟨i.val, ?_⟩
            simp only [ofPair, dif_neg i.property]
            exact hi
        · intro q₁ _ q₂ _ heq
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · have h := congrFun heq i.val; simp only [ofPair, dif_pos i.property, Prod.mk.injEq] at h; exact h.2
          · have h := congrFun heq i.val; simp only [ofPair, dif_neg i.property, Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) h.2
        · intro p hp
          have hcov := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hhit : hitOf p = S := (Finset.mem_filter.mp hp).2
          refine ⟨toPair p hhit, mem_jointGames_iff.mpr (fun j => ?_), ?_⟩
          · obtain ⟨i, hi⟩ := hcov j
            by_cases his : i ∈ S
            · have hpi : (p i).1 = l := (Finset.mem_filter.mp (show i ∈ hitOf p from hhit.symm ▸ his)).2
              left; refine ⟨⟨i, his⟩, ?_⟩
              simp only [toPair, hitMeetsLGT]
              have hsc := fin4_self_checks l
              rw [hpi] at hi
              unfold priorMeetsLGT at hi
              fin_cases j
              · simp only [↓reduceIte] at hi
                rcases hi with hbad | ⟨_, hle⟩
                · exact absurd hbad hsc.1
                · exact hle
              · simp only [↓reduceIte] at hi
                rcases hi with hbad | ⟨_, hle⟩
                · exact absurd hbad hsc.2
                · exact hle
              · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at hi
                rcases hi with ⟨_, hle⟩ | ⟨_, hbad, _⟩
                · exact hle
                · exact absurd hbad hsc.2
            · right; exact ⟨⟨i, his⟩, hi⟩
          · funext i
            by_cases his : i ∈ S
            · have hpi : (p i).1 = l := (Finset.mem_filter.mp (show i ∈ hitOf p from hhit.symm ▸ his)).2
              simp [ofPair, toPair, dif_pos his, ← hpi]
            · simp [ofPair, toPair, dif_neg his]
      have hsum_split : (∑ r : R, (covSet r).card : ℚ) / ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ)) =
          ∑ v ∈ Finset.range (m + 1),
            ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
            ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
        simp_rw [hfib_r]
        rw [← Nat.cast_sum, Finset.sum_comm]
        have hpartI : (Finset.univ : Finset (Finset I)) =
            (Finset.range (m + 1)).biUnion (fun v => (Finset.univ : Finset I).powersetCard v) := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, true_iff]
          exact ⟨S.card, Nat.lt_succ_of_le (by simpa [m] using Finset.card_le_univ S), rfl⟩
        rw [hpartI, Finset.sum_biUnion, Nat.cast_sum, Finset.sum_div]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          have hconst : ∀ S ∈ (Finset.univ : Finset I).powersetCard v,
              ((lgtNumR l word {i : I // i ∈ S} {i : I // i ∉ S} : ℚ) /
                ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ))) =
              ((3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
              ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
            intro S hS
            have hSc : S.card = v := (Finset.mem_powersetCard.mp hS).2
            have hcH : Fintype.card {i : I // i ∈ S} = v := by rw [Fintype.card_coe, hSc]
            have hcO : Fintype.card {i : I // i ∉ S} = m - v := by
              rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc]
            have hHO : Fintype.card {i : I // i ∈ S} + Fintype.card {i : I // i ∉ S} = m := by
              rw [hcH, hcO]; omega
            have hloc := lgtLocalEqW W hW l word hword {i : I // i ∈ S} {i : I // i ∉ S}
              (by rw [hHO]; omega) (by rw [hHO]; exact hm6)
            dsimp only at hloc
            rw [hHO, hcH, hcO] at hloc
            have hnum_eq : (lgtNumR l word {i : I // i ∈ S} {i : I // i ∉ S} : ℚ) =
                ((OccLocalTablesL.localFractionLGT m v).1 : ℚ) /
                ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) *
                ((Fintype.card R : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) := by
              have hdp : ((Fintype.card R : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) ≠ 0 := by positivity
              exact (div_eq_iff hdp).mp hloc
            rw [hnum_eq]
            have h4m : ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ)) =
                (4 : ℚ) ^ m * (Fintype.card R : ℚ) ^ (m + 1) := by
              rw [mul_pow, pow_succ]; ring
            rw [h4m]
            have hbpos : (Fintype.card R : ℚ) ^ (m + 1) ≠ 0 := by positivity
            have h4pos : (4 : ℚ) ^ m ≠ 0 := by positivity
            have hdpos : ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) ≠ 0 := by
              have h1 := List.all_eq_true.mp localFractionLGT_den_pos_range (m - 1) (List.mem_range.mpr (by omega))
              have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega)))
              rw [show m - 1 + 1 = m by omega] at h2
              exact_mod_cast h2.ne'
            push_cast
            field_simp [hbpos, h4pos, hdpos]
          simp_rw [Nat.cast_sum]
          rw [Finset.sum_div]
          have hcast_eq : ∀ S ∈ (Finset.univ : Finset I).powersetCard v,
              ((∑ r : R, ((jointGames {i : I // i ∈ S} {i : I // i ∉ S} R ({x : Fin 4 // x ≠ l} × R)
                (fun a j => hitMeetsLGT (word r) (word a) j)
                (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card : ℚ)) /
                ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ))) =
              ((3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
              ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
            intro S hS
            rw [← Nat.cast_sum]
            exact hconst S hS
          rw [Finset.sum_congr rfl hcast_eq,
            Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
          change (m.choose v : ℚ) * _ = _
          push_cast; ring
        · intro i _ j _ hij
          change Disjoint _ _; rw [Finset.disjoint_left]; intro S hSi hSj
          exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
      change (∑ r : R, (covSet r).card : ℚ) / _ ≤ _
      rw [hsum_split]
      let pairs := (List.range (m + 1)).map fun v =>
        let f := OccLocalTablesL.localFractionLGT m v
        (m.choose v * 3 ^ (m - v) * f.1, 4 ^ m * f.2)
      have hpos_p : ∀ p ∈ pairs, 0 < p.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
        have hvl : v < m + 1 := List.mem_range.mp hv
        have h1 := List.all_eq_true.mp localFractionLGT_den_pos_range (m - 1) (List.mem_range.mpr (by omega))
        have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega)))
        rw [show m - 1 + 1 = m by omega] at h2
        exact Nat.mul_pos (by positivity) h2
      have hlist_eq : (∑ v ∈ Finset.range (m + 1),
          ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
          ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ)) =
          (pairs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
        have hgen (k : Nat) (g : Nat → ℚ) : ∑ v ∈ Finset.range k, g v = ((List.range k).map g).sum := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, ih]
        rw [hgen, List.map_map]; rfl
      rw [hlist_eq]
      obtain ⟨hden_p, hsum_p⟩ := list_rat_sum_check pairs hpos_p
      rw [hsum_p]
      have hchk : tvL160Check m = true := by
        have h1 := List.all_eq_true.mp tvL160_cert_all (m - 1) (List.mem_range.mpr (by omega))
        rwa [show m - 1 + 1 = m by omega] at h1
      have hineq := of_decide_eq_true hchk
      have hdpq : (0 : ℚ) < ((pairs.foldl (fun acc p => acc * p.2) 1 : Nat) : ℚ) := by exact_mod_cast hden_p
      rw [div_le_div_iff₀ hdpq unit_pos_q]
      exact_mod_cast hineq
    · -- `m ≥ 7`: `tvL160 m = UNIT`, trivial `≤ 1`.
      have htv : tvL160 m = UNIT := by unfold tvL160; rw [if_neg (by omega)]
      rw [htv, div_self unit_pos_q.ne', div_le_one hden_pos]
      have hle : (∑ r : R,
          (Finset.univ.filter (fun p : I → Fin 4 × R =>
            ∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1 (fun k => ((word (p i).2).val k).val) j)).card) ≤
          (4 * Fintype.card R) ^ m * Fintype.card R := by
        calc _ ≤ ∑ _r : R, Fintype.card (I → Fin 4 × R) := by
              apply Finset.sum_le_sum; intro r _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
          _ = (4 * Fintype.card R) ^ m * Fintype.card R := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
                Fintype.card_prod, Fintype.card_fin]
              ring
      exact_mod_cast hle

end ClassicalCert

/-! ### 3. Row: weighted guardless local bounds (hypothesis-free modulo the rank map) -/

theorem mult_eq_card_filter {sh : BgsShape} {R : Type*} [Fintype R] [DecidableEq (ValidCW sh)]
    (word : R → ValidCW sh) (a : ValidCW sh) :
    mult word a = (Finset.univ.filter (fun r => word r = a)).card := by
  unfold mult
  congr 1
  ext r
  simp

section Row0F
open ShrincsGolfCandidate.M167_2832.OccLocalWCut0
attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Row round 0: weighted local bound, hypothesis-free** (for any rank map `word` whose fibers
    have the round-0 multiplicities `W`, listed by `wt0` in `enumCW4` order). -/
theorem guardlessLocalBoundW0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w, W w = wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shape0)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm0 l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locGL160 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardlessLocalBoundW_gen hm0 l 6 8 9 9 rfl rfl rfl rfl enumCW0 enumCW0_nodup wt0 row0_len row0_enum
    W hW row0_small placeBaseGL row0_radix (sVoVal true) row0_chk row0_svo_lt (locGL160 true) row0_T
    row0_cert word hword H O U


/-- **Row round 0: average (`umean`) form** (`OccFirewall.umean` unfolded). -/
theorem guardless_local_avg_W0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w, W w = wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shape0)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm0 (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm0 l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  rw [guardless_local_avgR hm0 l word H O U]
  exact guardlessLocalBoundW0 W hW l word hword H O U

end Row0F

section RowMF
open ShrincsGolfCandidate.M167_2832.OccLocalWCutM
attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Row middle rounds: weighted local bound, hypothesis-free.** -/
theorem guardlessLocalBoundWM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w, W w = wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeM)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hmM l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locGL160 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardlessLocalBoundW_gen hmM l 6 7 7 4 rfl rfl rfl rfl enumCWM enumCWM_nodup wtM rowM_len rowM_enum
    W hW rowM_small placeBaseGL rowM_radix (sVoVal false) rowM_chk rowM_svo_lt (locGL160 false) rowM_T
    rowM_cert word hword H O U


/-- **Row middle rounds: average (`umean`) form** (`OccFirewall.umean` unfolded). -/
theorem guardless_local_avg_WM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w, W w = wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeM)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hmM (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hmM l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  rw [guardless_local_avgR hmM l word H O U]
  exact guardlessLocalBoundWM W hW l word hword H O U

end RowMF

/-! ### 4. Canonical row weight functions (the listing `hW` holds by `rfl`) -/

section Canon
open ShrincsGolfCandidate.M167_2832.OccLocalWCut0
open ShrincsGolfCandidate.M167_2832.OccLocalWCutM
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Round-0 multiplicity of a codeword: its `wt0` entry at its `enumCW4` position. -/
def wlawW0 (w : ValidCW shape0) : ℕ := wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0

/-- Middle-round multiplicity of a codeword: its `wtM` entry at its `enumCW4` position. -/
def wlawWM (w : ValidCW shapeM) : ℕ := wtM.getD (enumCWM.idxOf (digOf hmM w)) 0

theorem wlawW0_total : ∑ w, wlawW0 w = 512 := by
  rw [wsum_total hm0 enumCW0 enumCW0_nodup wt0 row0_len row0_enum wlawW0 (fun _ => rfl), row0_sum]

theorem wlawWM_total : ∑ w, wlawWM w = 2048 := by
  rw [wsum_total hmM enumCWM enumCWM_nodup wtM rowM_len rowM_enum wlawWM (fun _ => rfl), rowM_sum]

/-- Round-11 multiplicity of a codeword: its `wtL` entry at its `enumCWL` position. -/
def wlawWL (w : ValidCW shapeL) : ℕ := OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0

theorem wlawWL_total : ∑ w, wlawWL w = 512 := by
  rw [wsumL_total OccLocalWCutL.wtL rowL_len wlawWL (fun _ => rfl), rowL_sum]

/-- **Row round 0, canonical weights**: any rank map whose fibers have the `wt0` multiplicities. -/
theorem guardless_local_avg_wlaw0 (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW shape0) (hword : ∀ a, mult word a = wlawW0 a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm0 (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm0 l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardless_local_avg_W0 wlawW0 (fun _ => rfl) l word hword H O U

/-- **Row middle rounds, canonical weights.** -/
theorem guardless_local_avg_wlawM (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW shapeM) (hword : ∀ a, mult word a = wlawWM a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hmM (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hmM l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardless_local_avg_WM wlawWM (fun _ => rfl) l word hword H O U

end Canon

/-! ### 5. Bool-generic forms (the `is0` interface of `OccDPBridge`) -/

section BoolForms
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Canonical row weights, `is0`-indexed (`wlawW0` for round 0, `wlawWM` for the middle rounds). -/
def wlawW : (is0 : Bool) → ValidCW (if is0 then shape0 else shapeM) → ℕ
  | true => wlawW0
  | false => wlawWM

/-- **Row weighted local bound, `is0`-generic card form** (the weighted `guardlessLocalBound`). -/
theorem guardlessLocalBoundW (is0 : Bool) (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) (hword : ∀ a, mult word a = wlawW is0 a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locGL160 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  cases is0
  · exact guardlessLocalBoundWM wlawWM (fun _ => rfl) l word hword H O U
  · exact guardlessLocalBoundW0 wlawW0 (fun _ => rfl) l word hword H O U

/-- **Row weighted local bound, `is0`-generic average (`umean`) form**: the rank-tape replacement of
    `OccDPBridge.guardless_local_umean` (`umean` unfolded). -/
theorem guardless_local_avg_W (is0 : Bool) (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) (hword : ∀ a, mult word a = wlawW is0 a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  intro sh hm
  rw [guardless_local_avgR hm l word H O U]
  exact guardlessLocalBoundW is0 l word hword H O U

end BoolForms

end ShrincsGolfCandidate.M167_2832.OccLocalCert
