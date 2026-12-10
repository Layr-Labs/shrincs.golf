import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.OccDPBridge
import Mathlib.Data.Real.Basic

/-!
# `M167_2832` (`B_7884_E10`) 3-State 2D PairDP Soundness Bridge (`PairDPBridge.lean`)

Proves the 3-state backward-induction soundness theorem linking `PairDPKernel.pairDPVal q`
(`pairStateRev q 11`) to the exact physical 2-target squared coverage expectation on
`OccFirewall.ForgeDirectFrom H t 0`:
1. `PairLocalCertHypR`: rank-form local 1-target & 2-target certificate hypothesis (the WPAIR gate's
   interface: numerators `OccLocalCert.locNumR` / `loc2NumR` over rank populations read through
   `word0` / `wordM`, denominators `card R`), and `PairTermCertHyp` (terminal `tvL1` / `tvL2`, uniform,
   as filed: `lgtLocal1Bound256`, `lgtLocal2Bound256`).
   **Rank tapes:** the guardless tape entries are the `BgsChoice` ranks (`BgsRank0`, `BgsRankM`) and every
   coverage predicate reads its codeword through `rkWord0` / `rkWordM` (OccDPBridge); no step uses an
   inverse of the rank map, so the steps are generic in the population `Rk` and the map `word`.
2. `umean` probability infrastructure: Cauchy-Schwarz (`umean_cauchy_schwarz`), ordered distinct
   nibble pairs (`NePair`), Pigeonhole bound (`pigeonhole_ne_nibble`), exact trinomial counts
   (`umean_hit_count2_16`), and 1-step expectation layer bounds (`esStep_sound`, `e1Step_sound`,
   `e2Step_sound`).
3. Workhorse local-kernel & Pigeonhole bounds on `covProbZ` (`k1_hit_bound`, `k2_hit_bound`,
   `pigeon_k1_bound`, `pigeon_k2_bound`, `pointwise_k1_bound`).
4. 3-state backward induction (`PairStateBound`) from round 11 (`initPairState_bound`) through
   rounds `10..0` (`stepVs_round_bound`, `stepV1_round_bound`, `stepV2_round_bound`) and root
   projection (`rootProjPair_round_bound`).
5. Final theorems `umean_forgeDirect0_sq_le_pairDPVal_q` and `umean_forgeDirect0_sq_le_pairDPVal`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPBridge

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv cdiv_le_rat binom16Q binom16Q_nonneg
  sum_binom16Q_eq_one binom16Q_vandermonde)
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPKSplitData (locSplitGL256 locSplitGL256_symm locSplitGL256_le_unit)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

/-! ### 1. Rank-Form Local Certificate Hypothesis (`PairLocalCertHypR`) & Terminal Hypothesis (`PairTermCertHyp`)

The guardless rounds read every target and prior codeword through a rank map `word : R → ValidCW sh`
(B's `rkWord0` / `rkWordM` on the rank tapes); under the weighted codeword law this map is not a
bijection, so the local tables are stated over the rank populations (denominators `card R`, the rank
radix) with the rank-form numerators `OccLocalCert.locNumR` (1 target) and `loc2NumR` (2 targets).
The terminal round stays uniform (`ValidCW shapeL`). -/

section ClassicalPairLocalHyp
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Rank-form numerator of the 2-target same-leaf guardless local table (body verbatim from the WPAIR
    gate's `M1WPair.loc2NumR`): target rank PAIR, `H` prior ranks, `O` other-leaf (leaf, rank) pairs,
    `U` cross leaves; codewords read through `word`. At `R = ValidCW sh`, `word = id` it is the filed
    uniform numerator verbatim. -/
noncomputable def loc2NumR {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) {R : Type*} [Fintype R]
    (word : R → ValidCW sh) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] : ℕ :=
  ∑ rp : R × R,
    (Finset.univ.filter (fun q : ((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}) =>
      (∀ d : Fin 4, (∃ h, hitMeetsGL hm (word rp.1) (word (q.1.1 h)) d) ∨
        (∃ o', otherMeetsGL hm l (word rp.1) ((q.1.2 o').1, word (q.1.2 o').2) d) ∨
        crossCoversBlock l q.2 d) ∧
      (∀ d : Fin 4, (∃ h, hitMeetsGL hm (word rp.2) (word (q.1.1 h)) d) ∨
        (∃ o', otherMeetsGL hm l (word rp.2) ((q.1.2 o').1, word (q.1.2 o').2) d) ∨
        crossCoversBlock l q.2 d))).card

/-- Rank-form numerator of the split-leaf (`Vs sne`, `l₁ ≠ l₂`) guardless local table,
    matching `PairDPKSplitCert.locSplitNumR` verbatim. -/
noncomputable def locSplitNumR {sh : BgsShape} (hm : sh.m = 4) {R : Type*} [Fintype R]
    (word : R → ValidCW sh) (V1 V2 O U : Type*) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) : Nat :=
  ∑ lp : {p : Fin 16 × Fin 16 // p.1 ≠ p.2},
    ∑ rp : R × R,
      (Finset.univ.filter (fun q : ((V1 → R) × (V2 → R)) ×
          ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × R) ×
           (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
        (∀ d : Fin 4,
          (∃ h : V1, hitMeetsGL hm (word rp.1) (word (q.1.1 h)) d) ∨
          (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word rp.1).val ⟨i.val, by omega⟩).val)
            lp.val.2 (fun i => ((word (q.1.2 h)).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word rp.1).val ⟨i.val, by omega⟩).val)
            (q.2.1 o').1.val (fun i => ((word (q.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Fin 16, inSibBlock d lp.val.1 x → (a2z = true ∧ x = lp.val.2) ∨ ∃ i : U, (q.2.2 i).val = x)) ∧
        (∀ d : Fin 4,
          (∃ h : V2, hitMeetsGL hm (word rp.2) (word (q.1.2 h)) d) ∨
          (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word rp.2).val ⟨i.val, by omega⟩).val)
            lp.val.1 (fun i => ((word (q.1.1 h)).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word rp.2).val ⟨i.val, by omega⟩).val)
            (q.2.1 o').1.val (fun i => ((word (q.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Fin 16, inSibBlock d lp.val.2 x → (a1z = true ∧ x = lp.val.1) ∨ ∃ i : U, (q.2.2 i).val = x)))).card

structure PairLocalCertHypR (R0 RM : Type) [Fintype R0] [Fintype RM]
    (word0 : R0 → ValidCW shape0) (wordM : RM → ValidCW shapeM)
    (T1 T2 : Bool → ℕ → ℕ → ℕ → ℕ)
    (TS : Bool → ℕ → ℕ → ℕ → Bool → Bool → ℕ → ℕ) : Prop where
  loc1_0 : ∀ (l : Fin 16) (H O U : Type) [Fintype H] [Fintype O] [Fintype U],
    (locNumR hm0 l word0 H O U : ℚ) /
        ((Fintype.card R0 : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T1 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  loc1_M : ∀ (l : Fin 16) (H O U : Type) [Fintype H] [Fintype O] [Fintype U],
    (locNumR hmM l wordM H O U : ℚ) /
        ((Fintype.card RM : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T1 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  loc2_0 : ∀ (l : Fin 16) (H O U : Type) [Fintype H] [Fintype O] [Fintype U],
    (loc2NumR hm0 l word0 H O U : ℚ) /
        ((Fintype.card R0 : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T2 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  loc2_M : ∀ (l : Fin 16) (H O U : Type) [Fintype H] [Fintype O] [Fintype U],
    (loc2NumR hmM l wordM H O U : ℚ) /
        ((Fintype.card RM : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T2 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  locSplit_0 : ∀ (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U] (a1z a2z : Bool),
    (locSplitNumR hm0 word0 V1 V2 O U a1z a2z : ℚ) /
        ((240 : ℚ) * (Fintype.card R0 : ℚ) ^ (Fintype.card V1 + Fintype.card V2 + Fintype.card O + 2) *
          (14 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (TS true (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  locSplit_M : ∀ (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U] (a1z a2z : Bool),
    (locSplitNumR hmM wordM V1 V2 O U a1z a2z : ℚ) /
        ((240 : ℚ) * (Fintype.card RM : ℚ) ^ (Fintype.card V1 + Fintype.card V2 + Fintype.card O + 2) *
          (14 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (TS false (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) : ℚ) / (PUNIT : ℚ)

/-- Rank-form terminal (round-11 Mode 3 `L = 2` guarded + `lgt`) local bounds, matching
    `PairDPLocalCert.lgtLocal1Bound256W` / `lgtLocal2Bound256W` verbatim. -/
structure PairTermCertHypR (RL : Type) [Fintype RL] (wordL : RL → ValidCW shapeL) : Prop where
  tvL1 : ∀ (l : Fin 4) (I : Type) [Fintype I],
    ((∑ r : RL,
        (Finset.univ.filter (fun p : I → Fin 4 × RL =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((wordL r).val k).val) (p i).1 (fun k => ((wordL (p i).2).val k).val) j)).card : ℚ) /
      ((4 * Fintype.card RL : ℚ) ^ Fintype.card I * (Fintype.card RL : ℚ))) ≤
      (tvL1_256 (Fintype.card I) : ℚ) / (PUNIT : ℚ)
  tvL2 : ∀ (I : Type) [Fintype I],
    ((∑ x : (Fin 4 × RL) × (Fin 4 × RL),
        (Finset.univ.filter (fun p : I → Fin 4 × RL =>
          (∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT x.1.1 (fun k => ((wordL x.1.2).val k).val) (p i).1 (fun k => ((wordL (p i).2).val k).val) j) ∧
          (∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT x.2.1 (fun k => ((wordL x.2.2).val k).val) (p i).1 (fun k => ((wordL (p i).2).val k).val) j))).card : ℚ) /
      ((4 * Fintype.card RL : ℚ) ^ (Fintype.card I + 2))) ≤
      (tvL2_256 (Fintype.card I) : ℚ) / (PUNIT : ℚ)

end ClassicalPairLocalHyp

/-! ### 2. `PairState` Invariants & Pure-`ℚ` Rounding / Probability Helpers -/

def pairStateMinMcapInv (st : PairState) : Prop :=
  (∀ z m, st.vs z (min m MCAP) = st.vs z m) ∧
  (∀ z m1 m2, st.v1 z (min m1 MCAP) (min m2 MCAP) = st.v1 z m1 m2) ∧
  (∀ z1 m1 z2 m2, st.v2 z1 (min m1 MCAP) z2 (min m2 MCAP) = st.v2 z1 m1 z2 m2)

theorem tvL1_256_min_mcap (m : Nat) : tvL1_256 (min m MCAP) = tvL1_256 m := by
  unfold tvL1_256 MCAP
  by_cases hm : m < 7
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega), if_neg (by omega), if_neg hm]

theorem tvL2_256_min_mcap (m : Nat) : tvL2_256 (min m MCAP) = tvL2_256 m := by
  unfold tvL2_256 MCAP
  by_cases hm : m < 7
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega), if_neg (by omega), if_neg hm]

theorem initPairState_minMcapInv : pairStateMinMcapInv initPairState := by
  refine ⟨fun _ m => ?_, fun _ m1 m2 => ?_, fun _ m1 _ m2 => ?_⟩
  · simp [initPairState]
  · simp [initPairState]
  · simp [initPairState]

theorem stepPairDef_minMcapInv (q : Nat) (is0 : Bool) (st : PairState) :
    pairStateMinMcapInv (stepPairDef q is0 st) := by
  refine ⟨fun z m => ?_, fun z m1 m2 => ?_, fun z1 m1 z2 m2 => ?_⟩
  · simp [stepPairDef, stepVsDef]
  · simp [stepPairDef, stepV1Def]
  · simp [stepPairDef, stepV2Def]

theorem pairStateRev_minMcapInv (q : Nat) : ∀ d, pairStateMinMcapInv (pairStateRev q d)
  | 0 => initPairState_minMcapInv
  | d + 1 => stepPairDef_minMcapInv q (d == 10) (pairStateRev q d)

theorem min_one_le_cdiv_16PUNIT {E : ℚ} {A : Nat} (h1 : E ≤ 1)
    (hA : E ≤ (A : ℚ) / (16 * (PUNIT : ℚ) * (PUNIT : ℚ))) :
    E ≤ ((min PUNIT (cdiv A (16 * PUNIT)) : Nat) : ℚ) / (PUNIT : ℚ) := by
  rcases le_total PUNIT (cdiv A (16 * PUNIT)) with h | h
  · rw [Nat.min_eq_left h, div_self pUnit_pos_q.ne']; exact h1
  · rw [Nat.min_eq_right h]
    refine hA.trans ?_
    have hpos : 0 < 16 * PUNIT := Nat.mul_pos (by decide) pUnit_pos_nat
    have hc := cdiv_le_rat A (16 * PUNIT) hpos
    have hdiv := div_le_div_of_nonneg_right hc pUnit_pos_q.le
    refine le_trans (le_of_eq ?_) hdiv
    push_cast; ring

theorem min_one_le_cdiv_16 {E : ℚ} {A : Nat} (h1 : E ≤ 1)
    (hA : E ≤ (A : ℚ) / (16 * (PUNIT : ℚ))) :
    E ≤ ((min PUNIT (cdiv A 16) : Nat) : ℚ) / (PUNIT : ℚ) := by
  rcases le_total PUNIT (cdiv A 16) with h | h
  · rw [Nat.min_eq_left h, div_self pUnit_pos_q.ne']; exact h1
  · rw [Nat.min_eq_right h]
    refine hA.trans ?_
    have hc := cdiv_le_rat A 16 (by decide)
    have hdiv := div_le_div_of_nonneg_right hc pUnit_pos_q.le
    refine le_trans (le_of_eq ?_) hdiv
    push_cast; ring

theorem ind_mul_ind_iff {P1 P2 Q1 Q2 : Prop}
    [Decidable P1] [Decidable P2] [Decidable (Q1 ∧ Q2)] (h1 : P1 ↔ Q1) (h2 : P2 ↔ Q2) :
    (if P1 then (1 : ℚ) else 0) * (if P2 then (1 : ℚ) else 0) =
      if Q1 ∧ Q2 then (1 : ℚ) else 0 := by
  by_cases c1 : P1 <;> by_cases c2 : P2 <;> simp [c1, c2, h1.mp, h2.mp, mt h1.mpr, mt h2.mpr]

private theorem ind_mul_sq_eq {P : Prop} [Decidable P] (a b : ℚ) :
    ((if P then (1 : ℚ) else 0) * a) * ((if P then (1 : ℚ) else 0) * b) =
      (if P then (1 : ℚ) else 0) * (a * b) := by
  by_cases c : P <;> simp [c]

private theorem ind_sq_eq {P : Prop} [Decidable P] (a : ℚ) :
    ((if P then (1 : ℚ) else 0) * a) ^ 2 = (if P then (1 : ℚ) else 0) * a ^ 2 := by
  by_cases c : P <;> simp [c]

private theorem umean_fintype_congr_fun {A : Type*} (i1 i2 : Fintype A) {f g : A → ℚ}
    (h : ∀ a, f a = g a) : @umean A i1 f = @umean A i2 g := by
  rw [umean_fintype_congr i1 i2 f]; exact @umean_congr A i2 f g h

theorem min_unit_ceilSqrt512_unit : min PUNIT (ceilSqrt512 (PUNIT * PUNIT)) = PUNIT := by
  apply Nat.min_eq_left
  have hsq := le_ceilSqrt512_sq (PUNIT * PUNIT)
  by_contra hlt
  have h1 : ceilSqrt512 (PUNIT * PUNIT) < PUNIT := Nat.lt_of_not_ge hlt
  have h2 : ceilSqrt512 (PUNIT * PUNIT) * ceilSqrt512 (PUNIT * PUNIT) < PUNIT * PUNIT :=
    Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt h1) pUnit_pos_nat
  omega

theorem umean_sq_eq {A : Type*} [Fintype A] (f : A → ℚ) :
    (umean A f) ^ 2 = umean A (fun a₁ => umean A fun a₂ => f a₁ * f a₂) := by
  rw [sq, ← umean_prod_mul, umean_prod]

theorem umean_cauchy_schwarz {A : Type*} [Fintype A] (f g : A → ℚ) :
    (umean A (fun a => f a * g a)) ^ 2 ≤
      umean A (fun a => f a ^ 2) * umean A (fun a => g a ^ 2) := by
  unfold umean
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hnonneg : (0 : ℚ) ≤ ∑ a : A, ∑ b : A, (f a * g b - f b * g a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a : A, ∑ b : A, (f a * g b - f b * g a) ^ 2 =
      2 * ((∑ a : A, f a ^ 2) * (∑ b : A, g b ^ 2) - (∑ a : A, f a * g a) ^ 2) := by
    have hterm : ∀ a b : A, (f a * g b - f b * g a) ^ 2 =
        f a ^ 2 * g b ^ 2 + f b ^ 2 * g a ^ 2 - 2 * ((f a * g a) * (f b * g b)) := fun a b => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]; ring
  linarith

/-! ### 3. Disjoint 3-Way Partition & Ordered Distinct Nibble Pairs (`NePair`) -/

def funSplit3Equiv {α A : Type*} [DecidableEq α] (S₁ S₂ : Finset α) (hdisj : Disjoint S₁ S₂) :
    (α → A) ≃ (S₁ → A) × (S₂ → A) × ({i : α // i ∉ S₁ ∧ i ∉ S₂} → A) where
  toFun f := (fun i => f i.val, fun i => f i.val, fun i => f i.val)
  invFun p i :=
    if h1 : i ∈ S₁ then p.1 ⟨i, h1⟩
    else if h2 : i ∈ S₂ then p.2.1 ⟨i, h2⟩
    else p.2.2 ⟨i, ⟨h1, h2⟩⟩
  left_inv f := by
    funext i; by_cases h1 : i ∈ S₁
    · simp [h1]
    · by_cases h2 : i ∈ S₂ <;> simp [h1, h2]
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext ⟨i, h1⟩; simp [h1]
    · funext ⟨i, h2⟩
      have h1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj h2
      simp [h1, h2]
    · funext ⟨i, ⟨h1, h2⟩⟩; simp [h1, h2]

theorem umean_split3_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (S₁ S₂ : Finset α) (hdisj : Disjoint S₁ S₂) (f : (α → A) → ℚ) :
    umean (α → A) f =
      umean (S₁ → A) fun g₁ => umean (S₂ → A) fun g₂ =>
        umean ({i : α // i ∉ S₁ ∧ i ∉ S₂} → A) fun g₃ =>
          f ((funSplit3Equiv S₁ S₂ hdisj).symm (g₁, g₂, g₃)) := by
  rw [← umean_equiv (funSplit3Equiv S₁ S₂ hdisj).symm, umean_prod]
  exact umean_congr fun _ => umean_prod _

abbrev NePair : Type := {p : Nibble × Nibble // p.1 ≠ p.2}

def nePairEquiv : NePair ≃ Σ l₁ : Nibble, {l₂ : Nibble // l₂ ≠ l₁} where
  toFun p := ⟨p.val.1, ⟨p.val.2, p.property.symm⟩⟩
  invFun q := ⟨(q.1, q.2.val), q.2.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def nePairSwap : NePair ≃ NePair where
  toFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  invFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_ne_nibble (l : Nibble) : Fintype.card {x : Nibble // x ≠ l} = 15 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

theorem card_nePair : Fintype.card NePair = 240 := by
  rw [Fintype.card_congr nePairEquiv, Fintype.card_sigma]
  simp

theorem card_ne_pair_nibble {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂) :
    Fintype.card {x : Nibble // x ≠ l₁ ∧ x ≠ l₂} = 14 := by
  let e : {x : Nibble // x ≠ l₁ ∧ x ≠ l₂} ≃ {x : {y : Nibble // y ≠ l₁} // x ≠ ⟨l₂, hne.symm⟩} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.val.val, ⟨x.val.property, fun h => x.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, card_ne_nibble, Fintype.card_unique]

private theorem card_subtype_not_mem_disj {α : Type*} [Fintype α] [DecidableEq α]
    {H₁ H₂ : Finset α} (hdisj : Disjoint H₁ H₂) :
    Fintype.card {i : α // i ∉ H₁ ∧ i ∉ H₂} = Fintype.card α - H₁.card - H₂.card := by
  let e : {i : α // i ∉ H₁ ∧ i ∉ H₂} ≃ {i : α // i ∉ H₁ ∪ H₂} :=
    { toFun := fun x => ⟨x.val, by simp [x.property.1, x.property.2]⟩
      invFun := fun x => ⟨x.val, by have h := x.property; simp only [Finset.mem_union, not_or] at h; exact h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_union_of_disjoint hdisj]
  omega

theorem umean_hit_fiber2_16 {α : Type*} [Fintype α] [DecidableEq α]
    {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂) (f : (α → Nibble) → ℚ) :
    umean (α → Nibble) f =
      ∑ H₁ ∈ (Finset.univ : Finset α).powerset,
        ∑ H₂ ∈ (Finset.univ \ H₁).powerset,
          ((14 : ℚ) ^ (Fintype.card α - H₁.card - H₂.card) / (16 : ℚ) ^ Fintype.card α) *
          umean ({i : α // i ∉ H₁ ∧ i ∉ H₂} → {x : Nibble // x ≠ l₁ ∧ x ≠ l₂}) (fun g =>
            f (fun i =>
              if h1 : i ∈ H₁ then l₁
              else if h2 : i ∈ H₂ then l₂
              else (g ⟨i, ⟨h1, h2⟩⟩).val)) := by
  classical
  let hit₁ (r : α → Nibble) : Finset α := Finset.univ.filter fun i => r i = l₁
  let hit₂ (r : α → Nibble) : Finset α := Finset.univ.filter fun i => r i = l₂
  let pairs : Finset (Σ _ : Finset α, Finset α) :=
    (Finset.univ : Finset α).powerset.sigma fun H₁ => (Finset.univ \ H₁).powerset
  have huniv : (Finset.univ : Finset (α → Nibble)) =
      pairs.biUnion (fun p => Finset.univ.filter fun r => hit₁ r = p.1 ∧ hit₂ r = p.2) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    refine ⟨⟨hit₁ r, hit₂ r⟩, ?_, rfl, rfl⟩
    simp only [pairs, Finset.mem_sigma, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h1
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hi).2)
  have hpart : (∑ r : α → Nibble, f r) =
      ∑ H₁ ∈ (Finset.univ : Finset α).powerset,
        ∑ H₂ ∈ (Finset.univ \ H₁).powerset,
          ∑ r ∈ Finset.univ.filter (fun r : α → Nibble => hit₁ r = H₁ ∧ hit₂ r = H₂), f r := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion]
    · simp only [pairs, Finset.sum_sigma]
    · intro p₁ _ p₂ _ hneP
      change Disjoint _ _; rw [Finset.disjoint_left]; intro r h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hneP (Sigma.ext (h1'.1.symm.trans h2'.1) (heq_of_eq (h1'.2.symm.trans h2'.2)))
  have hfib (H₁ : Finset α) (H₂ : Finset α) (hH₂ : H₂ ∈ (Finset.univ \ H₁).powerset) :
      (∑ r ∈ Finset.univ.filter (fun r : α → Nibble => hit₁ r = H₁ ∧ hit₂ r = H₂), f r) =
      (14 : ℚ) ^ (Fintype.card α - H₁.card - H₂.card) *
        umean ({i : α // i ∉ H₁ ∧ i ∉ H₂} → {x : Nibble // x ≠ l₁ ∧ x ≠ l₂}) (fun g =>
          f (fun i =>
            if h1 : i ∈ H₁ then l₁
            else if h2 : i ∈ H₂ then l₂
            else (g ⟨i, ⟨h1, h2⟩⟩).val)) := by
    have hdisj : Disjoint H₁ H₂ := by
      rw [Finset.disjoint_right]; intro i hi
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH₂ hi)).2
    have hbij : (∑ r ∈ Finset.univ.filter (fun r : α → Nibble => hit₁ r = H₁ ∧ hit₂ r = H₂), f r) =
        ∑ g : {i : α // i ∉ H₁ ∧ i ∉ H₂} → {x : Nibble // x ≠ l₁ ∧ x ≠ l₂},
          f (fun i =>
            if h1 : i ∈ H₁ then l₁
            else if h2 : i ∈ H₂ then l₂
            else (g ⟨i, ⟨h1, h2⟩⟩).val) := by
      refine Finset.sum_bij (fun r hr => fun i : {i : α // i ∉ H₁ ∧ i ∉ H₂} => ⟨r i.val, ⟨by
          intro heq
          have hm : i.val ∈ hit₁ r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          exact i.property.1 ((Finset.mem_filter.mp hr).2.1 ▸ hm), by
          intro heq
          have hm : i.val ∈ hit₂ r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          exact i.property.2 ((Finset.mem_filter.mp hr).2.2 ▸ hm)⟩⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ hfun
        funext i
        have h1' := (Finset.mem_filter.mp hr₁).2
        have h2' := (Finset.mem_filter.mp hr₂).2
        by_cases h1 : i ∈ H₁
        · have m1 : i ∈ hit₁ r₁ := h1'.1.symm ▸ h1
          have m2 : i ∈ hit₁ r₂ := h2'.1.symm ▸ h1
          exact (Finset.mem_filter.mp m1).2.trans (Finset.mem_filter.mp m2).2.symm
        · by_cases h2 : i ∈ H₂
          · have m1 : i ∈ hit₂ r₁ := h1'.2.symm ▸ h2
            have m2 : i ∈ hit₂ r₂ := h2'.2.symm ▸ h2
            exact (Finset.mem_filter.mp m1).2.trans (Finset.mem_filter.mp m2).2.symm
          · exact congrArg Subtype.val (congrFun hfun ⟨i, ⟨h1, h2⟩⟩)
      · intro g _
        refine ⟨fun i => if h1 : i ∈ H₁ then l₁ else if h2 : i ∈ H₂ then l₂ else (g ⟨i, ⟨h1, h2⟩⟩).val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · ext i; simp only [hit₁, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : i ∈ H₁
            · simp [h1]
            · by_cases h2 : i ∈ H₂
              · simp [h1, h2, hne.symm]
              · simp [h1, h2, (g ⟨i, ⟨h1, h2⟩⟩).property.1]
          · ext i; simp only [hit₂, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : i ∈ H₁
            · have hn2 : i ∉ H₂ := Finset.disjoint_left.mp hdisj h1
              simp [h1, hn2, hne]
            · by_cases h2 : i ∈ H₂
              · simp [h1, h2]
              · simp [h1, h2, (g ⟨i, ⟨h1, h2⟩⟩).property.2]
        · funext ⟨i, ⟨h1, h2⟩⟩; apply Subtype.ext; simp [h1, h2]
      · intro r hr
        have h' := (Finset.mem_filter.mp hr).2
        congr 1; funext i
        by_cases h1 : i ∈ H₁
        · have m1 : i ∈ hit₁ r := h'.1.symm ▸ h1
          simp [h1, (Finset.mem_filter.mp m1).2]
        · by_cases h2 : i ∈ H₂
          · have m2 : i ∈ hit₂ r := h'.2.symm ▸ h2
            simp [h1, h2, (Finset.mem_filter.mp m2).2]
          · simp [h1, h2]
    rw [hbij]
    unfold umean
    rw [Fintype.card_fun, card_ne_pair_nibble hne, card_subtype_not_mem_disj hdisj]
    have h14 : ((14 ^ (Fintype.card α - H₁.card - H₂.card) : Nat) : ℚ) ≠ 0 := by positivity
    push_cast; field_simp [h14]
  conv_lhs =>
    unfold umean
    rw [hpart, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun H₁ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
  rw [hfib H₁ H₂ hH₂]
  ring

private theorem sum_powerset_disj_card {α : Type*} [Fintype α] [DecidableEq α]
    {n : Nat} (hn : Fintype.card α = n) (G : Nat → Nat → ℚ) :
    ∑ H₁ ∈ (Finset.univ : Finset α).powerset,
      ∑ H₂ ∈ (Finset.univ \ H₁).powerset,
        ((14 : ℚ) ^ (Fintype.card α - H₁.card - H₂.card) / (16 : ℚ) ^ Fintype.card α) * G H₁.card H₂.card =
    ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n - k₁ + 1),
      multinom16Q n k₁ k₂ * G k₁ k₂ := by
  have hinner (H₁ : Finset α) :
      ∑ H₂ ∈ (Finset.univ \ H₁).powerset,
        ((14 : ℚ) ^ (Fintype.card α - H₁.card - H₂.card) / (16 : ℚ) ^ Fintype.card α) * G H₁.card H₂.card =
      ∑ k₂ ∈ Finset.range (n - H₁.card + 1),
        ((n - H₁.card).choose k₂ : ℚ) *
          ((14 : ℚ) ^ (n - H₁.card - k₂) / (16 : ℚ) ^ n) * G H₁.card k₂ := by
    have hcard_sdiff : (Finset.univ \ H₁).card = n - H₁.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n - H₁.card + 1))
      (fun H₂ hH₂ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        rw [← hcard_sdiff]; exact Finset.card_le_card (Finset.mem_powerset.mp hH₂))))]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.powersetCard_eq_filter]
    have hc : ∑ H₂ ∈ (Finset.univ \ H₁).powersetCard k₂,
        ((14 : ℚ) ^ (Fintype.card α - H₁.card - H₂.card) / (16 : ℚ) ^ Fintype.card α) * G H₁.card H₂.card =
        ((Finset.univ \ H₁).powersetCard k₂).card •
          (((14 : ℚ) ^ (n - H₁.card - k₂) / (16 : ℚ) ^ n) * G H₁.card k₂) := by
      rw [Finset.sum_congr rfl (fun H₂ hH₂ => by rw [(Finset.mem_powersetCard.mp hH₂).2, hn]), Finset.sum_const]
    rw [hc, Finset.card_powersetCard, hcard_sdiff, nsmul_eq_mul]; ring
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (fun H₁ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by rw [← hn]; exact Finset.card_le_univ H₁)))]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [← Finset.powersetCard_eq_filter]
  have hc : ∑ H₁ ∈ (Finset.univ : Finset α).powersetCard k₁,
      ∑ k₂ ∈ Finset.range (n - H₁.card + 1),
        ((n - H₁.card).choose k₂ : ℚ) * ((14 : ℚ) ^ (n - H₁.card - k₂) / (16 : ℚ) ^ n) * G H₁.card k₂ =
      ((Finset.univ : Finset α).powersetCard k₁).card •
        ∑ k₂ ∈ Finset.range (n - k₁ + 1),
          ((n - k₁).choose k₂ : ℚ) * ((14 : ℚ) ^ (n - k₁ - k₂) / (16 : ℚ) ^ n) * G k₁ k₂ := by
    rw [Finset.sum_congr rfl (fun H₁ hH₁ => by rw [(Finset.mem_powersetCard.mp hH₁).2]), Finset.sum_const]
  rw [hc, Finset.card_powersetCard, Finset.card_univ, hn, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  unfold multinom16Q; push_cast; ring


theorem umean_nePair_eq (f : Nibble → Nibble → ℚ) :
    umean NePair (fun p => f p.val.1 p.val.2) =
      umean Nibble (fun l₁ => umean {l₂ : Nibble // l₂ ≠ l₁} fun l₂ => f l₁ l₂.val) := by
  unfold umean
  dsimp only
  rw [Fintype.sum_equiv nePairEquiv (fun p => f p.val.1 p.val.2) (fun q => f q.1 q.2.val) (fun _ => rfl),
      Fintype.sum_sigma, card_nePair]
  simp only [card_ne_nibble, Fintype.card_fin, ← Finset.sum_div, div_div]
  norm_num

theorem umean_nePair_swap (f : Nibble → Nibble → ℚ) :
    umean NePair (fun p => f p.val.2 p.val.1) = umean NePair (fun p => f p.val.1 p.val.2) :=
  umean_equiv nePairSwap (fun p => f p.val.1 p.val.2)

theorem umean_nibble_pair_split (f : Nibble → Nibble → ℚ) :
    umean Nibble (fun l₁ => umean Nibble fun l₂ => f l₁ l₂) =
      (1 / 16 : ℚ) * umean Nibble (fun l => f l l) +
      (15 / 16 : ℚ) * umean NePair (fun p => f p.val.1 p.val.2) := by
  rw [umean_nePair_eq]
  have hper (l₁ : Nibble) :
      umean Nibble (fun l₂ => f l₁ l₂) =
        (1 / 16 : ℚ) * f l₁ l₁ + (15 / 16 : ℚ) * umean {l₂ : Nibble // l₂ ≠ l₁} (fun l₂ => f l₁ l₂.val) := by
    unfold umean
    rw [Fintype.card_fin, card_ne_nibble]
    have hsplit : ∑ l₂ : Nibble, f l₁ l₂ =
        f l₁ l₁ + ∑ l₂ : {x : Nibble // x ≠ l₁}, f l₁ l₂.val := by
      rw [← Finset.add_sum_erase Finset.univ (fun l₂ => f l₁ l₂) (Finset.mem_univ l₁)]
      congr 1
      refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    rw [hsplit]; push_cast; ring
  simp_rw [hper, umean_add, umean_mul_left]

/-- Exact integer-floor Pigeonhole bound over `l₂ ≠ l₁` at fixed `r : α → Nibble`. -/
theorem pigeonhole_ne_nibble {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → Nibble) (l₁ : Nibble) {a b : Nat}
    (ha : (Finset.univ.filter fun i : α => r i = l₁).card = a) (hb : 0 < b) :
    umean {l₂ : Nibble // l₂ ≠ l₁} (fun l₂ =>
      if (Finset.univ.filter fun i : α => r i = l₂.val).card = b then (1 : ℚ) else 0) ≤
      (((Fintype.card α - a) / b : Nat) : ℚ) / 15 := by
  unfold umean
  rw [card_ne_nibble, Finset.sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  suffices hnat :
      (Finset.univ.filter fun l₂ : {y : Nibble // y ≠ l₁} =>
        (Finset.univ.filter fun i : α => r i = l₂.val).card = b).card ≤
      (Fintype.card α - a) / b by
    exact_mod_cast hnat
  rw [Nat.le_div_iff_mul_le hb]
  let S := Finset.univ.filter fun l₂ : {y : Nibble // y ≠ l₁} =>
    (Finset.univ.filter fun i : α => r i = l₂.val).card = b
  have hmul : S.card * b = ∑ l₂ ∈ S, (Finset.univ.filter fun i : α => r i = l₂.val).card := by
    calc S.card * b = ∑ _l₂ ∈ S, b := by simp
      _ = ∑ l₂ ∈ S, (Finset.univ.filter fun i : α => r i = l₂.val).card :=
          Finset.sum_congr rfl fun l₂ hl₂ => (Finset.mem_filter.mp hl₂).2.symm
  rw [hmul, ← Finset.card_biUnion]
  · have hsub : S.biUnion (fun l₂ => Finset.univ.filter fun i : α => r i = l₂.val) ⊆
        Finset.univ \ (Finset.univ.filter fun i : α => r i = l₁) := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨l₂, _, hri⟩
      have heq : r i = l₂.val := (Finset.mem_filter.mp hri).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hbad
      exact l₂.property (heq.symm.trans (Finset.mem_filter.mp hbad).2)
    calc (S.biUnion (fun l₂ => Finset.univ.filter fun i : α => r i = l₂.val)).card
        ≤ (Finset.univ \ (Finset.univ.filter fun i : α => r i = l₁)).card := Finset.card_le_card hsub
      _ = Fintype.card α - a := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ha]
  · intro x _ y _ hxy
    change Disjoint _ _; rw [Finset.disjoint_left]; intro i hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    exact hxy (Subtype.ext (h1.symm.trans h2))

/-! ### 4. Exact Trinomial Count (`umean_hit_count2_16`) & 1-Step Expectation Layers -/

private theorem umean_hit_count_sub15 {α : Type*} [Fintype α] [DecidableEq α]
    (l₁ : Nibble) (l₂ : {x : Nibble // x ≠ l₁}) (G : Nat → ℚ) :
    umean (α → {x : Nibble // x ≠ l₁}) (fun g =>
      G (Finset.univ.filter fun i : α => g i = l₂).card) =
      ∑ b ∈ Finset.range (Fintype.card α + 1),
        (((Fintype.card α).choose b * 14 ^ (Fintype.card α - b) : Nat) : ℚ) /
          (15 : ℚ) ^ Fintype.card α * G b := by
  classical
  let hit (g : α → {x : Nibble // x ≠ l₁}) : Finset α := Finset.univ.filter fun i => g i = l₂
  have hcard14 : Fintype.card {x : {y : Nibble // y ≠ l₁} // x ≠ l₂} = 14 := by
    rw [Fintype.card_subtype_compl, card_ne_nibble, Fintype.card_unique]
  have hsum_part : (∑ g : α → {x : Nibble // x ≠ l₁}, G (hit g).card) =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ∑ g ∈ Finset.univ.filter (fun g : α → {x : Nibble // x ≠ l₁} => hit g = H), G H.card := by
    have huniv : (Finset.univ : Finset (α → {x : Nibble // x ≠ l₁})) =
        (Finset.univ : Finset α).powerset.biUnion
          (fun H => Finset.univ.filter fun g => hit g = H) := by
      ext g; simp [hit]
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.mp hg).2]
    · intro H₁ _ H₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib_card (H : Finset α) :
      (Finset.univ.filter (fun g : α → {x : Nibble // x ≠ l₁} => hit g = H)).card =
        14 ^ (Fintype.card α - H.card) := by
    have hbij : (Finset.univ.filter (fun g : α → {x : Nibble // x ≠ l₁} => hit g = H)).card =
        Fintype.card ({i : α // i ∉ H} → {x : {y : Nibble // y ≠ l₁} // x ≠ l₂}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg => fun i : {i : α // i ∉ H} => ⟨g i.val, by
          intro heq
          have hm : i.val ∈ hit g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          exact i.property ((Finset.mem_filter.mp hg).2 ▸ hm)⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ h1 g₂ h2 hfun
        funext i
        by_cases hi : i ∈ H
        · have h1m : i ∈ hit g₁ := (Finset.mem_filter.mp h1).2.symm ▸ hi
          have h2m : i ∈ hit g₂ := (Finset.mem_filter.mp h2).2.symm ▸ hi
          exact (Finset.mem_filter.mp h1m).2.trans (Finset.mem_filter.mp h2m).2.symm
        · exact congrArg Subtype.val (congrFun hfun ⟨i, hi⟩)
      · intro f _
        refine ⟨fun i => if hi : i ∈ H then l₂ else (f ⟨i, hi⟩).val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext i; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ H
          · simp [hi]
          · simp [hi, (f ⟨i, hi⟩).property]
        · funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]
    rw [hbij, Fintype.card_fun, hcard14, Fintype.card_subtype_compl, Fintype.card_coe]
  unfold umean
  rw [hsum_part, Fintype.card_fun, card_ne_nibble, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hfib_card]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
    (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.powersetCard_eq_filter]
  have hconst : ∑ H ∈ (Finset.univ : Finset α).powersetCard b,
      ((14 ^ (Fintype.card α - H.card) : Nat) : ℚ) * G H.card =
      ((Finset.univ : Finset α).powersetCard b).card •
        (((14 ^ (Fintype.card α - b) : Nat) : ℚ) * G b) := by
    rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_powersetCard.mp hH).2]), Finset.sum_const]
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  push_cast; ring

theorem umean_hit_count2_16 {α : Type*} [Fintype α] [DecidableEq α]
    {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂) (G : Nat → Nat → ℚ) :
    umean (α → Nibble) (fun r =>
      G (Finset.univ.filter fun i : α => r i = l₁).card
        (Finset.univ.filter fun i : α => r i = l₂).card) =
      ∑ a ∈ Finset.range (Fintype.card α + 1),
        ∑ b ∈ Finset.range (Fintype.card α - a + 1),
          multinom16Q (Fintype.card α) a b * G a b := by
  rw [umean_hit_fiber16 l₁]
  have hinner (H : Finset α) :
      umean ({i : α // i ∉ H} → {x : Nibble // x ≠ l₁}) (fun g =>
        G (Finset.univ.filter fun i : α => (if hi : i ∈ H then l₁ else (g ⟨i, hi⟩).val) = l₁).card
          (Finset.univ.filter fun i : α => (if hi : i ∈ H then l₁ else (g ⟨i, hi⟩).val) = l₂).card) =
      ∑ b ∈ Finset.range (Fintype.card α - H.card + 1),
        ((((Fintype.card α - H.card).choose b * 14 ^ (Fintype.card α - H.card - b) : Nat) : ℚ) /
          (15 : ℚ) ^ (Fintype.card α - H.card)) * G H.card b := by
    have hrew (g : {i : α // i ∉ H} → {x : Nibble // x ≠ l₁}) :
        (Finset.univ.filter fun i : α => (if hi : i ∈ H then l₁ else (g ⟨i, hi⟩).val) = l₁).card = H.card ∧
        (Finset.univ.filter fun i : α => (if hi : i ∈ H then l₁ else (g ⟨i, hi⟩).val) = l₂).card =
          (Finset.univ.filter fun i : {i : α // i ∉ H} => g i = ⟨l₂, hne.symm⟩).card := by
      constructor
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (g ⟨i, hi⟩).property]
      · refine Finset.card_bij (fun i hi => ⟨i, by
            have h1 := (Finset.mem_filter.mp hi).2
            intro hmem; simp only [hmem, ↓reduceDIte] at h1; exact hne h1⟩) ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).2
          have hnot : i ∉ H := fun hmem => by simp only [hmem, ↓reduceDIte] at h1; exact hne h1
          simp only [hnot, ↓reduceDIte] at h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h1⟩
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro ⟨i, hi⟩ h
          have h1 := congrArg Subtype.val (Finset.mem_filter.mp h).2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi, h1]⟩, rfl⟩
    have hcongr : umean ({i : α // i ∉ H} → {x : Nibble // x ≠ l₁}) (fun g =>
          G (Finset.univ.filter fun i : α => (if hi : i ∈ H then l₁ else (g ⟨i, hi⟩).val) = l₁).card
            (Finset.univ.filter fun i : α => (if hi : i ∈ H then l₁ else (g ⟨i, hi⟩).val) = l₂).card) =
        umean ({i : α // i ∉ H} → {x : Nibble // x ≠ l₁}) (fun g =>
          G H.card (Finset.univ.filter fun i : {i : α // i ∉ H} => g i = ⟨l₂, hne.symm⟩).card) :=
      umean_congr fun g => by rw [(hrew g).1, (hrew g).2]
    rw [hcongr, umean_hit_count_sub15 l₁ ⟨l₂, hne.symm⟩ (G H.card)]
    have hc : Fintype.card {i : α // i ∉ H} = Fintype.card α - H.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hc]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
    (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.powersetCard_eq_filter]
  have hconst : ∑ H ∈ (Finset.univ : Finset α).powersetCard a,
      ((15 : ℚ) ^ (Fintype.card α - H.card) / (16 : ℚ) ^ Fintype.card α) *
        ∑ b ∈ Finset.range (Fintype.card α - H.card + 1),
          ((((Fintype.card α - H.card).choose b * 14 ^ (Fintype.card α - H.card - b) : Nat) : ℚ) /
            (15 : ℚ) ^ (Fintype.card α - H.card)) * G H.card b =
      ((Finset.univ : Finset α).powersetCard a).card •
        (((15 : ℚ) ^ (Fintype.card α - a) / (16 : ℚ) ^ Fintype.card α) *
          ∑ b ∈ Finset.range (Fintype.card α - a + 1),
            ((((Fintype.card α - a).choose b * 14 ^ (Fintype.card α - a - b) : Nat) : ℚ) /
              (15 : ℚ) ^ (Fintype.card α - a)) * G a b) := by
    rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_powersetCard.mp hH).2]), Finset.sum_const]
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h15 : (15 : ℚ) ^ (Fintype.card α - a) ≠ 0 := by positivity
  unfold multinom16Q
  push_cast
  field_simp [h15]

theorem umean_hit_pair_ind {α : Type*} [Fintype α] [DecidableEq α]
    {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂) (a b : Nat) :
    umean (α → Nibble) (fun r =>
      if (Finset.univ.filter fun i : α => r i = l₁).card = a ∧
         (Finset.univ.filter fun i : α => r i = l₂).card = b then (1 : ℚ) else 0) =
      multinom16Q (Fintype.card α) a b := by
  let G : Nat → Nat → ℚ := fun a' b' => if a' = a ∧ b' = b then 1 else 0
  change umean (α → Nibble) (fun r =>
    G (Finset.univ.filter fun i : α => r i = l₁).card
      (Finset.univ.filter fun i : α => r i = l₂).card) = _
  rw [umean_hit_count2_16 hne G]
  dsimp only [G]
  by_cases hab : a ≤ Fintype.card α ∧ b ≤ Fintype.card α - a
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by simp [ha']
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  · have hzero : ∑ a' ∈ Finset.range (Fintype.card α + 1),
        ∑ b' ∈ Finset.range (Fintype.card α - a' + 1),
          multinom16Q (Fintype.card α) a' b' * (if a' = a ∧ b' = b then (1 : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' hb' => ?_
      have ha1 := Finset.mem_range.mp ha'
      have hb1 := Finset.mem_range.mp hb'
      rw [if_neg (by rintro ⟨rfl, rfl⟩; exact hab ⟨by omega, by omega⟩), mul_zero]
    rw [hzero]
    unfold multinom16Q
    by_cases ha : a ≤ Fintype.card α
    · rw [Nat.choose_eq_zero_of_lt (show Fintype.card α - a < b by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show Fintype.card α < a by omega)]; simp

private def finConsNibble {n : Nat} (x : Nibble) (g : Fin n → Nibble) : Fin (n + 1) → Nibble :=
  Fin.cons (α := fun _ => Nibble) x g

private def finSuccNibbleEquiv (n : Nat) :
    (Nibble × (Fin n → Nibble)) ≃ (Fin (n + 1) → Nibble) where
  toFun p := finConsNibble p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    apply Prod.ext
    · simp [finConsNibble]
    · funext i; simp [finConsNibble]
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [finConsNibble]
    · intro j; simp [finConsNibble]

private theorem umean_fin_succ_nibble {n : Nat} (f : (Fin (n + 1) → Nibble) → ℚ) :
    umean (Fin (n + 1) → Nibble) f =
      umean Nibble (fun x => umean (Fin n → Nibble) fun g => f (finConsNibble x g)) := by
  rw [← umean_equiv (finSuccNibbleEquiv n), umean_prod]
  rfl

private theorem card_filter_cons {n : Nat} (x : Nibble) (g : Fin n → Nibble) (l : Nibble) :
    (Finset.univ.filter fun i : Fin (n + 1) => finConsNibble x g i = l).card =
      (if x = l then 1 else 0) + (Finset.univ.filter fun i : Fin n => g i = l).card := by
  have hrew : (Finset.univ.filter fun i : Fin (n + 1) => finConsNibble x g i = l).card =
      ∑ i : Fin (n + 1), if finConsNibble x g i = l then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [hrew, Fin.sum_univ_succ]
  simp only [finConsNibble, Fin.cons_zero, Fin.cons_succ]
  congr 1
  rw [Finset.sum_boole]; simp

private theorem esStep_fin_sound (vs : Nat → Nat → Nat) (l : Nibble) (m0 : Nat) :
    ∀ (rem z0 : Nat),
      umean (Fin rem → Nibble) (fun r =>
        (vs (z0 + (Finset.univ.filter fun i : Fin rem => r i = l).card) m0 : ℚ) / (PUNIT : ℚ)) ≤
      (esStep vs rem z0 m0 : ℚ) / (PUNIT : ℚ)
  | 0, z0 => by
    simp [umean_const, esStep]
  | rem + 1, z0 => by
    rw [umean_fin_succ_nibble]
    have hsplit : umean Nibble (fun x => umean (Fin rem → Nibble) fun g =>
          (vs (z0 + (Finset.univ.filter fun i : Fin (rem + 1) => finConsNibble x g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) =
        (1 / 16 : ℚ) * umean (Fin rem → Nibble) (fun g =>
          (vs ((z0 + 1) + (Finset.univ.filter fun i : Fin rem => g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) +
        (15 / 16 : ℚ) * umean (Fin rem → Nibble) (fun g =>
          (vs (z0 + (Finset.univ.filter fun i : Fin rem => g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) := by
      have hper (x : Nibble) :
          umean (Fin rem → Nibble) (fun g =>
            (vs (z0 + (Finset.univ.filter fun i : Fin (rem + 1) => finConsNibble x g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) =
          if x = l then
            umean (Fin rem → Nibble) (fun g =>
              (vs ((z0 + 1) + (Finset.univ.filter fun i : Fin rem => g i = l).card) m0 : ℚ) / (PUNIT : ℚ))
          else
            umean (Fin rem → Nibble) (fun g =>
              (vs (z0 + (Finset.univ.filter fun i : Fin rem => g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) := by
        split_ifs with hx
        · refine umean_congr fun g => ?_
          rw [card_filter_cons, if_pos hx, Nat.add_assoc]
        · refine umean_congr fun g => ?_
          rw [card_filter_cons, if_neg hx, Nat.zero_add]
      simp_rw [hper]
      unfold umean
      rw [Fintype.card_fin, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), if_pos rfl]
      have hrest : ∑ x ∈ Finset.univ.erase l,
          (if x = l then
            (∑ g : Fin rem → Nibble, (vs (z0 + 1 + (Finset.univ.filter fun i => g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) /
              (Fintype.card (Fin rem → Nibble) : ℚ)
          else
            (∑ g : Fin rem → Nibble, (vs (z0 + (Finset.univ.filter fun i => g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) /
              (Fintype.card (Fin rem → Nibble) : ℚ)) =
          15 * ((∑ g : Fin rem → Nibble, (vs (z0 + (Finset.univ.filter fun i => g i = l).card) m0 : ℚ) / (PUNIT : ℚ)) /
            (Fintype.card (Fin rem → Nibble) : ℚ)) := by
        rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_erase.mp hx).1), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
        norm_num
      rw [hrest]; push_cast; ring
    rw [hsplit]
    have h1 := esStep_fin_sound vs l m0 rem (z0 + 1)
    have h2 := esStep_fin_sound vs l m0 rem z0
    have hcomb : (1 / 16 : ℚ) * ((esStep vs rem (z0 + 1) m0 : ℚ) / (PUNIT : ℚ)) +
        (15 / 16 : ℚ) * ((esStep vs rem z0 m0 : ℚ) / (PUNIT : ℚ)) ≤
        (esStep vs (rem + 1) z0 m0 : ℚ) / (PUNIT : ℚ) := by
      simp only [esStep]
      have hc := cdiv_le_rat (esStep vs rem (z0 + 1) m0 + 15 * esStep vs rem z0 m0) 16 (by decide)
      have hdiv := div_le_div_of_nonneg_right hc pUnit_pos_q.le
      refine le_trans (le_of_eq ?_) hdiv
      push_cast; ring
    linarith

theorem esStep_sound {R : Type*} [Fintype R] [DecidableEq R]
    (vs : Nat → Nat → Nat) (l : Nibble) (z0 m0 : Nat) :
    umean (R → Nibble) (fun r =>
      (vs (z0 + (Finset.univ.filter fun i : R => r i = l).card) m0 : ℚ) / (PUNIT : ℚ)) ≤
      (esStep vs (Fintype.card R) z0 m0 : ℚ) / (PUNIT : ℚ) := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let eF : (Fin (Fintype.card R) → Nibble) ≃ (R → Nibble) :=
    Equiv.arrowCongr e.symm (Equiv.refl Nibble)
  rw [← umean_equiv eF]
  have hcongr : ∀ r : Fin (Fintype.card R) → Nibble,
      (Finset.univ.filter fun i : R => eF r i = l).card =
      (Finset.univ.filter fun i : Fin (Fintype.card R) => r i = l).card := fun r => by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      simp only [eF, Equiv.arrowCongr_apply, Equiv.symm_symm] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · intro a _ b _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
      simpa [eF] using (Finset.mem_filter.mp hj).2
  simpa only [hcongr] using esStep_fin_sound vs l m0 (Fintype.card R) z0

theorem e1Step_eq_esStep (v1 : Nat → Nat → Nat → Nat) (m1 m2 : Nat) :
    ∀ rem z0, e1Step v1 rem z0 m1 m2 = esStep (fun z _ => v1 z m1 m2) rem z0 0
  | 0, _ => rfl
  | rem + 1, z0 => by
    simp only [e1Step, esStep, e1Step_eq_esStep v1 m1 m2 rem]

theorem e1Step_sound {R : Type*} [Fintype R] [DecidableEq R]
    (v1 : Nat → Nat → Nat → Nat) (l : Nibble) (z0 m1 m2 : Nat) :
    umean (R → Nibble) (fun r =>
      (v1 (z0 + (Finset.univ.filter fun i : R => r i = l).card) m1 m2 : ℚ) / (PUNIT : ℚ)) ≤
      (e1Step v1 (Fintype.card R) z0 m1 m2 : ℚ) / (PUNIT : ℚ) := by
  rw [e1Step_eq_esStep]
  exact esStep_sound (fun z _ => v1 z m1 m2) l z0 0

private theorem e2Step_fin_sound (v2 : Nat → Nat → Nat → Nat → Nat)
    {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂) (m1 m2 : Nat) :
    ∀ (rem z1 z2 : Nat),
      umean (Fin rem → Nibble) (fun r =>
        (v2 (z1 + (Finset.univ.filter fun i : Fin rem => r i = l₁).card) m1
            (z2 + (Finset.univ.filter fun i : Fin rem => r i = l₂).card) m2 : ℚ) / (PUNIT : ℚ)) ≤
      (e2Step v2 rem z1 m1 z2 m2 : ℚ) / (PUNIT : ℚ)
  | 0, z1, z2 => by
    simp [umean_const, e2Step]
  | rem + 1, z1, z2 => by
    rw [umean_fin_succ_nibble]
    let A1 : ℚ := umean (Fin rem → Nibble) fun g =>
      (v2 ((z1 + 1) + (Finset.univ.filter fun i : Fin rem => g i = l₁).card) m1
          (z2 + (Finset.univ.filter fun i : Fin rem => g i = l₂).card) m2 : ℚ) / (PUNIT : ℚ)
    let A2 : ℚ := umean (Fin rem → Nibble) fun g =>
      (v2 (z1 + (Finset.univ.filter fun i : Fin rem => g i = l₁).card) m1
          ((z2 + 1) + (Finset.univ.filter fun i : Fin rem => g i = l₂).card) m2 : ℚ) / (PUNIT : ℚ)
    let A0 : ℚ := umean (Fin rem → Nibble) fun g =>
      (v2 (z1 + (Finset.univ.filter fun i : Fin rem => g i = l₁).card) m1
          (z2 + (Finset.univ.filter fun i : Fin rem => g i = l₂).card) m2 : ℚ) / (PUNIT : ℚ)
    have hper (x : Nibble) :
        umean (Fin rem → Nibble) (fun g =>
          (v2 (z1 + (Finset.univ.filter fun i : Fin (rem + 1) => finConsNibble x g i = l₁).card) m1
              (z2 + (Finset.univ.filter fun i : Fin (rem + 1) => finConsNibble x g i = l₂).card) m2 : ℚ) / (PUNIT : ℚ)) =
        if x = l₁ then A1 else if x = l₂ then A2 else A0 := by
      by_cases hx1 : x = l₁
      · rw [if_pos hx1]; refine umean_congr fun g => ?_
        have hx2 : x ≠ l₂ := hx1 ▸ hne
        rw [card_filter_cons, card_filter_cons, if_pos hx1, if_neg hx2, Nat.add_assoc, Nat.zero_add]
      · rw [if_neg hx1]
        by_cases hx2 : x = l₂
        · rw [if_pos hx2]; refine umean_congr fun g => ?_
          rw [card_filter_cons, card_filter_cons, if_neg hx1, if_pos hx2, Nat.zero_add, Nat.add_assoc]
        · rw [if_neg hx2]; refine umean_congr fun g => ?_
          rw [card_filter_cons, card_filter_cons, if_neg hx1, if_neg hx2, Nat.zero_add, Nat.zero_add]
    have hsplit : umean Nibble (fun x => if x = l₁ then A1 else if x = l₂ then A2 else A0) =
        (1 / 16 : ℚ) * A1 + (1 / 16 : ℚ) * A2 + (14 / 16 : ℚ) * A0 := by
      unfold umean
      rw [Fintype.card_fin, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₁), if_pos rfl]
      have hl2mem : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase l₁) _ hl2mem, if_neg hne.symm, if_pos rfl]
      have hrest : ∑ x ∈ (Finset.univ.erase l₁).erase l₂,
          (if x = l₁ then A1 else if x = l₂ then A2 else A0) = 14 * A0 := by
        have hcon : ∀ x ∈ (Finset.univ.erase l₁).erase l₂,
            (if x = l₁ then A1 else if x = l₂ then A2 else A0) = A0 := fun x hx => by
          have hx2 := (Finset.mem_erase.mp hx).1
          have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [if_neg hx1, if_neg hx2]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const,
            Finset.card_erase_of_mem hl2mem, Finset.card_erase_of_mem (Finset.mem_univ l₁),
            Finset.card_univ, Fintype.card_fin]
        norm_num
      rw [hrest]; push_cast; ring
    rw [umean_congr hper, hsplit]
    have h1 : A1 ≤ (e2Step v2 rem (z1 + 1) m1 z2 m2 : ℚ) / (PUNIT : ℚ) :=
      e2Step_fin_sound v2 hne m1 m2 rem (z1 + 1) z2
    have h2 : A2 ≤ (e2Step v2 rem z1 m1 (z2 + 1) m2 : ℚ) / (PUNIT : ℚ) :=
      e2Step_fin_sound v2 hne m1 m2 rem z1 (z2 + 1)
    have h0 : A0 ≤ (e2Step v2 rem z1 m1 z2 m2 : ℚ) / (PUNIT : ℚ) :=
      e2Step_fin_sound v2 hne m1 m2 rem z1 z2
    have hcomb : (1 / 16 : ℚ) * ((e2Step v2 rem (z1 + 1) m1 z2 m2 : ℚ) / (PUNIT : ℚ)) +
        (1 / 16 : ℚ) * ((e2Step v2 rem z1 m1 (z2 + 1) m2 : ℚ) / (PUNIT : ℚ)) +
        (14 / 16 : ℚ) * ((e2Step v2 rem z1 m1 z2 m2 : ℚ) / (PUNIT : ℚ)) ≤
        (e2Step v2 (rem + 1) z1 m1 z2 m2 : ℚ) / (PUNIT : ℚ) := by
      simp only [e2Step]
      have hc := cdiv_le_rat (e2Step v2 rem (z1 + 1) m1 z2 m2 +
        e2Step v2 rem z1 m1 (z2 + 1) m2 + 14 * e2Step v2 rem z1 m1 z2 m2) 16 (by decide)
      have hdiv := div_le_div_of_nonneg_right hc pUnit_pos_q.le
      refine le_trans (le_of_eq ?_) hdiv
      push_cast; ring
    linarith

theorem e2Step_sound {R : Type*} [Fintype R] [DecidableEq R]
    (v2 : Nat → Nat → Nat → Nat → Nat) {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂)
    (z1 m1 z2 m2 : Nat) :
    umean (R → Nibble) (fun r =>
      (v2 (z1 + (Finset.univ.filter fun i : R => r i = l₁).card) m1
          (z2 + (Finset.univ.filter fun i : R => r i = l₂).card) m2 : ℚ) / (PUNIT : ℚ)) ≤
      (e2Step v2 (Fintype.card R) z1 m1 z2 m2 : ℚ) / (PUNIT : ℚ) := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let eF : (Fin (Fintype.card R) → Nibble) ≃ (R → Nibble) :=
    Equiv.arrowCongr e.symm (Equiv.refl Nibble)
  rw [← umean_equiv eF]
  have hcongr (l : Nibble) : ∀ r : Fin (Fintype.card R) → Nibble,
      (Finset.univ.filter fun i : R => eF r i = l).card =
      (Finset.univ.filter fun i : Fin (Fintype.card R) => r i = l).card := fun r => by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      simp only [eF, Equiv.arrowCongr_apply, Equiv.symm_symm] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · intro a _ b _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
      simpa [eF] using (Finset.mem_filter.mp hj).2
  simpa only [hcongr l₁, hcongr l₂] using e2Step_fin_sound v2 hne m1 m2 (Fintype.card R) z1 z2

/-! ### 5. Local `umean` Bounds & `covProbZ` Workhorse Lemmas -/

section ClassicalPairBridge
attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Rank-form local bounds for one guardless shape** (`is0`): the card-form 1-target and 2-target local
    tables over a rank population `R` read through `word` (denominators `card R ^ (v+o+1|2) · 15^(o+u)`),
    what the step lemmas consume. Supplied per shape by `PairLocalCertHypR` (`pairLocal0_of_hypR`,
    `pairLocalM_of_hypR`); `word` need not be injective or surjective. -/
structure PairLocal (is0 : Bool) {R : Type} [Fintype R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) : Prop where
  loc1 : ∀ (l : Fin 16) (H O U : Type) [Fintype H] [Fintype O] [Fintype U],
    (locNumR (hmOf is0) l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (loc1GL256 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  loc2 : ∀ (l : Fin 16) (H O U : Type) [Fintype H] [Fintype O] [Fintype U],
    (loc2NumR (hmOf is0) l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 2) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (loc2GL256 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ)
  locSplit : ∀ (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U] (a1z a2z : Bool),
    (locSplitNumR (hmOf is0) word V1 V2 O U a1z a2z : ℚ) /
        ((240 : ℚ) * (Fintype.card R : ℚ) ^ (Fintype.card V1 + Fintype.card V2 + Fintype.card O + 2) *
          (14 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locSplitGL256 is0 (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) : ℚ) / (PUNIT : ℚ)

/-- Round 0: the `shape0` fields of `PairLocalCertHypR` (at the filed tables) as `PairLocal true`. -/
theorem pairLocal0_of_hypR {R0 RM : Type} [Fintype R0] [Fintype RM]
    {word0 : R0 → ValidCW shape0} {wordM : RM → ValidCW shapeM}
    (h : PairLocalCertHypR R0 RM word0 wordM loc1GL256 loc2GL256 locSplitGL256) :
    PairLocal true (R := R0) word0 :=
  ⟨fun l H O U _ _ _ => h.loc1_0 l H O U,
   fun l H O U _ _ _ => h.loc2_0 l H O U,
   fun V1 V2 O U _ _ _ _ a1z a2z => h.locSplit_0 V1 V2 O U a1z a2z⟩

/-- Rounds `1..10`: the `shapeM` fields of `PairLocalCertHypR` (at the filed tables) as `PairLocal false`. -/
theorem pairLocalM_of_hypR {R0 RM : Type} [Fintype R0] [Fintype RM]
    {word0 : R0 → ValidCW shape0} {wordM : RM → ValidCW shapeM}
    (h : PairLocalCertHypR R0 RM word0 wordM loc1GL256 loc2GL256 locSplitGL256) :
    PairLocal false (R := RM) wordM :=
  ⟨fun l H O U _ _ _ => h.loc1_M l H O U,
   fun l H O U _ _ _ => h.loc2_M l H O U,
   fun V1 V2 O U _ _ _ _ a1z a2z => h.locSplit_M V1 V2 O U a1z a2z⟩

/-- 1-target local `umean` bound over the rank population (`umean` = rank-form numerator over
    `card R ^ (v+o+1) · 15^(o+u)`, the WLAW gate's `guardless_local_umeanR` step). -/
theorem guardless_local1_umean256 (is0 : Bool) {Rk : Type} [Fintype Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (l : Nibble)
    (H O U : Type) [Fintype H] [Fintype O] [Fintype U] :
    umean (Rk ×
      (((H → Rk) × (O → {x : Nibble // x ≠ l} × Rk)) ×
       (U → {x : Nibble // x ≠ l}))) (fun p =>
      if (∀ d : Fin 4,
        (∃ h : H, hitMeetsGL (hmOf is0) (word p.1) (word (p.2.1.1 h)) d) ∨
        (∃ o : O, otherMeetsGL (hmOf is0) l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
        crossCoversBlock l p.2.2 d)
      then (1 : ℚ) else 0) ≤
    (loc1GL256 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  refine le_trans (le_of_eq ?_) (hloc.loc1 l H O U)
  unfold umean locNumR
  rw [Fintype.sum_prod_type, Nat.cast_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_boole]; congr 1; congr 1
    unfold jointGames3; ext q; simp
  · simp only [Fintype.card_prod, Fintype.card_fun, card_ne_nibble, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring

/-- 2-target same-leaf local `umean` bound over the rank population (targets `R × R`). -/
theorem guardless_local2_umean256 (is0 : Bool) {Rk : Type} [Fintype Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (l : Nibble)
    (H O U : Type) [Fintype H] [Fintype O] [Fintype U] :
    umean ((Rk × Rk) ×
      (((H → Rk) × (O → {x : Nibble // x ≠ l} × Rk)) ×
       (U → {x : Nibble // x ≠ l}))) (fun p =>
      if (∀ d : Fin 4,
            (∃ h : H, hitMeetsGL (hmOf is0) (word p.1.1) (word (p.2.1.1 h)) d) ∨
            (∃ o : O, otherMeetsGL (hmOf is0) l (word p.1.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
            crossCoversBlock l p.2.2 d) ∧
         (∀ d : Fin 4,
            (∃ h : H, hitMeetsGL (hmOf is0) (word p.1.2) (word (p.2.1.1 h)) d) ∨
            (∃ o : O, otherMeetsGL (hmOf is0) l (word p.1.2) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
            crossCoversBlock l p.2.2 d)
      then (1 : ℚ) else 0) ≤
    (loc2GL256 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  refine le_trans (le_of_eq ?_) (hloc.loc2 l H O U)
  unfold umean loc2NumR
  rw [Fintype.sum_prod_type, Nat.cast_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro rp _
    rw [Finset.sum_boole]
  · simp only [Fintype.card_prod, Fintype.card_fun, card_ne_nibble, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring

/-- Split-leaf (`Vs sne`, `l₁ ≠ l₂`) 2-target local `umean` bound over a rank population `Rk`. -/
theorem guardless_locSplit_umean256 (is0 : Bool) {Rk : Type} [Fintype Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    (V1 V2 O U : Type) [Fintype V1] [Fintype V2] [Fintype O] [Fintype U]
    (a1z a2z : Bool) :
    let hm := hmOf is0
    umean NePair (fun lp =>
      umean ((Rk × Rk) ×
        (((V1 → Rk) × (V2 → Rk)) ×
         ((O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × Rk) ×
          (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})))) fun p =>
        if (∀ d : Fin 4,
              (∃ h : V1, hitMeetsGL hm (word p.1.1) (word (p.2.1.1 h)) d) ∨
              (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word p.1.1).val ⟨i.val, by omega⟩).val)
                lp.val.2 (fun i => ((word (p.2.1.2 h)).val ⟨i.val, by omega⟩).val) d) ∨
              (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word p.1.1).val ⟨i.val, by omega⟩).val)
                (p.2.2.1 o').1.val (fun i => ((word (p.2.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d lp.val.1 x → (a2z = true ∧ x = lp.val.2) ∨ ∃ i : U, (p.2.2.2 i).val = x)) ∧
           (∀ d : Fin 4,
              (∃ h : V2, hitMeetsGL hm (word p.1.2) (word (p.2.1.2 h)) d) ∨
              (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word p.1.2).val ⟨i.val, by omega⟩).val)
                lp.val.1 (fun i => ((word (p.2.1.1 h)).val ⟨i.val, by omega⟩).val) d) ∨
              (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word p.1.2).val ⟨i.val, by omega⟩).val)
                (p.2.2.1 o').1.val (fun i => ((word (p.2.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d lp.val.2 x → (a1z = true ∧ x = lp.val.1) ∨ ∃ i : U, (p.2.2.2 i).val = x))
        then (1 : ℚ) else 0) ≤
    (locSplitGL256 is0 (Fintype.card V1) (Fintype.card V2) (Fintype.card O) a1z a2z (Fintype.card U) : ℚ) / (PUNIT : ℚ) := by
  intro hm
  refine le_trans (le_of_eq ?_) (hloc.locSplit V1 V2 O U a1z a2z)
  have hinner (lp : NePair) :
      umean ((Rk × Rk) ×
        (((V1 → Rk) × (V2 → Rk)) ×
         ((O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × Rk) ×
          (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})))) (fun p =>
        if (∀ d : Fin 4,
              (∃ h : V1, hitMeetsGL hm (word p.1.1) (word (p.2.1.1 h)) d) ∨
              (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word p.1.1).val ⟨i.val, by omega⟩).val)
                lp.val.2 (fun i => ((word (p.2.1.2 h)).val ⟨i.val, by omega⟩).val) d) ∨
              (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word p.1.1).val ⟨i.val, by omega⟩).val)
                (p.2.2.1 o').1.val (fun i => ((word (p.2.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d lp.val.1 x → (a2z = true ∧ x = lp.val.2) ∨ ∃ i : U, (p.2.2.2 i).val = x)) ∧
           (∀ d : Fin 4,
              (∃ h : V2, hitMeetsGL hm (word p.1.2) (word (p.2.1.2 h)) d) ∨
              (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word p.1.2).val ⟨i.val, by omega⟩).val)
                lp.val.1 (fun i => ((word (p.2.1.1 h)).val ⟨i.val, by omega⟩).val) d) ∨
              (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word p.1.2).val ⟨i.val, by omega⟩).val)
                (p.2.2.1 o').1.val (fun i => ((word (p.2.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d lp.val.2 x → (a1z = true ∧ x = lp.val.1) ∨ ∃ i : U, (p.2.2.2 i).val = x))
        then (1 : ℚ) else 0) =
      ((∑ rp : Rk × Rk,
          (Finset.univ.filter (fun q : ((V1 → Rk) × (V2 → Rk)) ×
              ((O → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × Rk) ×
               (U → {x : Fin 16 // x ≠ lp.val.1 ∧ x ≠ lp.val.2})) =>
            (∀ d : Fin 4,
              (∃ h : V1, hitMeetsGL hm (word rp.1) (word (q.1.1 h)) d) ∨
              (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word rp.1).val ⟨i.val, by omega⟩).val)
                lp.val.2 (fun i => ((word (q.1.2 h)).val ⟨i.val, by omega⟩).val) d) ∨
              (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word rp.1).val ⟨i.val, by omega⟩).val)
                (q.2.1 o').1.val (fun i => ((word (q.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
              (∀ x : Fin 16, inSibBlock d lp.val.1 x → (a2z = true ∧ x = lp.val.2) ∨ ∃ i : U, (q.2.2 i).val = x)) ∧
            (∀ d : Fin 4,
              (∃ h : V2, hitMeetsGL hm (word rp.2) (word (q.1.2 h)) d) ∨
              (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word rp.2).val ⟨i.val, by omega⟩).val)
                lp.val.1 (fun i => ((word (q.1.1 h)).val ⟨i.val, by omega⟩).val) d) ∨
              (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word rp.2).val ⟨i.val, by omega⟩).val)
                (q.2.1 o').1.val (fun i => ((word (q.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
              (∀ x : Fin 16, inSibBlock d lp.val.2 x → (a1z = true ∧ x = lp.val.1) ∨ ∃ i : U, (q.2.2 i).val = x)))).card : ℚ) /
        ((Fintype.card Rk : ℚ) ^ (Fintype.card V1 + Fintype.card V2 + Fintype.card O + 2) *
          (14 : ℚ) ^ (Fintype.card O + Fintype.card U))) := by
    unfold umean
    rw [Fintype.sum_prod_type]
    congr 1
    · apply Finset.sum_congr rfl; intro rp _
      rw [Finset.sum_boole]
    · simp only [Fintype.card_prod, Fintype.card_fun, card_ne_pair_nibble lp.property,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_pow, pow_add, pow_add, pow_add, pow_add]; ring
  rw [umean_congr hinner]
  unfold umean locSplitNumR
  rw [card_nePair, ← Finset.sum_div, div_div]
  simp_rw [Nat.cast_sum]
  congr 1; push_cast; ring

theorem lgt_local1_umean256 {RL : Type} [Fintype RL] (wordL : RL → ValidCW shapeL)
    (hTerm : PairTermCertHypR RL wordL) (I : Type) [Fintype I] :
    umean (Fin 4 × RL) (fun x =>
      umean (I → Fin 4 × RL) fun h =>
        if (∀ j : Fin 3, ∃ i : I,
          priorMeetsLGT x.1 (fun k => ((wordL x.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j)
        then (1 : ℚ) else 0) ≤
    (tvL1_256 (Fintype.card I) : ℚ) / (PUNIT : ℚ) := by
  rw [umean_prod]
  refine (umean_mono fun l => ?_).trans_eq (umean_const _ _)
  have heq : umean RL (fun r =>
        umean (I → Fin 4 × RL) fun h =>
          if (∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((wordL r).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j)
          then (1 : ℚ) else 0) =
      ((∑ r : RL,
          (Finset.univ.filter (fun p : I → Fin 4 × RL =>
            ∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT l (fun k => ((wordL r).val k).val) (p i).1 (fun k => ((wordL (p i).2).val k).val) j)).card : ℚ) /
        ((4 * Fintype.card RL : ℚ) ^ Fintype.card I * (Fintype.card RL : ℚ))) := by
    unfold umean
    simp only [Finset.sum_boole, ← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin]
    congr 1
    push_cast; ring
  rw [heq]
  exact hTerm.tvL1 l I

theorem lgt_local2_umean256 {RL : Type} [Fintype RL] (wordL : RL → ValidCW shapeL)
    (hTerm : PairTermCertHypR RL wordL) (I : Type) [Fintype I] :
    umean (Fin 4 × RL) (fun x₁ =>
      umean (Fin 4 × RL) fun x₂ =>
        umean (I → Fin 4 × RL) fun h =>
          if (∀ j : Fin 3, ∃ i : I,
                priorMeetsLGT x₁.1 (fun k => ((wordL x₁.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j) ∧
             (∀ j : Fin 3, ∃ i : I,
                priorMeetsLGT x₂.1 (fun k => ((wordL x₂.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j)
          then (1 : ℚ) else 0) ≤
    (tvL2_256 (Fintype.card I) : ℚ) / (PUNIT : ℚ) := by
  have heq : umean (Fin 4 × RL) (fun x₁ =>
        umean (Fin 4 × RL) fun x₂ =>
          umean (I → Fin 4 × RL) fun h =>
            if (∀ j : Fin 3, ∃ i : I,
                  priorMeetsLGT x₁.1 (fun k => ((wordL x₁.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j) ∧
               (∀ j : Fin 3, ∃ i : I,
                  priorMeetsLGT x₂.1 (fun k => ((wordL x₂.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j)
            then (1 : ℚ) else 0) =
      ((∑ x : (Fin 4 × RL) × (Fin 4 × RL),
          (Finset.univ.filter (fun p : I → Fin 4 × RL =>
            (∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT x.1.1 (fun k => ((wordL x.1.2).val k).val) (p i).1 (fun k => ((wordL (p i).2).val k).val) j) ∧
            (∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT x.2.1 (fun k => ((wordL x.2.2).val k).val) (p i).1 (fun k => ((wordL (p i).2).val k).val) j))).card : ℚ) /
        ((4 * Fintype.card RL : ℚ) ^ (Fintype.card I + 2))) := by
    rw [← umean_prod (f := fun x : (Fin 4 × RL) × (Fin 4 × RL) =>
      umean (I → Fin 4 × RL) fun h =>
        if (∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT x.1.1 (fun k => ((wordL x.1.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j) ∧
           (∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT x.2.1 (fun k => ((wordL x.2.2).val k).val) (h i).1 (fun k => ((wordL (h i).2).val k).val) j)
        then (1 : ℚ) else 0)]
    unfold umean
    simp only [Finset.sum_boole, ← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin]
    congr 1
    rw [pow_add]; push_cast; ring
  rw [heq]
  exact hTerm.tvL2 I

/-- Local Model E guardless predicate restricted to a same-recent population `Z` with same-owner
    subset `M ⊆ Z`. -/
def covLocalZ {Z : Type} [Fintype Z] [DecidableEq Z] {sh : BgsShape} (hm : sh.m = 4)
    (M : Finset Z) (l : Nibble) (rZ : Z → Nibble) (w : ValidCW sh) (wi : M → ValidCW sh) : Prop :=
  ∀ d : Fin 4,
    (∃ i : M, priorMeetsGL l (fun k => (w.val ⟨k.val, by omega⟩).val)
      (rZ i.val) (fun k => ((wi i).val ⟨k.val, by omega⟩).val) d) ∨
    (∀ x : Nibble, inSibBlock d l x → ∃ i : Z, i ∉ M ∧ rZ i = x)

/-- Conditional local coverage probability averaged over the target rank `w : Rk` (codewords read
    through `word`), with prior ranks `wi : M → Rk`. -/
noncomputable def covProbZ {Z : Type} [Fintype Z] [DecidableEq Z] (is0 : Bool)
    {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (M : Finset Z) (l : Nibble) (rZ : Z → Nibble) (wi : M → Rk) : ℚ :=
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  umean Rk fun w => if covLocalZ hm M l rZ (word w) (fun i => word (wi i)) then (1 : ℚ) else 0

theorem covProbZ_nonneg {Z : Type} [Fintype Z] [DecidableEq Z] (is0 : Bool)
    {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (M : Finset Z) (l : Nibble) (rZ : Z → Nibble) (wi : M → Rk) :
    0 ≤ covProbZ is0 word M l rZ wi := by
  unfold covProbZ; dsimp only
  exact umean_nonneg fun w => by
    by_cases h : covLocalZ (by cases is0 <;> rfl) M l rZ (word w) (fun i => word (wi i))
    · rw [if_pos h]; norm_num
    · rw [if_neg h]

theorem covProbZ_le_one {Z : Type} [Fintype Z] [DecidableEq Z] (is0 : Bool)
    {Rk : Type} [Fintype Rk] [Nonempty Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (M : Finset Z) (l : Nibble) (rZ : Z → Nibble) (wi : M → Rk) :
    covProbZ is0 word M l rZ wi ≤ 1 := by
  exact umean_le_one_of_ind _

private theorem covLocalZ_fiber_iff {Z : Type} [Fintype Z] [DecidableEq Z]
    {sh : BgsShape} (hm : sh.m = 4) (M : Finset Z) (l : Nibble)
    (H : Finset M) (A : Finset {i : Z // i ∉ M})
    (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l})
    (gU : {i : {j : Z // j ∉ M} // i ∉ A} → {x : Nibble // x ≠ l})
    (w : ValidCW sh)
    (wH : H → ValidCW sh) (wO : {i : M // i ∉ H} → ValidCW sh) :
    let rZ : Z → Nibble := fun i =>
      if hM : i ∈ M then
        if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val
      else
        if hA : (⟨i, hM⟩ : {j : Z // j ∉ M}) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val
    let wi : M → ValidCW sh := fun i =>
      if hH : i ∈ H then wH ⟨i, hH⟩ else wO ⟨i, hH⟩
    covLocalZ hm M l rZ w wi ↔
      ∀ d : Fin 4,
        (∃ h : H, hitMeetsGL hm w (wH h) d) ∨
        (∃ o : {i : M // i ∉ H}, otherMeetsGL hm l w (gO o, wO o) d) ∨
        crossCoversBlock l gU d := by
  intro rZ wi
  apply forall_congr'; intro d
  constructor
  · rintro (⟨i, hi⟩ | hcr)
    · by_cases hH : i ∈ H
      · left; refine ⟨⟨i, hH⟩, ?_⟩
        simp only [rZ, wi, i.property, hH, ↓reduceDIte, priorMeetsGL] at hi
        rcases hi with hbad | ⟨_, hle⟩
        · exact absurd rfl (ne_of_inSibBlock d l l hbad)
        · exact hle
      · right; left; refine ⟨⟨i, hH⟩, ?_⟩
        simpa only [rZ, wi, i.property, hH, ↓reduceDIte, otherMeetsGL] using hi
    · right; right; intro x hx
      obtain ⟨i, hM, hri⟩ := hcr x hx
      simp only [rZ, hM, ↓reduceDIte] at hri
      by_cases hA : (⟨i, hM⟩ : {j : Z // j ∉ M}) ∈ A
      · simp only [hA, ↓reduceDIte] at hri
        exact absurd hri.symm (ne_of_inSibBlock d l x hx)
      · simp only [hA, ↓reduceDIte] at hri
        exact ⟨⟨⟨i, hM⟩, hA⟩, hri⟩
  · rintro (⟨⟨i, hH⟩, hh⟩ | ⟨⟨i, hH⟩, ho⟩ | hcr)
    · left; refine ⟨i, ?_⟩
      simp only [rZ, wi, i.property, hH, ↓reduceDIte, priorMeetsGL]
      exact Or.inr ⟨rfl, hh⟩
    · left; refine ⟨i, ?_⟩
      unfold otherMeetsGL at ho
      simpa only [rZ, wi, i.property, hH, ↓reduceDIte] using ho
    · right; intro x hx
      obtain ⟨⟨⟨i, hM⟩, hA⟩, hi⟩ := hcr x hx
      exact ⟨i, hM, by simp [rZ, hM, hA, hi]⟩

/-- Rank form of `covLocalZ_fiber_iff`: target and prior ranks read through `word` (splitting the prior
    ranks `M → Rk` along `H` leaves `word` outside the `dite`). -/
private theorem covLocalZ_fiber_iffR {Z : Type} [Fintype Z] [DecidableEq Z]
    {sh : BgsShape} (hm : sh.m = 4) {Rk : Type} (word : Rk → ValidCW sh) (M : Finset Z) (l : Nibble)
    (H : Finset M) (A : Finset {i : Z // i ∉ M})
    (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l})
    (gU : {i : {j : Z // j ∉ M} // i ∉ A} → {x : Nibble // x ≠ l})
    (w : Rk) (wH : H → Rk) (wO : {i : M // i ∉ H} → Rk) :
    let rZ : Z → Nibble := fun i =>
      if hM : i ∈ M then
        if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val
      else
        if hA : (⟨i, hM⟩ : {j : Z // j ∉ M}) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val
    covLocalZ hm M l rZ (word w) (fun i => word (if hH : i ∈ H then wH ⟨i, hH⟩ else wO ⟨i, hH⟩)) ↔
      ∀ d : Fin 4,
        (∃ h : H, hitMeetsGL hm (word w) (word (wH h)) d) ∨
        (∃ o : {i : M // i ∉ H}, otherMeetsGL hm l (word w) (gO o, word (wO o)) d) ∨
        crossCoversBlock l gU d := by
  intro rZ
  have hwi : (fun i : M => word (if hH : i ∈ H then wH ⟨i, hH⟩ else wO ⟨i, hH⟩)) =
      (fun i : M => if hH : i ∈ H then word (wH ⟨i, hH⟩) else word (wO ⟨i, hH⟩)) := by
    funext i; split_ifs <;> rfl
  rw [hwi]
  exact covLocalZ_fiber_iff hm M l H A gO gU (word w) (fun h => word (wH h)) (fun o => word (wO o))

/-- Workhorse lemma: 1-target `k1Entry` hit-count bound on `(Z, M)`. -/
theorem k1_hit_bound (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Nibble)
    {j : Nat} (hz : Fintype.card Z ≤ Q_PAIR) (hj : j ≤ Fintype.card Z) :
    let z := Fintype.card Z
    let m := M.card
    umean (Z → Nibble) (fun rZ => umean (M → Rk) fun wi =>
      (if (Finset.univ.filter fun i : Z => rZ i = l).card = j then (1 : ℚ) else 0) *
        covProbZ is0 word M l rZ wi) ≤
      (k1Entry is0 z (min m MCAP) j : ℚ) / (PUNIT : ℚ) := by
  intro z m
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  let ZM := {i : Z // i ∉ M}
  have hm_le : m ≤ z := Finset.card_le_univ M
  have hMcard : Fintype.card M = m := Fintype.card_coe M
  have hZMcard : Fintype.card ZM = z - m := by rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [umean_split_finset M]
  rw [umean_hit_fiber16 (α := M) l]
  simp_rw [umean_hit_fiber16 (α := {i : Z // i ∉ M}) l, umean_sum, umean_mul_left]
  have hHA (H : Finset M) (A : Finset ZM) :
      umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun gO =>
        umean ({i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) fun gU =>
          (if (Finset.univ.filter fun i : Z =>
            (if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
             else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) = l).card = j
          then (1 : ℚ) else 0) *
          umean (M → Rk) (fun wi =>
            covProbZ is0 word M l
              (fun i => if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
                        else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) wi)) ≤
      (if H.card + A.card = j then (1 : ℚ) else 0) *
        ((loc1GL256 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (PUNIT : ℚ)) := by
    have hcnt (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l})
        (gU : {i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) :
        (Finset.univ.filter fun i : Z =>
          (if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
           else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) = l).card =
        H.card + A.card := by
      have hdisj : Disjoint (H.map ⟨Subtype.val, Subtype.val_injective⟩)
          (A.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨_, hM⟩, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨⟨_, hnM⟩, _, heq⟩
        dsimp at heq; subst heq; exact hnM hM
      have heq : (Finset.univ.filter fun i : Z =>
          (if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
           else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) = l) =
          H.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ A.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        by_cases hM : i ∈ M
        · simp only [hM, ↓reduceDIte]
          by_cases hH : (⟨i, hM⟩ : M) ∈ H
          · simp only [hH, ↓reduceDIte, true_iff]; exact Or.inl ⟨⟨i, hM⟩, hH, rfl⟩
          · simp only [hH, ↓reduceDIte, (gO ⟨⟨i, hM⟩, hH⟩).property, false_iff]
            rintro (⟨⟨j, hj⟩, hjH, rfl⟩ | ⟨⟨j, hj⟩, _, rfl⟩)
            · exact hH hjH
            · exact hj hM
        · simp only [hM, ↓reduceDIte]
          by_cases hA : (⟨i, hM⟩ : ZM) ∈ A
          · simp only [hA, ↓reduceDIte, true_iff]; exact Or.inr ⟨⟨i, hM⟩, hA, rfl⟩
          · simp only [hA, ↓reduceDIte, (gU ⟨⟨i, hM⟩, hA⟩).property, false_iff]
            rintro (⟨⟨j, hj⟩, _, rfl⟩ | ⟨⟨j, hj⟩, hjA, rfl⟩)
            · exact hM hj
            · exact hA hjA
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    simp_rw [hcnt, umean_mul_left]
    by_cases hjeq : H.card + A.card = j
    · rw [if_pos hjeq, one_mul, one_mul]
      let O := {i : M // i ∉ H}
      let U := {i : ZM // i ∉ A}
      let eO : (O → {x : Nibble // x ≠ l}) × (O → Rk) ≃ (O → {x : Nibble // x ≠ l} × Rk) :=
        (funProdEquiv O {x : Nibble // x ≠ l} (Rk)).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × (U → {x : Nibble // x ≠ l}) ×
            (H → Rk) × (O → Rk) × Rk) ≃
          (Rk × (((H → Rk) × (O → {x : Nibble // x ≠ l} × Rk)) ×
            (U → {x : Nibble // x ≠ l}))) :=
        { toFun := fun ⟨gO, gU, wH, wO, w⟩ => (w, ((wH, eO (gO, wO)), gU))
          invFun := fun ⟨w, ((wH, go), gU)⟩ => ((eO.symm go).1, gU, wH, (eO.symm go).2, w)
          left_inv := fun ⟨gO, gU, wH, wO, w⟩ => by rfl
          right_inv := fun ⟨w, ((wH, go), gU)⟩ => by rfl }
      have hreord : umean (O → {x : Nibble // x ≠ l}) (fun gO =>
            umean (U → {x : Nibble // x ≠ l}) fun gU =>
              umean (M → Rk) fun wi =>
                covProbZ is0 word M l
                  (fun i => if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
                            else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) wi) =
          umean (Rk × (((H → Rk) × (O → {x : Nibble // x ≠ l} × Rk)) ×
            (U → {x : Nibble // x ≠ l}))) (fun p =>
            if (∀ d : Fin 4,
              (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
              (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
              crossCoversBlock l p.2.2 d) then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [covProbZ, umean_split_finset H (A := Rk), umean_prod]
        refine umean_congr fun gO => umean_congr fun gU => umean_congr fun wH =>
          umean_congr fun wO => umean_congr fun w => ?_
        exact if_congr (covLocalZ_fiber_iffR hm word M l H A gO gU w wH wO) rfl rfl
      rw [hreord]
      have hloc := guardless_local1_umean256 is0 word hloc l H O U
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      have hOcard : Fintype.card O = m - H.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
      have hUcard : Fintype.card U = z - m - A.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hZMcard]
      rw [hHcard, hOcard, hUcard] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    · rw [if_neg hjeq, zero_mul, zero_mul]
  calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
          ((15 : ℚ) ^ (Fintype.card M - H.card) / (16 : ℚ) ^ Fintype.card M) *
          ∑ A ∈ (Finset.univ : Finset ZM).powerset,
            ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
            ((if H.card + A.card = j then (1 : ℚ) else 0) *
              ((loc1GL256 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (PUNIT : ℚ))) := by
        refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hHA H A) (by positivity)
    _ = ∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1),
          binom16Q m v * binom16Q (z - m) a *
            ((if v + a = j then (1 : ℚ) else 0) *
              ((loc1GL256 is0 v (m - v) (z - m - a) : ℚ) / (PUNIT : ℚ))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
          (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
        rw [hMcard]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hAfib : ∀ v' : Nat,
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
              ((if v' + A.card = j then (1 : ℚ) else 0) *
                ((loc1GL256 is0 v' (m - v') (z - m - A.card) : ℚ) / (PUNIT : ℚ))) =
            ∑ a ∈ Finset.range (z - m + 1),
              binom16Q (z - m) a *
              ((if v' + a = j then (1 : ℚ) else 0) *
                ((loc1GL256 is0 v' (m - v') (z - m - a) : ℚ) / (PUNIT : ℚ))) := fun v' => by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ZM + 1))
            (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
          rw [hZMcard]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.powersetCard_eq_filter]
          have hc : ∑ A ∈ (Finset.univ : Finset ZM).powersetCard a,
              ((15 : ℚ) ^ (z - m - A.card) / (16 : ℚ) ^ (z - m)) *
              ((if v' + A.card = j then (1 : ℚ) else 0) *
                ((loc1GL256 is0 v' (m - v') (z - m - A.card) : ℚ) / (PUNIT : ℚ))) =
              ((Finset.univ : Finset ZM).powersetCard a).card •
                (((15 : ℚ) ^ (z - m - a) / (16 : ℚ) ^ (z - m)) *
                  ((if v' + a = j then (1 : ℚ) else 0) *
                    ((loc1GL256 is0 v' (m - v') (z - m - a) : ℚ) / (PUNIT : ℚ)))) := by
            rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]), Finset.sum_const]
          rw [hc, Finset.card_powersetCard, Finset.card_univ, hZMcard, nsmul_eq_mul, binom16Q]
          push_cast; ring
        rw [← Finset.powersetCard_eq_filter]
        have hcH : ∑ H ∈ (Finset.univ : Finset M).powersetCard v,
            ((15 : ℚ) ^ (m - H.card) / (16 : ℚ) ^ m) *
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
              ((if H.card + A.card = j then (1 : ℚ) else 0) *
                ((loc1GL256 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (PUNIT : ℚ))) =
            ((Finset.univ : Finset M).powersetCard v).card •
              (((15 : ℚ) ^ (m - v) / (16 : ℚ) ^ m) *
                ∑ a ∈ Finset.range (z - m + 1),
                  binom16Q (z - m) a *
                  ((if v + a = j then (1 : ℚ) else 0) *
                    ((loc1GL256 is0 v (m - v) (z - m - a) : ℚ) / (PUNIT : ℚ)))) := by
          rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_powersetCard.mp hH).2, hAfib v]), Finset.sum_const]
        rw [hcH, Finset.card_powersetCard, Finset.card_univ, hMcard, nsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold binom16Q; push_cast; ring
    _ = ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
          binom16Q m v * binom16Q (z - m) (j - v) *
            ((loc1GL256 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) := by
        have hinner_v (v : Nat) (hv : v ∈ Finset.range (m + 1)) :
            ∑ a ∈ Finset.range (z - m + 1),
              binom16Q m v * binom16Q (z - m) a *
                ((if v + a = j then (1 : ℚ) else 0) *
                  ((loc1GL256 is0 v (m - v) (z - m - a) : ℚ) / (PUNIT : ℚ))) =
            if v ∈ Finset.Icc (j - (z - m)) (min m j) then
              binom16Q m v * binom16Q (z - m) (j - v) *
                ((loc1GL256 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ))
            else 0 := by
          have hvle : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          by_cases hmem : v ∈ Finset.Icc (j - (z - m)) (min m j)
          · rw [if_pos hmem]
            simp only [Finset.mem_Icc, le_min_iff] at hmem
            rw [Finset.sum_eq_single (j - v)]
            · rw [if_pos (by omega), one_mul]
            · intro a _ hne; rw [if_neg (by omega), zero_mul, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [if_neg hmem]
            simp only [Finset.mem_Icc, le_min_iff] at hmem
            refine Finset.sum_eq_zero fun a ha => ?_
            have hale : a ≤ z - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [if_neg (by omega), zero_mul, mul_zero]
        rw [Finset.sum_congr rfl hinner_v, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
        omega
    _ ≤ (k1Entry is0 z (min m MCAP) j : ℚ) / (PUNIT : ℚ) := by
        rw [k1Entry_min_mcap]
        exact k1Entry_sound is0 hz hm_le hj

/-- Workhorse lemma: 2-target same-leaf `k2Entry` hit-count bound on `(Z, M)`. -/
theorem k2_hit_bound (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Nibble)
    {j : Nat} (hz : Fintype.card Z ≤ Q_PAIR) (hj : j ≤ Fintype.card Z) :
    let z := Fintype.card Z
    let m := M.card
    umean (Z → Nibble) (fun rZ => umean (M → Rk) fun wi =>
      (if (Finset.univ.filter fun i : Z => rZ i = l).card = j then (1 : ℚ) else 0) *
        (covProbZ is0 word M l rZ wi) ^ 2) ≤
      (k2Entry is0 z (min m MCAP) j : ℚ) / (PUNIT : ℚ) := by
  intro z m
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  let ZM := {i : Z // i ∉ M}
  have hm_le : m ≤ z := Finset.card_le_univ M
  have hMcard : Fintype.card M = m := Fintype.card_coe M
  have hZMcard : Fintype.card ZM = z - m := by rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [umean_split_finset M]
  rw [umean_hit_fiber16 (α := M) l]
  simp_rw [umean_hit_fiber16 (α := {i : Z // i ∉ M}) l, umean_sum, umean_mul_left]
  have hHA (H : Finset M) (A : Finset ZM) :
      umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun gO =>
        umean ({i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) fun gU =>
          (if (Finset.univ.filter fun i : Z =>
            (if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
             else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) = l).card = j
          then (1 : ℚ) else 0) *
          umean (M → Rk) (fun wi =>
            (covProbZ is0 word M l
              (fun i => if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
                        else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) wi) ^ 2)) ≤
      (if H.card + A.card = j then (1 : ℚ) else 0) *
        ((loc2GL256 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (PUNIT : ℚ)) := by
    have hcnt (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l})
        (gU : {i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) :
        (Finset.univ.filter fun i : Z =>
          (if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
           else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) = l).card =
        H.card + A.card := by
      have hdisj : Disjoint (H.map ⟨Subtype.val, Subtype.val_injective⟩)
          (A.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨_, hM⟩, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨⟨_, hnM⟩, _, heq⟩
        dsimp at heq; subst heq; exact hnM hM
      have heq : (Finset.univ.filter fun i : Z =>
          (if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
           else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) = l) =
          H.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ A.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        by_cases hM : i ∈ M
        · simp only [hM, ↓reduceDIte]
          by_cases hH : (⟨i, hM⟩ : M) ∈ H
          · simp only [hH, ↓reduceDIte, true_iff]; exact Or.inl ⟨⟨i, hM⟩, hH, rfl⟩
          · simp only [hH, ↓reduceDIte, (gO ⟨⟨i, hM⟩, hH⟩).property, false_iff]
            rintro (⟨⟨j, hj⟩, hjH, rfl⟩ | ⟨⟨j, hj⟩, _, rfl⟩)
            · exact hH hjH
            · exact hj hM
        · simp only [hM, ↓reduceDIte]
          by_cases hA : (⟨i, hM⟩ : ZM) ∈ A
          · simp only [hA, ↓reduceDIte, true_iff]; exact Or.inr ⟨⟨i, hM⟩, hA, rfl⟩
          · simp only [hA, ↓reduceDIte, (gU ⟨⟨i, hM⟩, hA⟩).property, false_iff]
            rintro (⟨⟨j, hj⟩, _, rfl⟩ | ⟨⟨j, hj⟩, hjA, rfl⟩)
            · exact hM hj
            · exact hA hjA
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    simp_rw [hcnt, umean_mul_left]
    by_cases hjeq : H.card + A.card = j
    · rw [if_pos hjeq, one_mul, one_mul]
      let O := {i : M // i ∉ H}
      let U := {i : ZM // i ∉ A}
      let eO : (O → {x : Nibble // x ≠ l}) × (O → Rk) ≃ (O → {x : Nibble // x ≠ l} × Rk) :=
        (funProdEquiv O {x : Nibble // x ≠ l} (Rk)).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × (U → {x : Nibble // x ≠ l}) ×
            (H → Rk) × (O → Rk) × Rk × Rk) ≃
          ((Rk × Rk) ×
            (((H → Rk) × (O → {x : Nibble // x ≠ l} × Rk)) ×
              (U → {x : Nibble // x ≠ l}))) :=
        { toFun := fun ⟨gO, gU, wH, wO, w1, w2⟩ => ((w1, w2), ((wH, eO (gO, wO)), gU))
          invFun := fun ⟨(w1, w2), ((wH, go), gU)⟩ => ((eO.symm go).1, gU, wH, (eO.symm go).2, w1, w2)
          left_inv := fun ⟨gO, gU, wH, wO, w1, w2⟩ => by rfl
          right_inv := fun ⟨(w1, w2), ((wH, go), gU)⟩ => by rfl }
      have hreord : umean (O → {x : Nibble // x ≠ l}) (fun gO =>
            umean (U → {x : Nibble // x ≠ l}) fun gU =>
              umean (M → Rk) fun wi =>
                (covProbZ is0 word M l
                  (fun i => if hM : i ∈ M then (if hH : (⟨i, hM⟩ : M) ∈ H then l else (gO ⟨⟨i, hM⟩, hH⟩).val)
                            else (if hA : (⟨i, hM⟩ : ZM) ∈ A then l else (gU ⟨⟨i, hM⟩, hA⟩).val)) wi) ^ 2) =
          umean ((Rk × Rk) ×
            (((H → Rk) × (O → {x : Nibble // x ≠ l} × Rk)) ×
              (U → {x : Nibble // x ≠ l}))) (fun p =>
            if (∀ d : Fin 4,
                  (∃ h : H, hitMeetsGL hm (word p.1.1) (word (p.2.1.1 h)) d) ∨
                  (∃ o : O, otherMeetsGL hm l (word p.1.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
                  crossCoversBlock l p.2.2 d) ∧
               (∀ d : Fin 4,
                  (∃ h : H, hitMeetsGL hm (word p.1.2) (word (p.2.1.1 h)) d) ∨
                  (∃ o : O, otherMeetsGL hm l (word p.1.2) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
                  crossCoversBlock l p.2.2 d)
            then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [covProbZ, umean_sq_eq, umean_split_finset H (A := Rk), umean_prod]
        refine umean_congr fun gO => umean_congr fun gU => umean_congr fun wH =>
          umean_congr fun wO => umean_congr fun w1 => umean_congr fun w2 => ?_
        have h1 := covLocalZ_fiber_iffR hm word M l H A gO gU w1 wH wO
        have h2 := covLocalZ_fiber_iffR hm word M l H A gO gU w2 wH wO
        exact ind_mul_ind_iff h1 h2
      rw [hreord]
      have hloc := guardless_local2_umean256 is0 word hloc l H O U
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      have hOcard : Fintype.card O = m - H.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
      have hUcard : Fintype.card U = z - m - A.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hZMcard]
      rw [hHcard, hOcard, hUcard] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    · rw [if_neg hjeq, zero_mul, zero_mul]
  calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
          ((15 : ℚ) ^ (Fintype.card M - H.card) / (16 : ℚ) ^ Fintype.card M) *
          ∑ A ∈ (Finset.univ : Finset ZM).powerset,
            ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
            ((if H.card + A.card = j then (1 : ℚ) else 0) *
              ((loc2GL256 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (PUNIT : ℚ))) := by
        refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hHA H A) (by positivity)
    _ = ∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1),
          binom16Q m v * binom16Q (z - m) a *
            ((if v + a = j then (1 : ℚ) else 0) *
              ((loc2GL256 is0 v (m - v) (z - m - a) : ℚ) / (PUNIT : ℚ))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
          (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
        rw [hMcard]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hAfib : ∀ v' : Nat,
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
              ((if v' + A.card = j then (1 : ℚ) else 0) *
                ((loc2GL256 is0 v' (m - v') (z - m - A.card) : ℚ) / (PUNIT : ℚ))) =
            ∑ a ∈ Finset.range (z - m + 1),
              binom16Q (z - m) a *
              ((if v' + a = j then (1 : ℚ) else 0) *
                ((loc2GL256 is0 v' (m - v') (z - m - a) : ℚ) / (PUNIT : ℚ))) := fun v' => by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ZM + 1))
            (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
          rw [hZMcard]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.powersetCard_eq_filter]
          have hc : ∑ A ∈ (Finset.univ : Finset ZM).powersetCard a,
              ((15 : ℚ) ^ (z - m - A.card) / (16 : ℚ) ^ (z - m)) *
              ((if v' + A.card = j then (1 : ℚ) else 0) *
                ((loc2GL256 is0 v' (m - v') (z - m - A.card) : ℚ) / (PUNIT : ℚ))) =
              ((Finset.univ : Finset ZM).powersetCard a).card •
                (((15 : ℚ) ^ (z - m - a) / (16 : ℚ) ^ (z - m)) *
                  ((if v' + a = j then (1 : ℚ) else 0) *
                    ((loc2GL256 is0 v' (m - v') (z - m - a) : ℚ) / (PUNIT : ℚ)))) := by
            rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]), Finset.sum_const]
          rw [hc, Finset.card_powersetCard, Finset.card_univ, hZMcard, nsmul_eq_mul, binom16Q]
          push_cast; ring
        rw [← Finset.powersetCard_eq_filter]
        have hcH : ∑ H ∈ (Finset.univ : Finset M).powersetCard v,
            ((15 : ℚ) ^ (m - H.card) / (16 : ℚ) ^ m) *
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
              ((if H.card + A.card = j then (1 : ℚ) else 0) *
                ((loc2GL256 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (PUNIT : ℚ))) =
            ((Finset.univ : Finset M).powersetCard v).card •
              (((15 : ℚ) ^ (m - v) / (16 : ℚ) ^ m) *
                ∑ a ∈ Finset.range (z - m + 1),
                  binom16Q (z - m) a *
                  ((if v + a = j then (1 : ℚ) else 0) *
                    ((loc2GL256 is0 v (m - v) (z - m - a) : ℚ) / (PUNIT : ℚ)))) := by
          rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_powersetCard.mp hH).2, hAfib v]), Finset.sum_const]
        rw [hcH, Finset.card_powersetCard, Finset.card_univ, hMcard, nsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold binom16Q; push_cast; ring
    _ = ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
          binom16Q m v * binom16Q (z - m) (j - v) *
            ((loc2GL256 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) := by
        have hinner_v (v : Nat) (hv : v ∈ Finset.range (m + 1)) :
            ∑ a ∈ Finset.range (z - m + 1),
              binom16Q m v * binom16Q (z - m) a *
                ((if v + a = j then (1 : ℚ) else 0) *
                  ((loc2GL256 is0 v (m - v) (z - m - a) : ℚ) / (PUNIT : ℚ))) =
            if v ∈ Finset.Icc (j - (z - m)) (min m j) then
              binom16Q m v * binom16Q (z - m) (j - v) *
                ((loc2GL256 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ))
            else 0 := by
          have hvle : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          by_cases hmem : v ∈ Finset.Icc (j - (z - m)) (min m j)
          · rw [if_pos hmem]
            simp only [Finset.mem_Icc, le_min_iff] at hmem
            rw [Finset.sum_eq_single (j - v)]
            · rw [if_pos (by omega), one_mul]
            · intro a _ hne; rw [if_neg (by omega), zero_mul, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [if_neg hmem]
            simp only [Finset.mem_Icc, le_min_iff] at hmem
            refine Finset.sum_eq_zero fun a ha => ?_
            have hale : a ≤ z - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [if_neg (by omega), zero_mul, mul_zero]
        rw [Finset.sum_congr rfl hinner_v, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
        omega
    _ ≤ (k2Entry is0 z (min m MCAP) j : ℚ) / (PUNIT : ℚ) := by
        rw [k2Entry_min_mcap]
        exact k2Entry_sound is0 hz hm_le hj

private theorem covLocalZ_split_fiber_iff {Z : Type} [Fintype Z] [DecidableEq Z]
    {sh : BgsShape} (hm : sh.m = 4) (M : Finset Z) (lp : NePair)
    (V1 V2 : Finset M) (hdisjV : Disjoint V1 V2)
    (A1 A2 : Finset {i : Z // i ∉ M}) (hdisjA : Disjoint A1 A2)
    (gO : {i : M // i ∉ V1 ∧ i ∉ V2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})
    (gU : {i : {j : Z // j ∉ M} // i ∉ A1 ∧ i ∉ A2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})
    (w1 w2 : ValidCW sh)
    (wV1 : V1 → ValidCW sh) (wV2 : V2 → ValidCW sh)
    (wO : {i : M // i ∉ V1 ∧ i ∉ V2} → ValidCW sh) :
    let ZM := {i : Z // i ∉ M}
    let O := {i : M // i ∉ V1 ∧ i ∉ V2}
    let U := {i : ZM // i ∉ A1 ∧ i ∉ A2}
    let rZ : Z → Nibble := fun i =>
      if hM : i ∈ M then
        if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
        else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
        else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
      else
        if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
        else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
        else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
    let wi : M → ValidCW sh := (funSplit3Equiv V1 V2 hdisjV).symm (wV1, wV2, wO)
    (covLocalZ hm M lp.val.1 rZ w1 wi ∧ covLocalZ hm M lp.val.2 rZ w2 wi) ↔
      ((∀ d : Fin 4,
          (∃ h : V1, hitMeetsGL hm w1 (wV1 h) d) ∨
          (∃ h : V2, priorMeetsGL lp.val.1 (fun i => (w1.val ⟨i.val, by omega⟩).val)
            lp.val.2 (fun i => ((wV2 h).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.1 (fun i => (w1.val ⟨i.val, by omega⟩).val)
            (gO o').val (fun i => ((wO o').val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Nibble, inSibBlock d lp.val.1 x →
            (decide (0 < A2.card) = true ∧ x = lp.val.2) ∨ ∃ i : U, (gU i).val = x)) ∧
       (∀ d : Fin 4,
          (∃ h : V2, hitMeetsGL hm w2 (wV2 h) d) ∨
          (∃ h : V1, priorMeetsGL lp.val.2 (fun i => (w2.val ⟨i.val, by omega⟩).val)
            lp.val.1 (fun i => ((wV1 h).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.2 (fun i => (w2.val ⟨i.val, by omega⟩).val)
            (gO o').val (fun i => ((wO o').val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Nibble, inSibBlock d lp.val.2 x →
            (decide (0 < A1.card) = true ∧ x = lp.val.1) ∨ ∃ i : U, (gU i).val = x))) := by
  intro ZM O U rZ wi
  apply and_congr
  · apply forall_congr'; intro d; constructor
    · rintro (⟨i, hi⟩ | hcr)
      · by_cases h1 : i ∈ V1
        · left; refine ⟨⟨i, h1⟩, ?_⟩
          simp only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, ↓reduceDIte, priorMeetsGL] at hi
          rcases hi with hbad | ⟨_, hle⟩
          · exact absurd rfl (ne_of_inSibBlock d lp.val.1 lp.val.1 hbad)
          · exact hle
        · by_cases h2 : i ∈ V2
          · right; left; refine ⟨⟨i, h2⟩, ?_⟩
            simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte] using hi
          · right; right; left; refine ⟨⟨i, ⟨h1, h2⟩⟩, ?_⟩
            simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte] using hi
      · right; right; right; intro x hx
        obtain ⟨i, hM, hri⟩ := hcr x hx
        simp only [rZ, hM, ↓reduceDIte] at hri
        by_cases h1 : (⟨i, hM⟩ : ZM) ∈ A1
        · simp only [h1, ↓reduceDIte] at hri
          exact absurd hri.symm (ne_of_inSibBlock d lp.val.1 x hx)
        · by_cases h2 : (⟨i, hM⟩ : ZM) ∈ A2
          · simp only [h1, h2, ↓reduceDIte] at hri
            left; exact ⟨decide_eq_true (Finset.card_pos.mpr ⟨⟨i, hM⟩, h2⟩), hri.symm⟩
          · simp only [h1, h2, ↓reduceDIte] at hri
            right; exact ⟨⟨⟨i, hM⟩, ⟨h1, h2⟩⟩, hri⟩
    · rintro (⟨⟨i, h1⟩, hh⟩ | ⟨⟨i, h2⟩, hp⟩ | ⟨⟨i, ⟨h1, h2⟩⟩, ho⟩ | hcr)
      · left; refine ⟨i, ?_⟩
        simp only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, ↓reduceDIte, priorMeetsGL]
        exact Or.inr ⟨rfl, hh⟩
      · have h1 : i ∉ V1 := Finset.disjoint_right.mp hdisjV h2
        left; refine ⟨i, ?_⟩
        simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte] using hp
      · left; refine ⟨i, ?_⟩
        simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte] using ho
      · right; intro x hx
        rcases hcr x hx with ⟨hpos, rfl⟩ | ⟨⟨⟨i, hM⟩, ⟨h1, h2⟩⟩, hgu⟩
        · obtain ⟨⟨i, hM⟩, h2⟩ := Finset.card_pos.mp (of_decide_eq_true hpos)
          have h1 : (⟨i, hM⟩ : ZM) ∉ A1 := Finset.disjoint_right.mp hdisjA h2
          exact ⟨i, hM, by simp [rZ, hM, h1, h2]⟩
        · exact ⟨i, hM, by simp [rZ, hM, h1, h2, hgu]⟩
  · apply forall_congr'; intro d; constructor
    · rintro (⟨i, hi⟩ | hcr)
      · by_cases h1 : i ∈ V1
        · right; left; refine ⟨⟨i, h1⟩, ?_⟩
          simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, ↓reduceDIte] using hi
        · by_cases h2 : i ∈ V2
          · left; refine ⟨⟨i, h2⟩, ?_⟩
            simp only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte, priorMeetsGL] at hi
            rcases hi with hbad | ⟨_, hle⟩
            · exact absurd rfl (ne_of_inSibBlock d lp.val.2 lp.val.2 hbad)
            · exact hle
          · right; right; left; refine ⟨⟨i, ⟨h1, h2⟩⟩, ?_⟩
            simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte] using hi
      · right; right; right; intro x hx
        obtain ⟨i, hM, hri⟩ := hcr x hx
        simp only [rZ, hM, ↓reduceDIte] at hri
        by_cases h1 : (⟨i, hM⟩ : ZM) ∈ A1
        · simp only [h1, ↓reduceDIte] at hri
          left; exact ⟨decide_eq_true (Finset.card_pos.mpr ⟨⟨i, hM⟩, h1⟩), hri.symm⟩
        · by_cases h2 : (⟨i, hM⟩ : ZM) ∈ A2
          · simp only [h1, h2, ↓reduceDIte] at hri
            exact absurd hri.symm (ne_of_inSibBlock d lp.val.2 x hx)
          · simp only [h1, h2, ↓reduceDIte] at hri
            right; exact ⟨⟨⟨i, hM⟩, ⟨h1, h2⟩⟩, hri⟩
    · rintro (⟨⟨i, h2⟩, hh⟩ | ⟨⟨i, h1⟩, hp⟩ | ⟨⟨i, ⟨h1, h2⟩⟩, ho⟩ | hcr)
      · have h1 : i ∉ V1 := Finset.disjoint_right.mp hdisjV h2
        left; refine ⟨i, ?_⟩
        simp only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte, priorMeetsGL]
        exact Or.inr ⟨rfl, hh⟩
      · left; refine ⟨i, ?_⟩
        simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, ↓reduceDIte] using hp
      · left; refine ⟨i, ?_⟩
        simpa only [rZ, wi, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, h1, h2, ↓reduceDIte] using ho
      · right; intro x hx
        rcases hcr x hx with ⟨hpos, rfl⟩ | ⟨⟨⟨i, hM⟩, ⟨h1, h2⟩⟩, hgu⟩
        · obtain ⟨⟨i, hM⟩, h1⟩ := Finset.card_pos.mp (of_decide_eq_true hpos)
          exact ⟨i, hM, by simp [rZ, hM, h1]⟩
        · exact ⟨i, hM, by simp [rZ, hM, h1, h2, hgu]⟩


private theorem covLocalZ_split_fiber_iffR {Z : Type} [Fintype Z] [DecidableEq Z]
    {sh : BgsShape} (hm : sh.m = 4) {Rk : Type} (word : Rk → ValidCW sh) (M : Finset Z) (lp : NePair)
    (V1 V2 : Finset M) (hdisjV : Disjoint V1 V2)
    (A1 A2 : Finset {i : Z // i ∉ M}) (hdisjA : Disjoint A1 A2)
    (gO : {i : M // i ∉ V1 ∧ i ∉ V2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})
    (gU : {i : {j : Z // j ∉ M} // i ∉ A1 ∧ i ∉ A2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})
    (w1 w2 : Rk)
    (wV1 : V1 → Rk) (wV2 : V2 → Rk)
    (wO : {i : M // i ∉ V1 ∧ i ∉ V2} → Rk) :
    let ZM := {i : Z // i ∉ M}
    let O := {i : M // i ∉ V1 ∧ i ∉ V2}
    let U := {i : ZM // i ∉ A1 ∧ i ∉ A2}
    let rZ : Z → Nibble := fun i =>
      if hM : i ∈ M then
        if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
        else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
        else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
      else
        if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
        else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
        else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
    let wi : M → Rk := (funSplit3Equiv V1 V2 hdisjV).symm (wV1, wV2, wO)
    (covLocalZ hm M lp.val.1 rZ (word w1) (fun i => word (wi i)) ∧
     covLocalZ hm M lp.val.2 rZ (word w2) (fun i => word (wi i))) ↔
      ((∀ d : Fin 4,
          (∃ h : V1, hitMeetsGL hm (word w1) (word (wV1 h)) d) ∨
          (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word w1).val ⟨i.val, by omega⟩).val)
            lp.val.2 (fun i => ((word (wV2 h)).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word w1).val ⟨i.val, by omega⟩).val)
            (gO o').val (fun i => ((word (wO o')).val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Nibble, inSibBlock d lp.val.1 x →
            (decide (0 < A2.card) = true ∧ x = lp.val.2) ∨ ∃ i : U, (gU i).val = x)) ∧
       (∀ d : Fin 4,
          (∃ h : V2, hitMeetsGL hm (word w2) (word (wV2 h)) d) ∨
          (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word w2).val ⟨i.val, by omega⟩).val)
            lp.val.1 (fun i => ((word (wV1 h)).val ⟨i.val, by omega⟩).val) d) ∨
          (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word w2).val ⟨i.val, by omega⟩).val)
            (gO o').val (fun i => ((word (wO o')).val ⟨i.val, by omega⟩).val) d) ∨
          (∀ x : Nibble, inSibBlock d lp.val.2 x →
            (decide (0 < A1.card) = true ∧ x = lp.val.1) ∨ ∃ i : U, (gU i).val = x))) := by
  intro ZM O U rZ wi
  have hwi : (fun i : M => word (wi i)) =
      (funSplit3Equiv V1 V2 hdisjV).symm (fun h => word (wV1 h), fun h => word (wV2 h), fun o => word (wO o)) := by
    funext i; simp only [wi, funSplit3Equiv, Equiv.coe_fn_symm_mk]
    split_ifs <;> rfl
  rw [hwi]
  exact covLocalZ_split_fiber_iff hm M lp V1 V2 hdisjV A1 A2 hdisjA gO gU
    (word w1) (word w2) (fun h => word (wV1 h)) (fun h => word (wV2 h)) (fun o => word (wO o))

/-- Workhorse lemma: exact split-leaf (`Vs sne`) hit-count bound on `(Z, M)` averaged over `NePair`. -/
theorem kSplit_hit_bound (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z)
    {a b : Nat} (hz : Fintype.card Z ≤ Q_PAIR) (hab : a + b ≤ Fintype.card Z) :
    let z := Fintype.card Z
    let m := M.card
    umean NePair (fun lp =>
      umean (Z → Nibble) fun rZ => umean (M → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
          (covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) ≤
      (kSplitEntry is0 z (min m MCAP) a b : ℚ) / (PUNIT : ℚ) := by
  intro z m
  let sh := if is0 then shape0 else shapeM
  let hm := hmOf is0
  let ZM := {i : Z // i ∉ M}
  have hm_le : m ≤ z := Finset.card_le_univ M
  have hMcard : Fintype.card M = m := Fintype.card_coe M
  have hZMcard : Fintype.card ZM = z - m := by rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hsplit_lp (lp : NePair) :
      umean (Z → Nibble) (fun rZ => umean (M → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
          (covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) =
      ∑ V1 ∈ (Finset.univ : Finset M).powerset,
        ∑ V2 ∈ (Finset.univ \ V1).powerset,
          ((14 : ℚ) ^ (Fintype.card M - V1.card - V2.card) / (16 : ℚ) ^ Fintype.card M) *
          ∑ A1 ∈ (Finset.univ : Finset ZM).powerset,
            ∑ A2 ∈ (Finset.univ \ A1).powerset,
              ((14 : ℚ) ^ (Fintype.card ZM - A1.card - A2.card) / (16 : ℚ) ^ Fintype.card ZM) *
              umean ({i : M // i ∉ V1 ∧ i ∉ V2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) (fun gO =>
                umean ({i : ZM // i ∉ A1 ∧ i ∉ A2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) fun gU =>
                  let rZ : Z → Nibble := fun i =>
                    if hM : i ∈ M then
                      if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
                      else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
                      else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
                    else
                      if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
                      else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
                      else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
                  (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                      (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
                    umean (M → Rk) (fun wi =>
                      covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) := by
    rw [umean_split_finset M]
    rw [umean_hit_fiber2_16 (α := M) lp.property]
    refine Finset.sum_congr rfl fun V1 _ => Finset.sum_congr rfl fun V2 _ => ?_
    congr 1
    simp_rw [umean_hit_fiber2_16 (α := {i : Z // i ∉ M}) lp.property, umean_sum, umean_mul_left]
    rfl
  rw [umean_congr hsplit_lp]
  simp_rw [umean_sum, umean_mul_left, umean_sum, umean_mul_left]
  -- Bound each fixed `(V1, V2, A1, A2)` fiber averaged over `lp : NePair` using `guardless_locSplit_umean256`!
  have hfib (V1 : Finset M) (V2 : Finset M) (hV2 : V2 ∈ (Finset.univ \ V1).powerset)
      (A1 : Finset ZM) (A2 : Finset ZM) (hA2 : A2 ∈ (Finset.univ \ A1).powerset) :
      umean NePair (fun lp =>
        umean ({i : M // i ∉ V1 ∧ i ∉ V2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) fun gO =>
          umean ({i : ZM // i ∉ A1 ∧ i ∉ A2} → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) fun gU =>
            let rZ : Z → Nibble := fun i =>
              if hM : i ∈ M then
                if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
                else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
                else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
              else
                if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
                else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
                else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
            (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
              umean (M → Rk) (fun wi =>
                covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) ≤
      (if V1.card + A1.card = a ∧ V2.card + A2.card = b then (1 : ℚ) else 0) *
        ((locSplitGL256 is0 V1.card V2.card (m - V1.card - V2.card)
          (decide (0 < A1.card)) (decide (0 < A2.card)) (z - m - A1.card - A2.card) : ℚ) / (PUNIT : ℚ)) := by
    have hdisjV : Disjoint V1 V2 := by
      rw [Finset.disjoint_right]; intro i hi
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV2 hi)).2
    have hdisjA : Disjoint A1 A2 := by
      rw [Finset.disjoint_right]; intro i hi
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hA2 hi)).2
    let O := {i : M // i ∉ V1 ∧ i ∉ V2}
    let U := {i : ZM // i ∉ A1 ∧ i ∉ A2}
    have hcnt (lp : NePair) (gO : O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})
        (gU : U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) :
        let rZ : Z → Nibble := fun i =>
          if hM : i ∈ M then
            if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
            else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
            else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
          else
            if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
            else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
            else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
        (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = V1.card + A1.card ∧
        (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = V2.card + A2.card := by
      intro rZ
      constructor
      · have hd : Disjoint (V1.map ⟨Subtype.val, Subtype.val_injective⟩)
            (A1.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_map.mp h1 with ⟨⟨_, hM⟩, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨⟨_, hnM⟩, _, heq⟩
          dsimp at heq; subst heq; exact hnM hM
        have heq : (Finset.univ.filter fun i : Z => rZ i = lp.val.1) =
            V1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ A1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          by_cases hM : i ∈ M
          · simp only [rZ, hM, ↓reduceDIte]
            by_cases h1 : (⟨i, hM⟩ : M) ∈ V1
            · simp only [h1, ↓reduceDIte, true_iff]; exact Or.inl ⟨⟨i, hM⟩, h1, rfl⟩
            · by_cases h2 : (⟨i, hM⟩ : M) ∈ V2
              · simp only [h1, h2, ↓reduceDIte, lp.property.symm, false_iff]
                rintro (⟨⟨j, hj⟩, hj1, rfl⟩ | ⟨⟨j, hj⟩, _, rfl⟩)
                · exact h1 hj1
                · exact hj hM
              · simp only [h1, h2, ↓reduceDIte, (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).property.1, false_iff]
                rintro (⟨⟨j, hj⟩, hj1, rfl⟩ | ⟨⟨j, hj⟩, _, rfl⟩)
                · exact h1 hj1
                · exact hj hM
          · simp only [rZ, hM, ↓reduceDIte]
            by_cases h1 : (⟨i, hM⟩ : ZM) ∈ A1
            · simp only [h1, ↓reduceDIte, true_iff]; exact Or.inr ⟨⟨i, hM⟩, h1, rfl⟩
            · by_cases h2 : (⟨i, hM⟩ : ZM) ∈ A2
              · simp only [h1, h2, ↓reduceDIte, lp.property.symm, false_iff]
                rintro (⟨⟨j, hj⟩, _, rfl⟩ | ⟨⟨j, hj⟩, hj1, rfl⟩)
                · exact hM hj
                · exact h1 hj1
              · simp only [h1, h2, ↓reduceDIte, (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).property.1, false_iff]
                rintro (⟨⟨j, hj⟩, _, rfl⟩ | ⟨⟨j, hj⟩, hj1, rfl⟩)
                · exact hM hj
                · exact h1 hj1
        rw [heq, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]
      · have hd : Disjoint (V2.map ⟨Subtype.val, Subtype.val_injective⟩)
            (A2.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_map.mp h1 with ⟨⟨_, hM⟩, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨⟨_, hnM⟩, _, heq⟩
          dsimp at heq; subst heq; exact hnM hM
        have heq : (Finset.univ.filter fun i : Z => rZ i = lp.val.2) =
            V2.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ A2.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          by_cases hM : i ∈ M
          · simp only [rZ, hM, ↓reduceDIte]
            by_cases h1 : (⟨i, hM⟩ : M) ∈ V1
            · have hn2 : (⟨i, hM⟩ : M) ∉ V2 := Finset.disjoint_left.mp hdisjV h1
              simp only [h1, ↓reduceDIte, lp.property, false_iff]
              rintro (⟨⟨j, hj⟩, hj2, rfl⟩ | ⟨⟨j, hj⟩, _, rfl⟩)
              · exact hn2 hj2
              · exact hj hM
            · by_cases h2 : (⟨i, hM⟩ : M) ∈ V2
              · simp only [h1, h2, ↓reduceDIte, true_iff]; exact Or.inl ⟨⟨i, hM⟩, h2, rfl⟩
              · simp only [h1, h2, ↓reduceDIte, (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).property.2, false_iff]
                rintro (⟨⟨j, hj⟩, hj2, rfl⟩ | ⟨⟨j, hj⟩, _, rfl⟩)
                · exact h2 hj2
                · exact hj hM
          · simp only [rZ, hM, ↓reduceDIte]
            by_cases h1 : (⟨i, hM⟩ : ZM) ∈ A1
            · have hn2 : (⟨i, hM⟩ : ZM) ∉ A2 := Finset.disjoint_left.mp hdisjA h1
              simp only [h1, ↓reduceDIte, lp.property, false_iff]
              rintro (⟨⟨j, hj⟩, _, rfl⟩ | ⟨⟨j, hj⟩, hj2, rfl⟩)
              · exact hM hj
              · exact hn2 hj2
            · by_cases h2 : (⟨i, hM⟩ : ZM) ∈ A2
              · simp only [h1, h2, ↓reduceDIte, true_iff]; exact Or.inr ⟨⟨i, hM⟩, h2, rfl⟩
              · simp only [h1, h2, ↓reduceDIte, (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).property.2, false_iff]
                rintro (⟨⟨j, hj⟩, _, rfl⟩ | ⟨⟨j, hj⟩, hj2, rfl⟩)
                · exact hM hj
                · exact h2 hj2
        rw [heq, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]
    have hrew_cnt : ∀ lp : NePair,
        umean (O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) (fun gO =>
          umean (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) fun gU =>
            let rZ : Z → Nibble := fun i =>
              if hM : i ∈ M then
                if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
                else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
                else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
              else
                if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
                else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
                else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
            (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
              umean (M → Rk) (fun wi =>
                covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) =
        (if V1.card + A1.card = a ∧ V2.card + A2.card = b then (1 : ℚ) else 0) *
          umean (O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) (fun gO =>
            umean (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) fun gU =>
              let rZ : Z → Nibble := fun i =>
                if hM : i ∈ M then
                  if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
                  else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
                  else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
                else
                  if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
                  else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
                  else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
              umean (M → Rk) (fun wi =>
                covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) := fun lp => by
      have h1 : ∀ (gO : O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})
            (gU : U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}),
          (if (Finset.univ.filter fun i : Z =>
            (if hM : i ∈ M then
              if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
              else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
              else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
            else
              if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
              else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
              else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val) = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z =>
            (if hM : i ∈ M then
              if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
              else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
              else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
            else
              if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
              else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
              else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val) = lp.val.2).card = b then (1 : ℚ) else 0) =
          (if V1.card + A1.card = a ∧ V2.card + A2.card = b then (1 : ℚ) else 0) := fun gO gU => by
        rw [(hcnt lp gO gU).1, (hcnt lp gO gU).2]
      simp_rw [h1, umean_mul_left]
    rw [umean_congr hrew_cnt, umean_mul_left]
    by_cases habeq : V1.card + A1.card = a ∧ V2.card + A2.card = b
    · rw [if_pos habeq, one_mul, one_mul]
      have hreord_lp (lp : NePair) :
          umean (O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) (fun gO =>
            umean (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) fun gU =>
              let rZ : Z → Nibble := fun i =>
                if hM : i ∈ M then
                  if h1 : (⟨i, hM⟩ : M) ∈ V1 then lp.val.1
                  else if h2 : (⟨i, hM⟩ : M) ∈ V2 then lp.val.2
                  else (gO ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
                else
                  if h1 : (⟨i, hM⟩ : ZM) ∈ A1 then lp.val.1
                  else if h2 : (⟨i, hM⟩ : ZM) ∈ A2 then lp.val.2
                  else (gU ⟨⟨i, hM⟩, ⟨h1, h2⟩⟩).val
              umean (M → Rk) (fun wi =>
                covProbZ is0 word M lp.val.1 rZ wi * covProbZ is0 word M lp.val.2 rZ wi)) =
          umean ((Rk × Rk) ×
            (((V1 → Rk) × (V2 → Rk)) ×
             ((O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × Rk) ×
              (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})))) (fun p =>
            if (∀ d : Fin 4,
                  (∃ h : V1, hitMeetsGL hm (word p.1.1) (word (p.2.1.1 h)) d) ∨
                  (∃ h : V2, priorMeetsGL lp.val.1 (fun i => ((word p.1.1).val ⟨i.val, by omega⟩).val)
                    lp.val.2 (fun i => ((word (p.2.1.2 h)).val ⟨i.val, by omega⟩).val) d) ∨
                  (∃ o' : O, priorMeetsGL lp.val.1 (fun i => ((word p.1.1).val ⟨i.val, by omega⟩).val)
                    (p.2.2.1 o').1.val (fun i => ((word (p.2.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
                  (∀ x : Nibble, inSibBlock d lp.val.1 x →
                    (decide (0 < A2.card) = true ∧ x = lp.val.2) ∨ ∃ i : U, (p.2.2.2 i).val = x)) ∧
               (∀ d : Fin 4,
                  (∃ h : V2, hitMeetsGL hm (word p.1.2) (word (p.2.1.2 h)) d) ∨
                  (∃ h : V1, priorMeetsGL lp.val.2 (fun i => ((word p.1.2).val ⟨i.val, by omega⟩).val)
                    lp.val.1 (fun i => ((word (p.2.1.1 h)).val ⟨i.val, by omega⟩).val) d) ∨
                  (∃ o' : O, priorMeetsGL lp.val.2 (fun i => ((word p.1.2).val ⟨i.val, by omega⟩).val)
                    (p.2.2.1 o').1.val (fun i => ((word (p.2.2.1 o').2).val ⟨i.val, by omega⟩).val) d) ∨
                  (∀ x : Nibble, inSibBlock d lp.val.2 x →
                    (decide (0 < A1.card) = true ∧ x = lp.val.1) ∨ ∃ i : U, (p.2.2.2 i).val = x))
            then (1 : ℚ) else 0) := by
        let eO : (O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) × (O → Rk) ≃
            (O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × Rk) :=
          (funProdEquiv O {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2} (Rk)).symm
        let eAll : ((O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) ×
              (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2}) ×
              (V1 → Rk) × (V2 → Rk) × (O → Rk) ×
              Rk × Rk) ≃
            ((Rk × Rk) ×
              (((V1 → Rk) × (V2 → Rk)) ×
               ((O → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2} × Rk) ×
                (U → {x : Nibble // x ≠ lp.val.1 ∧ x ≠ lp.val.2})))) :=
          { toFun := fun ⟨gO, gU, wV1, wV2, wO, w1, w2⟩ => ((w1, w2), ((wV1, wV2), (eO (gO, wO), gU)))
            invFun := fun ⟨(w1, w2), ((wV1, wV2), (go, gU))⟩ =>
              ((eO.symm go).1, gU, wV1, wV2, (eO.symm go).2, w1, w2)
            left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨(_, _), ((_, _), (_, _))⟩ => rfl }
        rw [← umean_equiv eAll]
        simp_rw [covProbZ, ← umean_prod_mul, umean_split3_finset V1 V2 hdisjV (A := Rk), umean_prod]
        refine umean_congr fun gO => umean_congr fun gU => umean_congr fun wV1 =>
          umean_congr fun wV2 => umean_congr fun wO => umean_congr fun w1 => umean_congr fun w2 => ?_
        have hiff := covLocalZ_split_fiber_iffR hm word M lp V1 V2 hdisjV A1 A2 hdisjA gO gU w1 w2 wV1 wV2 wO
        dsimp only [eAll, eO, funProdEquiv, Equiv.coe_fn_symm_mk]
        exact (ind_mul_ind_iff Iff.rfl Iff.rfl).trans (if_congr hiff rfl rfl)
      rw [umean_congr hreord_lp]
      have hloc' := guardless_locSplit_umean256 is0 word hloc V1 V2 O U (decide (0 < A1.card)) (decide (0 < A2.card))
      have hV1c : Fintype.card V1 = V1.card := Fintype.card_coe V1
      have hV2c : Fintype.card V2 = V2.card := Fintype.card_coe V2
      have hOc : Fintype.card O = m - V1.card - V2.card := by
        rw [card_subtype_not_mem_disj hdisjV, hMcard]
      have hUc : Fintype.card U = z - m - A1.card - A2.card := by
        rw [card_subtype_not_mem_disj hdisjA, hZMcard]
      rw [hV1c, hV2c, hOc, hUc] at hloc'
      refine le_trans (le_of_eq ?_) hloc'
      refine umean_fintype_congr_fun _ _ fun lp => umean_fintype_congr_fun _ _ fun p => ?_
      exact if_congr Iff.rfl rfl rfl
    · rw [if_neg habeq, zero_mul, zero_mul]
  calc _ ≤ ∑ V1 ∈ (Finset.univ : Finset M).powerset,
          ∑ V2 ∈ (Finset.univ \ V1).powerset,
            ((14 : ℚ) ^ (Fintype.card M - V1.card - V2.card) / (16 : ℚ) ^ Fintype.card M) *
            ∑ A1 ∈ (Finset.univ : Finset ZM).powerset,
              ∑ A2 ∈ (Finset.univ \ A1).powerset,
                ((14 : ℚ) ^ (Fintype.card ZM - A1.card - A2.card) / (16 : ℚ) ^ Fintype.card ZM) *
                ((if V1.card + A1.card = a ∧ V2.card + A2.card = b then (1 : ℚ) else 0) *
                  ((locSplitGL256 is0 V1.card V2.card (m - V1.card - V2.card)
                    (decide (0 < A1.card)) (decide (0 < A2.card)) (z - m - A1.card - A2.card) : ℚ) / (PUNIT : ℚ))) := by
        refine Finset.sum_le_sum fun V1 _ => Finset.sum_le_sum fun V2 hV2 =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A1 _ => Finset.sum_le_sum fun A2 hA2 =>
            mul_le_mul_of_nonneg_left (hfib V1 V2 hV2 A1 A2 hA2) (by positivity)) (by positivity)
    _ = ∑ v1 ∈ Finset.range (m + 1), ∑ v2 ∈ Finset.range (m - v1 + 1),
          ∑ a1 ∈ Finset.range (z - m + 1), ∑ a2 ∈ Finset.range (z - m - a1 + 1),
            multinom16Q m v1 v2 * multinom16Q (z - m) a1 a2 *
              ((if v1 + a1 = a ∧ v2 + a2 = b then (1 : ℚ) else 0) *
                ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                  (decide (0 < a1)) (decide (0 < a2)) (z - m - a1 - a2) : ℚ) / (PUNIT : ℚ))) := by
        have hA (v1 v2 : Nat) := sum_powerset_disj_card (α := ZM) hZMcard (fun a1 a2 =>
          (if v1 + a1 = a ∧ v2 + a2 = b then (1 : ℚ) else 0) *
            ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
              (decide (0 < a1)) (decide (0 < a2)) (z - m - a1 - a2) : ℚ) / (PUNIT : ℚ)))
        simp_rw [hA]
        rw [sum_powerset_disj_card (α := M) hMcard (fun v1 v2 =>
          ∑ a1 ∈ Finset.range (z - m + 1), ∑ a2 ∈ Finset.range (z - m - a1 + 1),
            multinom16Q (z - m) a1 a2 *
              ((if v1 + a1 = a ∧ v2 + a2 = b then (1 : ℚ) else 0) *
                ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                  (decide (0 < a1)) (decide (0 < a2)) (z - m - a1 - a2) : ℚ) / (PUNIT : ℚ))))]
        refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => by ring
    _ = ∑ v1 ∈ Finset.range (min m a + 1),
          ∑ v2 ∈ Finset.range (min (m - v1) b + 1),
            (if a - v1 + (b - v2) ≤ z - m then
              multinom16Q m v1 v2 * multinom16Q (z - m) (a - v1) (b - v2) *
                ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                  (decide (0 < a - v1)) (decide (0 < b - v2))
                  ((z - m) - (a - v1) - (b - v2)) : ℚ) / (PUNIT : ℚ))
            else 0) := by
        have hcollapse (v1 v2 : Nat) :
            ∑ a1 ∈ Finset.range (z - m + 1), ∑ a2 ∈ Finset.range (z - m - a1 + 1),
              multinom16Q m v1 v2 * multinom16Q (z - m) a1 a2 *
                ((if v1 + a1 = a ∧ v2 + a2 = b then (1 : ℚ) else 0) *
                  ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                    (decide (0 < a1)) (decide (0 < a2)) (z - m - a1 - a2) : ℚ) / (PUNIT : ℚ))) =
            if v1 ≤ a ∧ v2 ≤ b ∧ a - v1 + (b - v2) ≤ z - m then
              multinom16Q m v1 v2 * multinom16Q (z - m) (a - v1) (b - v2) *
                ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                  (decide (0 < a - v1)) (decide (0 < b - v2))
                  ((z - m) - (a - v1) - (b - v2)) : ℚ) / (PUNIT : ℚ))
            else 0 := by
          by_cases hc : v1 ≤ a ∧ v2 ≤ b ∧ a - v1 + (b - v2) ≤ z - m
          · rw [if_pos hc]
            rw [Finset.sum_eq_single (a - v1)]
            · rw [Finset.sum_eq_single (b - v2)]
              · rw [if_pos ⟨by omega, by omega⟩, one_mul]
              · intro a2 _ hne2; rw [if_neg (by omega), zero_mul, mul_zero]
              · intro hnot2; exact absurd (Finset.mem_range.mpr (by omega)) hnot2
            · intro a1 _ hne1
              exact Finset.sum_eq_zero fun a2 _ => by rw [if_neg (by omega), zero_mul, mul_zero]
            · intro hnot1; exact absurd (Finset.mem_range.mpr (by omega)) hnot1
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun a1 ha1 => Finset.sum_eq_zero fun a2 ha2 => ?_
            have ha1' := Finset.mem_range.mp ha1
            have ha2' := Finset.mem_range.mp ha2
            rw [if_neg (by omega), zero_mul, mul_zero]
        simp_rw [hcollapse]
        calc ∑ v1 ∈ Finset.range (m + 1), ∑ v2 ∈ Finset.range (m - v1 + 1),
              (if v1 ≤ a ∧ v2 ≤ b ∧ a - v1 + (b - v2) ≤ z - m then
                multinom16Q m v1 v2 * multinom16Q (z - m) (a - v1) (b - v2) *
                  ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                    (decide (0 < a - v1)) (decide (0 < b - v2))
                    ((z - m) - (a - v1) - (b - v2)) : ℚ) / (PUNIT : ℚ))
              else 0)
            = ∑ v1 ∈ Finset.range (min m a + 1), ∑ v2 ∈ Finset.range (m - v1 + 1),
              (if v1 ≤ a ∧ v2 ≤ b ∧ a - v1 + (b - v2) ≤ z - m then
                multinom16Q m v1 v2 * multinom16Q (z - m) (a - v1) (b - v2) *
                  ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                    (decide (0 < a - v1)) (decide (0 < b - v2))
                    ((z - m) - (a - v1) - (b - v2)) : ℚ) / (PUNIT : ℚ))
              else 0) := by
                symm
                refine Finset.sum_subset (Finset.range_mono (by omega)) fun v1 hv1 hnot => ?_
                have hv1gt : a < v1 := by simp only [Finset.mem_range] at hv1 hnot; omega
                exact Finset.sum_eq_zero fun v2 _ => if_neg (by omega)
          _ = ∑ v1 ∈ Finset.range (min m a + 1), ∑ v2 ∈ Finset.range (min (m - v1) b + 1),
              (if a - v1 + (b - v2) ≤ z - m then
                multinom16Q m v1 v2 * multinom16Q (z - m) (a - v1) (b - v2) *
                  ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                    (decide (0 < a - v1)) (decide (0 < b - v2))
                    ((z - m) - (a - v1) - (b - v2)) : ℚ) / (PUNIT : ℚ))
              else 0) := by
                refine Finset.sum_congr rfl fun v1 hv1 => ?_
                have hv1le : v1 ≤ a := by have := Finset.mem_range.mp hv1; omega
                calc _ = ∑ v2 ∈ Finset.range (min (m - v1) b + 1),
                          (if v1 ≤ a ∧ v2 ≤ b ∧ a - v1 + (b - v2) ≤ z - m then
                            multinom16Q m v1 v2 * multinom16Q (z - m) (a - v1) (b - v2) *
                              ((locSplitGL256 is0 v1 v2 (m - v1 - v2)
                                (decide (0 < a - v1)) (decide (0 < b - v2))
                                ((z - m) - (a - v1) - (b - v2)) : ℚ) / (PUNIT : ℚ))
                          else 0) := by
                            symm
                            refine Finset.sum_subset (Finset.range_mono (by omega)) fun v2 hv2 hnot => ?_
                            have hv2gt : b < v2 := by simp only [Finset.mem_range] at hv2 hnot; omega
                            exact if_neg (by omega)
                  _ = _ := by
                        refine Finset.sum_congr rfl fun v2 hv2 => ?_
                        have hv2le : v2 ≤ b := by have := Finset.mem_range.mp hv2; omega
                        by_cases hzm : a - v1 + (b - v2) ≤ z - m
                        · rw [if_pos ⟨hv1le, hv2le, hzm⟩, if_pos hzm]
                        · rw [if_neg (by tauto), if_neg hzm]
    _ ≤ (kSplitEntry is0 z (min m MCAP) a b : ℚ) / (PUNIT : ℚ) := by
        rw [kSplitEntry_min_mcap]
        exact kSplitEntry_sound is0 hz hm_le hab


/-- Generic Pigeonhole + `capPigeon` bound averaged over `NePair` (`lp.1 ≠ lp.2`). -/
theorem pigeon_generic_bound {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [Nonempty W]
    {a b val : Nat} (hz : Fintype.card Z ≤ Q_PAIR)
    (f : Nibble → (Z → Nibble) → W → ℚ)
    (hf0 : ∀ l rZ w, 0 ≤ f l rZ w) (hf1 : ∀ l rZ w, f l rZ w ≤ 1)
    (hval : ∀ l : Nibble,
      umean (Z → Nibble) (fun rZ => umean W fun w =>
        (if (Finset.univ.filter fun i : Z => rZ i = l).card = a then (1 : ℚ) else 0) * f l rZ w) ≤
      (val : ℚ) / (PUNIT : ℚ)) :
    umean NePair (fun lp =>
      umean (Z → Nibble) fun rZ => umean W fun w =>
        (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
          f lp.val.1 rZ w) ≤
      (capPigeon (Fintype.card Z) a b val : ℚ) / (PUNIT : ℚ) := by
  refine capPigeon_sound hz ?_ ?_ ?_
  · have hper : ∀ lp : NePair,
        umean (Z → Nibble) (fun rZ => umean W fun w =>
          (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
              (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
            f lp.val.1 rZ w) ≤ multinom16Q (Fintype.card Z) a b := fun lp => by
      calc _ ≤ umean (Z → Nibble) (fun rZ => umean W fun _ =>
              if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                 (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) := by
            refine umean_mono fun rZ => umean_mono fun w => ?_
            split_ifs
            · simpa using hf1 lp.val.1 rZ w
            · simp
        _ = umean (Z → Nibble) (fun rZ =>
              if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                 (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) :=
            umean_congr fun _ => umean_const _ _
        _ = multinom16Q (Fintype.card Z) a b := umean_hit_pair_ind lp.property a b
    have : Nonempty NePair := ⟨⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩⟩
    exact (umean_mono hper).trans_eq (umean_const _ _)
  · have hper : ∀ lp : NePair,
        umean (Z → Nibble) (fun rZ => umean W fun w =>
          (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
              (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
            f lp.val.1 rZ w) ≤ (val : ℚ) / (PUNIT : ℚ) := fun lp => by
      refine (umean_mono fun rZ => umean_mono fun w => ?_).trans (hval lp.val.1)
      by_cases ha : (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a
      · by_cases hb : (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b
        · simp [ha, hb]
        · simp [ha, hb, hf0 lp.val.1 rZ w]
      · simp [ha]
    have : Nonempty NePair := ⟨⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩⟩
    exact (umean_mono hper).trans_eq (umean_const _ _)
  · intro hb
    rw [umean_nePair_eq (fun l₁ l₂ => umean (Z → Nibble) fun rZ => umean W fun w =>
      (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
          (Finset.univ.filter fun i : Z => rZ i = l₂).card = b then (1 : ℚ) else 0) *
        f l₁ rZ w)]
    have hper (l₁ : Nibble) :
        umean {l₂ : Nibble // l₂ ≠ l₁} (fun l₂ =>
          umean (Z → Nibble) fun rZ => umean W fun w =>
            (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = l₂.val).card = b then (1 : ℚ) else 0) *
              f l₁ rZ w) ≤
        (((Fintype.card Z - a) / b : Nat) : ℚ) / 15 * ((val : ℚ) / (PUNIT : ℚ)) := by
      rw [umean_comm]
      have hinner (rZ : Z → Nibble) :
          umean {l₂ : Nibble // l₂ ≠ l₁} (fun l₂ => umean W fun w =>
            (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = l₂.val).card = b then (1 : ℚ) else 0) *
              f l₁ rZ w) ≤
          (((Fintype.card Z - a) / b : Nat) : ℚ) / 15 *
            umean W (fun w =>
              (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a then (1 : ℚ) else 0) *
                f l₁ rZ w) := by
        by_cases ha : (Finset.univ.filter fun i : Z => rZ i = l₁).card = a
        · have hrew : ∀ l₂ : {l₂ : Nibble // l₂ ≠ l₁},
              umean W (fun w =>
                (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
                    (Finset.univ.filter fun i : Z => rZ i = l₂.val).card = b then (1 : ℚ) else 0) *
                  f l₁ rZ w) =
              (if (Finset.univ.filter fun i : Z => rZ i = l₂.val).card = b then (1 : ℚ) else 0) *
                umean W (fun w => f l₁ rZ w) := fun l₂ => by
            rw [← umean_mul_left]; refine umean_congr fun w => by simp [ha]
          simp_rw [hrew, umean_mul_right, if_pos ha, one_mul]
          exact mul_le_mul_of_nonneg_right (pigeonhole_ne_nibble rZ l₁ ha hb)
            (umean_nonneg fun w => hf0 l₁ rZ w)
        · have : Nonempty {l₂ : Nibble // l₂ ≠ l₁} :=
            ⟨⟨⟨if l₁.val = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h => by
              have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩⟩
          simp [ha, umean_const]
      calc _ ≤ umean (Z → Nibble) (fun rZ =>
              (((Fintype.card Z - a) / b : Nat) : ℚ) / 15 *
                umean W (fun w =>
                  (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a then (1 : ℚ) else 0) *
                    f l₁ rZ w)) := umean_mono hinner
        _ = (((Fintype.card Z - a) / b : Nat) : ℚ) / 15 *
              umean (Z → Nibble) (fun rZ => umean W fun w =>
                (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a then (1 : ℚ) else 0) *
                  f l₁ rZ w) := umean_mul_left _ _
        _ ≤ (((Fintype.card Z - a) / b : Nat) : ℚ) / 15 * ((val : ℚ) / (PUNIT : ℚ)) :=
            mul_le_mul_of_nonneg_left (hval l₁) (by positivity)
    exact (umean_mono hper).trans_eq (umean_const _ _)

theorem pigeon_k1_bound (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z)
    {a b : Nat} (hz : Fintype.card Z ≤ Q_PAIR) (ha : a ≤ Fintype.card Z) :
    umean NePair (fun lp =>
      umean (Z → Nibble) fun rZ => umean (M → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
          covProbZ is0 word M lp.val.1 rZ wi) ≤
      (capPigeon (Fintype.card Z) a b (k1Entry is0 (Fintype.card Z) (min M.card MCAP) a) : ℚ) / (PUNIT : ℚ) := by
  exact pigeon_generic_bound hz (covProbZ is0 word M)
    (covProbZ_nonneg is0 word M) (covProbZ_le_one is0 word M)
    (fun l => k1_hit_bound is0 word hloc M l hz ha)

theorem pigeon_k2_bound (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z)
    {a b : Nat} (hz : Fintype.card Z ≤ Q_PAIR) (ha : a ≤ Fintype.card Z) :
    umean NePair (fun lp =>
      umean (Z → Nibble) fun rZ => umean (M → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
          (covProbZ is0 word M lp.val.1 rZ wi) ^ 2) ≤
      (capPigeon (Fintype.card Z) a b (k2Entry is0 (Fintype.card Z) (min M.card MCAP) a) : ℚ) / (PUNIT : ℚ) := by
  exact pigeon_generic_bound hz (fun l rZ wi => (covProbZ is0 word M l rZ wi) ^ 2)
    (fun l rZ wi => sq_nonneg _)
    (fun l rZ wi => by
      have h0 := covProbZ_nonneg is0 word M l rZ wi
      have h1 := covProbZ_le_one is0 word M l rZ wi
      nlinarith)
    (fun l => k2_hit_bound is0 word hloc M l hz ha)

theorem pointwise_k1_bound (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z)
    {l₁ l₂ : Nibble} (hne : l₁ ≠ l₂)
    {a b : Nat} (hz : Fintype.card Z ≤ Q_PAIR) (ha : a ≤ Fintype.card Z) :
    umean (Z → Nibble) (fun rZ => umean (M → Rk) fun wi =>
      (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
          (Finset.univ.filter fun i : Z => rZ i = l₂).card = b then (1 : ℚ) else 0) *
        covProbZ is0 word M l₁ rZ wi) ≤
      (min (m16Exact (Fintype.card Z) a b) (k1Entry is0 (Fintype.card Z) (min M.card MCAP) a) : ℚ) /
        (PUNIT : ℚ) := by
  have h1 : umean (Z → Nibble) (fun rZ => umean (M → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = l₂).card = b then (1 : ℚ) else 0) *
          covProbZ is0 word M l₁ rZ wi) ≤
      (m16Exact (Fintype.card Z) a b : ℚ) / (PUNIT : ℚ) := by
    rw [m16Exact_eq hz, ← umean_hit_pair_ind (α := Z) hne a b]
    calc _ ≤ umean (Z → Nibble) (fun rZ => umean (M → Rk) fun _ =>
            if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
               (Finset.univ.filter fun i : Z => rZ i = l₂).card = b then (1 : ℚ) else 0) := by
          refine umean_mono fun rZ => umean_mono fun wi => ?_
          split_ifs
          · simpa using covProbZ_le_one is0 word M l₁ rZ wi
          · simp
      _ = _ := umean_congr fun _ => umean_const _ _
  have h2 : umean (Z → Nibble) (fun rZ => umean (M → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = l₁).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = l₂).card = b then (1 : ℚ) else 0) *
          covProbZ is0 word M l₁ rZ wi) ≤
      (k1Entry is0 (Fintype.card Z) (min M.card MCAP) a : ℚ) / (PUNIT : ℚ) := by
    refine (umean_mono fun rZ => umean_mono fun wi => ?_).trans (k1_hit_bound is0 word hloc M l₁ hz ha)
    by_cases hha : (Finset.univ.filter fun i : Z => rZ i = l₁).card = a
    · by_cases hhb : (Finset.univ.filter fun i : Z => rZ i = l₂).card = b
      · simp [hha, hhb]
      · simp [hha, hhb, covProbZ_nonneg is0 word M l₁ rZ wi]
    · simp [hha]
  rcases le_total (m16Exact (Fintype.card Z) a b) (k1Entry is0 (Fintype.card Z) (min M.card MCAP) a) with h | h
  · rw [min_eq_left (by exact_mod_cast h)]; exact h1
  · rw [min_eq_right (by exact_mod_cast h)]; exact h2

/-! ### 6. 3-State Invariant (`PairStateBound`), Round-11 Base Case, and One-Round Operator -/

/-- Exact 3-state upper-bound invariant linking `PairState` (`vs`, `v1`, `v2`) to any symmetric
    2-target continuation expectation `F : (I → Owner) → Owner → Owner → ℚ`. -/
def PairStateBound {I : Type} [Fintype I] [DecidableEq I]
    (st : PairState) (F : (I → Owner) → Owner → Owner → ℚ) : Prop :=
  (∀ p t1 t2, 0 ≤ F p t1 t2 ∧ F p t1 t2 ≤ 1) ∧
  (∀ p t, F p t t ≤ (st.vs (sameRecent p t).card (sameOwner p t).card : ℚ) / (PUNIT : ℚ)) ∧
  (∀ p t1 t2, t1 ≠ t2 → t1.recent = t2.recent →
    F p t1 t2 ≤ (st.v1 (sameRecent p t1).card (sameOwner p t1).card (sameOwner p t2).card : ℚ) / (PUNIT : ℚ)) ∧
  (∀ p t1 t2, t1.recent ≠ t2.recent →
    F p t1 t2 ≤ (st.v2 (sameRecent p t1).card (sameOwner p t1).card
                       (sameRecent p t2).card (sameOwner p t2).card : ℚ) / (PUNIT : ℚ))

/-- Exact physical 2-target suffix expectation on `SufTape k`. -/
noncomputable def pairSufF {I : Type} [Fintype I] [DecidableEq I] (k : Nat)
    (p : I → Owner) (t1 t2 : Owner) : ℚ :=
  umean (SufTape k) fun x1 => umean (SufTape k) fun x2 => umean (I → SufTape k) fun h =>
    if passSuf k p t1 x1 h ∧ passSuf k p t2 x2 h then (1 : ℚ) else 0

theorem pairSufF_symm {I : Type} [Fintype I] [DecidableEq I] (k : Nat)
    (p : I → Owner) (t1 t2 : Owner) :
    pairSufF k p t1 t2 = pairSufF k p t2 t1 := by
  unfold pairSufF
  rw [umean_comm]
  refine umean_congr fun x2 => umean_congr fun x1 => umean_congr fun h => ?_
  exact if_congr and_comm rfl rfl

private theorem nonempty_sufTape : ∀ k, Nonempty (SufTape k)
  | 0 => ⟨(⟨0, by decide⟩, (⟨0, by decide⟩ : BgsRankL))⟩
  | k + 1 => ⟨((⟨0, by decide⟩, Classical.arbitrary BgsRankM), (nonempty_sufTape k).some)⟩

private theorem covL_iff_sameOwner {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Owner) (t : Owner) (x : Fin 4 × BgsRankL) (h : I → Fin 4 × BgsRankL) :
    covL p t x.1 (fun i => (h i).1) (rkWordL x.2) (fun i => rkWordL (h i).2) ↔
      ∀ j : Fin 3, ∃ i : sameOwner p t,
        priorMeetsLGT x.1 (fun k => ((rkWordL x.2).val k).val) (h i.val).1 (fun k => ((rkWordL (h i.val).2).val k).val) j := by
  apply forall_congr'; intro j; constructor
  · rintro ⟨i, hi, hme⟩; exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hme⟩
  · rintro ⟨⟨i, hi⟩, hme⟩; exact ⟨i, (Finset.mem_filter.mp hi).2, hme⟩

/-- Round-11 base case (`k = 0`): `pairSufF 0` satisfies `PairStateBound initPairState`. -/
theorem initPairState_bound {I : Type} [Fintype I] [DecidableEq I]
    (hTerm : PairTermCertHypR BgsRankL rkWordL) :
    PairStateBound initPairState (pairSufF (I := I) 0) := by
  have hne0 : Nonempty (Fin 4 × BgsRankL) := nonempty_sufTape 0
  have hbounds : ∀ p t1 t2, 0 ≤ pairSufF (I := I) 0 p t1 t2 ∧ pairSufF (I := I) 0 p t1 t2 ≤ 1 := by
    intro p t1 t2
    refine ⟨umean_nonneg fun _ => umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num, ?_⟩
    calc pairSufF (I := I) 0 p t1 t2
        ≤ umean (SufTape 0) (fun _ => umean (SufTape 0) fun _ => umean (I → SufTape 0) fun _ => (1 : ℚ)) :=
          umean_mono fun _ => umean_mono fun _ => umean_mono fun _ => by split_ifs <;> norm_num
      _ = 1 := by simp [umean_const]
  have hne_pair : ∀ (p : I → Owner) (t1 t2 : Owner), t1 ≠ t2 →
      pairSufF (I := I) 0 p t1 t2 ≤
        (pRnd1 (tvL1_256 (min (sameOwner p t1).card MCAP) *
                tvL1_256 (min (sameOwner p t2).card MCAP)) : ℚ) / (PUNIT : ℚ) := by
    intro p t1 t2 hne
    let M1 := sameOwner p t1
    let M2 := sameOwner p t2
    have hdisj : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfac : pairSufF (I := I) 0 p t1 t2 =
        (umean (Fin 4 × BgsRankL) fun x1 => umean (M1 → Fin 4 × BgsRankL) fun h1 =>
          if (∀ j : Fin 3, ∃ i : M1,
            priorMeetsLGT x1.1 (fun k => ((rkWordL x1.2).val k).val) (h1 i).1 (fun k => ((rkWordL (h1 i).2).val k).val) j)
          then (1 : ℚ) else 0) *
        (umean (Fin 4 × BgsRankL) fun x2 => umean (M2 → Fin 4 × BgsRankL) fun h2 =>
          if (∀ j : Fin 3, ∃ i : M2,
            priorMeetsLGT x2.1 (fun k => ((rkWordL x2.2).val k).val) (h2 i).1 (fun k => ((rkWordL (h2 i).2).val k).val) j)
          then (1 : ℚ) else 0) := by
      unfold pairSufF
      have hinner (x1 x2 : Fin 4 × BgsRankL) :
          umean (I → Fin 4 × BgsRankL) (fun h =>
            if passSuf 0 p t1 x1 h ∧ passSuf 0 p t2 x2 h then (1 : ℚ) else 0) =
          (umean (M1 → Fin 4 × BgsRankL) fun h1 =>
            if (∀ j : Fin 3, ∃ i : M1,
              priorMeetsLGT x1.1 (fun k => ((rkWordL x1.2).val k).val) (h1 i).1 (fun k => ((rkWordL (h1 i).2).val k).val) j)
            then (1 : ℚ) else 0) *
          (umean (M2 → Fin 4 × BgsRankL) fun h2 =>
            if (∀ j : Fin 3, ∃ i : M2,
              priorMeetsLGT x2.1 (fun k => ((rkWordL x2.2).val k).val) (h2 i).1 (fun k => ((rkWordL (h2 i).2).val k).val) j)
            then (1 : ℚ) else 0) := by
        rw [umean_split3_finset M1 M2 hdisj]
        have hstep (h1 : M1 → Fin 4 × BgsRankL) (h2 : M2 → Fin 4 × BgsRankL)
            (h3 : {i : I // i ∉ M1 ∧ i ∉ M2} → Fin 4 × BgsRankL) :
            (if passSuf 0 p t1 x1 ((funSplit3Equiv M1 M2 hdisj).symm (h1, h2, h3)) ∧
                passSuf 0 p t2 x2 ((funSplit3Equiv M1 M2 hdisj).symm (h1, h2, h3)) then (1 : ℚ) else 0) =
            (if (∀ j : Fin 3, ∃ i : M1,
              priorMeetsLGT x1.1 (fun k => ((rkWordL x1.2).val k).val) (h1 i).1 (fun k => ((rkWordL (h1 i).2).val k).val) j)
             then (1 : ℚ) else 0) *
            (if (∀ j : Fin 3, ∃ i : M2,
              priorMeetsLGT x2.1 (fun k => ((rkWordL x2.2).val k).val) (h2 i).1 (fun k => ((rkWordL (h2 i).2).val k).val) j)
             then (1 : ℚ) else 0) := by
          have e1 : passSuf 0 p t1 x1 ((funSplit3Equiv M1 M2 hdisj).symm (h1, h2, h3)) ↔
              ∀ j : Fin 3, ∃ i : M1,
                priorMeetsLGT x1.1 (fun k => ((rkWordL x1.2).val k).val) (h1 i).1 (fun k => ((rkWordL (h1 i).2).val k).val) j := by
            rw [passSuf, covL_iff_sameOwner]
            refine forall_congr' fun j => exists_congr fun i => ?_
            simp [funSplit3Equiv]
          have e2 : passSuf 0 p t2 x2 ((funSplit3Equiv M1 M2 hdisj).symm (h1, h2, h3)) ↔
              ∀ j : Fin 3, ∃ i : M2,
                priorMeetsLGT x2.1 (fun k => ((rkWordL x2.2).val k).val) (h2 i).1 (fun k => ((rkWordL (h2 i).2).val k).val) j := by
            rw [passSuf, covL_iff_sameOwner]
            refine forall_congr' fun j => exists_congr fun i => ?_
            have hn1 : i.val ∉ M1 := Finset.disjoint_right.mp hdisj i.property
            simp [funSplit3Equiv, hn1]
          exact (ind_mul_ind_iff e1.symm e2.symm).symm
        simp_rw [hstep, umean_const, umean_mul_left, umean_mul_right]
      simp_rw [hinner, umean_mul_left, umean_mul_right]
    have hb1 : umean (Fin 4 × BgsRankL) (fun x1 => umean (M1 → Fin 4 × BgsRankL) fun h1 =>
          if (∀ j : Fin 3, ∃ i : M1,
            priorMeetsLGT x1.1 (fun k => ((rkWordL x1.2).val k).val) (h1 i).1 (fun k => ((rkWordL (h1 i).2).val k).val) j)
          then (1 : ℚ) else 0) ≤ (tvL1_256 M1.card : ℚ) / (PUNIT : ℚ) := by
      have h := lgt_local1_umean256 rkWordL hTerm M1
      rw [Fintype.card_coe] at h
      refine le_trans (le_of_eq ?_) h
      refine umean_fintype_congr_fun _ _ fun x1 => umean_fintype_congr_fun _ _ fun h1 => ?_
      exact if_congr Iff.rfl rfl rfl
    have hb2 : umean (Fin 4 × BgsRankL) (fun x2 => umean (M2 → Fin 4 × BgsRankL) fun h2 =>
          if (∀ j : Fin 3, ∃ i : M2,
            priorMeetsLGT x2.1 (fun k => ((rkWordL x2.2).val k).val) (h2 i).1 (fun k => ((rkWordL (h2 i).2).val k).val) j)
          then (1 : ℚ) else 0) ≤ (tvL1_256 M2.card : ℚ) / (PUNIT : ℚ) := by
      have h := lgt_local1_umean256 rkWordL hTerm M2
      rw [Fintype.card_coe] at h
      refine le_trans (le_of_eq ?_) h
      refine umean_fintype_congr_fun _ _ fun x2 => umean_fintype_congr_fun _ _ fun h2 => ?_
      exact if_congr Iff.rfl rfl rfl
    have hprod : pairSufF (I := I) 0 p t1 t2 ≤
        ((tvL1_256 (min M1.card MCAP) * tvL1_256 (min M2.card MCAP) : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
      rw [hfac, tvL1_256_min_mcap, tvL1_256_min_mcap]
      calc _ ≤ ((tvL1_256 M1.card : ℚ) / (PUNIT : ℚ)) * ((tvL1_256 M2.card : ℚ) / (PUNIT : ℚ)) :=
            mul_le_mul hb1 hb2 (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num) (by positivity)
        _ = _ := by push_cast; ring
    exact (le_min (hbounds p t1 t2).2 hprod).trans (min_one_le_pRnd1 _)
  refine ⟨hbounds, ?_, fun p t1 t2 hne _ => hne_pair p t1 t2 hne, fun p t1 t2 hne =>
    hne_pair p t1 t2 (fun heq => hne (congrArg Owner.recent heq))⟩
  intro p t
  let M := sameOwner p t
  have hrest : pairSufF (I := I) 0 p t t =
      umean (Fin 4 × BgsRankL) (fun x1 => umean (Fin 4 × BgsRankL) fun x2 =>
        umean (M → Fin 4 × BgsRankL) fun hM =>
          if (∀ j : Fin 3, ∃ i : M,
                priorMeetsLGT x1.1 (fun k => ((rkWordL x1.2).val k).val) (hM i).1 (fun k => ((rkWordL (hM i).2).val k).val) j) ∧
             (∀ j : Fin 3, ∃ i : M,
                priorMeetsLGT x2.1 (fun k => ((rkWordL x2.2).val k).val) (hM i).1 (fun k => ((rkWordL (hM i).2).val k).val) j)
          then (1 : ℚ) else 0) := by
    unfold pairSufF
    refine umean_congr fun x1 => umean_congr fun x2 => ?_
    rw [← umean_restrict_finset M (A := Fin 4 × BgsRankL)]
    refine umean_congr fun h => ?_
    exact if_congr (and_congr (covL_iff_sameOwner p t x1 h) (covL_iff_sameOwner p t x2 h)) rfl rfl
  dsimp only [initPairState]
  rw [hrest, tvL2_256_min_mcap]
  have h := lgt_local2_umean256 rkWordL hTerm M
  rw [Fintype.card_coe] at h
  refine le_trans (le_of_eq ?_) h
  refine umean_fintype_congr_fun _ _ fun x1 => umean_fintype_congr_fun _ _ fun x2 =>
    umean_fintype_congr_fun _ _ fun hM => ?_
  exact if_congr Iff.rfl rfl rfl

/-- One guardless round (`shape0` if `is0`, `shapeM` otherwise) 2-target expectation operator over a rank
    population `Rk` read through `word` (`rkWord0` / `rkWordM` on the rank tapes). -/
noncomputable def roundStepF {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (F : (I → Owner) → Owner → Owner → ℚ)
    (p : I → Owner) (t1 t2 : Owner) : ℚ :=
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  umean Nibble fun l1 => umean Nibble fun l2 =>
    umean (I → Nibble) fun r =>
      umean Rk fun w1 => umean Rk fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL hm p t1 l1 r (word w1) (fun i => word (wi i)) ∧
              covGL hm p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift l1) (t2.shift l2)

theorem roundStepF_bounds {I : Type} [Fintype I] [DecidableEq I] (is0 : Bool)
    {Rk : Type} [Fintype Rk] [Nonempty Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : ∀ p t1 t2, 0 ≤ F p t1 t2 ∧ F p t1 t2 ≤ 1)
    (p : I → Owner) (t1 t2 : Owner) :
    0 ≤ roundStepF is0 word F p t1 t2 ∧ roundStepF is0 word F p t1 t2 ≤ 1 := by
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  unfold roundStepF; dsimp only
  refine ⟨umean_nonneg fun l1 => umean_nonneg fun l2 => umean_nonneg fun r =>
      umean_nonneg fun w1 => umean_nonneg fun w2 => umean_nonneg fun wi =>
        mul_nonneg (by by_cases hc : covGL hm p t1 l1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l2 r (word w2) (fun i => word (wi i)) <;> simp [hc])
          (hF _ _ _).1, ?_⟩
  calc _ ≤ umean Nibble (fun _ => umean Nibble fun _ => umean (I → Nibble) fun _ =>
            umean Rk fun _ => umean Rk fun _ => umean (I → Rk) fun _ => (1 : ℚ)) :=
        umean_mono fun l1 => umean_mono fun l2 => umean_mono fun r =>
          umean_mono fun w1 => umean_mono fun w2 => umean_mono fun wi => by
            by_cases hc : covGL hm p t1 l1 r (word w1) (fun i => word (wi i)) ∧
                covGL hm p t2 l2 r (word w2) (fun i => word (wi i))
            · rw [if_pos hc, one_mul]; exact (hF _ _ _).2
            · rw [if_neg hc, zero_mul]; norm_num
    _ = 1 := by simp [umean_const]

theorem roundStepF_symm {I : Type} [Fintype I] [DecidableEq I] (is0 : Bool)
    {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hsym : ∀ p t1 t2, F p t1 t2 = F p t2 t1)
    (p : I → Owner) (t1 t2 : Owner) :
    roundStepF is0 word F p t1 t2 = roundStepF is0 word F p t2 t1 := by
  unfold roundStepF; dsimp only
  rw [umean_comm]
  refine umean_congr fun l2 => umean_congr fun l1 => umean_congr fun r => ?_
  rw [umean_comm]
  refine umean_congr fun w2 => umean_congr fun w1 => umean_congr fun wi => ?_
  rw [hsym]
  exact congrArg (· * _) (if_congr and_comm rfl rfl)

/-- Helper: `covGL` on `I` is equivalent to `covLocalZ` on `Z = sameRecent p t` with
    `M_Z = {i : Z | p i = t}`. -/
private theorem covGL_iff_covLocalZ {I : Type} [Fintype I] [DecidableEq I]
    {sh : BgsShape} (hm : sh.m = 4) (p : I → Owner) (t : Owner)
    (l : Nibble) (r : I → Nibble) (w : ValidCW sh) (wi : I → ValidCW sh) :
    covGL hm p t l r w wi ↔
      covLocalZ hm (Finset.univ.filter fun i : sameRecent p t => p i.val = t) l
        (fun i : sameRecent p t => r i.val) w
        (fun i : (Finset.univ.filter fun j : sameRecent p t => p j.val = t) => wi i.val.val) := by
  apply forall_congr'; intro d
  apply or_congr
  · constructor
    · rintro ⟨i, hi, hme⟩
      have hiz : i ∈ sameRecent p t := sameOwner_subset p t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact ⟨⟨⟨i, hiz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hme⟩
    · rintro ⟨⟨⟨i, _⟩, hiM⟩, hme⟩
      exact ⟨i, (Finset.mem_filter.mp hiM).2, hme⟩
  · apply forall_congr'; intro x; apply imp_congr_right; intro _
    constructor
    · rintro ⟨i, hrec, hne, hri⟩
      have hiz : i ∈ sameRecent p t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec⟩
      refine ⟨⟨i, hiz⟩, ?_, hri⟩
      intro hM; exact hne (Finset.mem_filter.mp hM).2
    · rintro ⟨⟨i, hiz⟩, hnM, hri⟩
      refine ⟨i, (Finset.mem_filter.mp hiz).2, ?_, hri⟩
      intro heq; exact hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)

/-- Rank form of `covGL_iff_covLocalZ`: target and prior ranks read through `word`. -/
theorem covGL_iff_covLocalZR {I : Type} [Fintype I] [DecidableEq I]
    {sh : BgsShape} (hm : sh.m = 4) {Rk : Type} (word : Rk → ValidCW sh) (p : I → Owner) (t : Owner)
    (l : Nibble) (r : I → Nibble) (w : Rk) (wi : I → Rk) :
    covGL hm p t l r (word w) (fun i => word (wi i)) ↔
      covLocalZ hm (Finset.univ.filter fun i : sameRecent p t => p i.val = t) l
        (fun i : sameRecent p t => r i.val) (word w)
        (fun i : (Finset.univ.filter fun j : sameRecent p t => p j.val = t) => word (wi i.val.val)) :=
  covGL_iff_covLocalZ hm p t l r (word w) (fun i => word (wi i))
theorem card_MZ_eq_sameOwner {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Owner) (t : Owner) :
    (Finset.univ.filter fun i : sameRecent p t => p i.val = t).card = (sameOwner p t).card := by
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi
    have hiz : i ∈ sameRecent p t := sameOwner_subset p t hi
    exact ⟨⟨i, hiz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩

private theorem sum_hit_pair_ind_eq_one {Z : Type} [Fintype Z] [DecidableEq Z]
    {l1 l2 : Nibble} (hne : l1 ≠ l2) (rZ : Z → Nibble) :
    ∑ a ∈ Finset.range (Fintype.card Z + 1), ∑ b ∈ Finset.range (Fintype.card Z - a + 1),
      (if (Finset.univ.filter fun i : Z => rZ i = l1).card = a ∧
          (Finset.univ.filter fun i : Z => rZ i = l2).card = b then (1 : ℚ) else 0) = 1 := by
  let a0 := (Finset.univ.filter fun i : Z => rZ i = l1).card
  let b0 := (Finset.univ.filter fun i : Z => rZ i = l2).card
  have hdisj : Disjoint (Finset.univ.filter fun i : Z => rZ i = l1)
      (Finset.univ.filter fun i : Z => rZ i = l2) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hab : a0 + b0 ≤ Fintype.card Z := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single b0]
    · simp [a0, b0]
    · intro b _ hb; simp [b0, hb.symm]
    · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [a0, ha.symm]
  · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha

private theorem sum_hit_single_ind_eq_one {Z : Type} [Fintype Z] [DecidableEq Z]
    (l : Nibble) (rZ : Z → Nibble) :
    ∑ j ∈ Finset.range (Fintype.card Z + 1),
      (if (Finset.univ.filter fun i : Z => rZ i = l).card = j then (1 : ℚ) else 0) = 1 := by
  let j0 := (Finset.univ.filter fun i : Z => rZ i = l).card
  have hj0 : j0 ≤ Fintype.card Z := Finset.card_le_univ _
  rw [Finset.sum_eq_single j0]
  · simp [j0]
  · intro j _ hj; simp [j0, hj.symm]
  · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj

theorem hit_split_card {I : Type} [Fintype I] [DecidableEq I]
    (Z : Finset I) (rZ : Z → Nibble) (rIZ : {i : I // i ∉ Z} → Nibble) (l : Nibble) :
    let r : I → Nibble := fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩
    (Z ∩ hitSet r l).card = (Finset.univ.filter fun i : Z => rZ i = l).card ∧
    (hitSet r l).card =
      (Finset.univ.filter fun i : Z => rZ i = l).card +
      (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card := by
  intro r
  have h1 : (Z ∩ hitSet r l).card = (Finset.univ.filter fun i : Z => rZ i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have hm := (Finset.mem_inter.mp hi).1
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, hm, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ h
      have hl := (Finset.mem_filter.mp h).2
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, hi, hl]⟩⟩, rfl⟩
  have h2 : ((Finset.univ \ Z) ∩ hitSet r l).card =
      (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2⟩) ?_ ?_ ?_
    · intro i hi
      have hnm := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, hnm, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ h
      have hl := (Finset.mem_filter.mp h).2
      exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, hi, hl]⟩⟩, rfl⟩
  have hpart := (hit_partition Z Z (hitSet r l) (Finset.Subset.refl Z)).2
  simp only [Finset.sdiff_self, Finset.empty_inter, Finset.card_empty, add_zero] at hpart
  exact ⟨h1, by rw [hpart, h1, h2]⟩

theorem hit_split3_card {I : Type} [Fintype I] [DecidableEq I]
    (Z1 Z2 : Finset I) (hdisj : Disjoint Z1 Z2)
    (r1 : Z1 → Nibble) (r2 : Z2 → Nibble) (rR : {i : I // i ∉ Z1 ∧ i ∉ Z2} → Nibble) (l : Nibble) :
    let r : I → Nibble := (funSplit3Equiv Z1 Z2 hdisj).symm (r1, r2, rR)
    (Z1 ∩ hitSet r l).card = (Finset.univ.filter fun i : Z1 => r1 i = l).card ∧
    (Z2 ∩ hitSet r l).card = (Finset.univ.filter fun i : Z2 => r2 i = l).card ∧
    (hitSet r l).card =
      (Finset.univ.filter fun i : Z1 => r1 i = l).card +
      (Finset.univ.filter fun i : Z2 => r2 i = l).card +
      (Finset.univ.filter fun i : {i : I // i ∉ Z1 ∧ i ∉ Z2} => rR i = l).card := by
  intro r
  have h1 : (Z1 ∩ hitSet r l).card = (Finset.univ.filter fun i : Z1 => r1 i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have hm := (Finset.mem_inter.mp hi).1
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, funSplit3Equiv, Equiv.coe_fn_symm_mk, hm, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ h
      have hl := (Finset.mem_filter.mp h).2
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [r, funSplit3Equiv, hi, hl]⟩⟩, rfl⟩
  have h2 : (Z2 ∩ hitSet r l).card = (Finset.univ.filter fun i : Z2 => r2 i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have hm := (Finset.mem_inter.mp hi).1
      have hn1 : i ∉ Z1 := Finset.disjoint_right.mp hdisj hm
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, hm, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ h
      have hn1 : i ∉ Z1 := Finset.disjoint_right.mp hdisj hi
      have hl := (Finset.mem_filter.mp h).2
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [r, funSplit3Equiv, hn1, hi, hl]⟩⟩, rfl⟩
  have h3 : ((Finset.univ \ (Z1 ∪ Z2)) ∩ hitSet r l).card =
      (Finset.univ.filter fun i : {i : I // i ∉ Z1 ∧ i ∉ Z2} => rR i = l).card := by
    refine Finset.card_bij (fun i hi => ⟨i, by
        have hsd := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2
        simp only [Finset.mem_union, not_or] at hsd; exact hsd⟩) ?_ ?_ ?_
    · intro i hi
      have hsd := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2
      simp only [Finset.mem_union, not_or] at hsd
      have hl := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      simp only [r, funSplit3Equiv, Equiv.coe_fn_symm_mk, hsd.1, hsd.2, ↓reduceDIte] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, ⟨hn1, hn2⟩⟩ h
      have hl := (Finset.mem_filter.mp h).2
      refine ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hn1, hn2]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r, funSplit3Equiv, hn1, hn2, hl]⟩⟩, rfl⟩
  have hd12 : Disjoint (Z1 ∩ hitSet r l) (Z2 ∩ hitSet r l) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd12R : Disjoint ((Z1 ∩ hitSet r l) ∪ (Z2 ∩ hitSet r l)) ((Finset.univ \ (Z1 ∪ Z2)) ∩ hitSet r l) := by
    rw [Finset.disjoint_left]; intro i ha hb
    have hsd := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
    rcases Finset.mem_union.mp ha with h | h
    · exact hsd (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
    · exact hsd (Finset.mem_union_right _ (Finset.mem_inter.mp h).1)
  have hunion : ((Z1 ∩ hitSet r l) ∪ (Z2 ∩ hitSet r l)) ∪ ((Finset.univ \ (Z1 ∪ Z2)) ∩ hitSet r l) =
      hitSet r l := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  refine ⟨h1, h2, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hd12R, Finset.card_union_of_disjoint hd12, h1, h2, h3]

/-! ### 7. Step S0 (`stepVsDef`), Step S1 (`stepV1Def`), and Step S2 (`stepV2Def`) Soundness -/

/-- Shared off-diagonal (`l₁ ≠ l₂`) Cauchy-Schwarz + Pigeonhole bound used by both `S0` and `S1`. -/
theorem step_sDiff_sameRecent_bound {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (p : I → Owner) (t1 t2 : Owner) (hrec : t1.recent = t2.recent) :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let q := Fintype.card I
    let z := (sameRecent p t1).card
    let m1c := min (sameOwner p t1).card MCAP
    let m2c := min (sameOwner p t2).card MCAP
    let rem := q - z
    umean NePair (fun lp =>
      umean (I → Nibble) fun r =>
        umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
      ((∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          pRnd1 (sqSEntry is0 z m1c a b * sqSEntry is0 z m2c b a) *
            e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
  intro sh hm q z m1c m2c rem
  let Z := sameRecent p t1
  have hZ2 : sameRecent p t2 = Z := by ext i; simp [Z, sameRecent, hrec]
  have hz_card : Fintype.card Z = z := Fintype.card_coe Z
  have hz_le : Fintype.card Z ≤ Q_PAIR := by rw [hz_card]; exact (Finset.card_le_univ Z).trans hq
  have hrem_card : Fintype.card {i : I // i ∉ Z} = rem := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let M1Z : Finset Z := Finset.univ.filter fun i : Z => p i.val = t1
  let M2Z : Finset Z := Finset.univ.filter fun i : Z => p i.val = t2
  have hM1c : M1Z.card = (sameOwner p t1).card := card_MZ_eq_sameOwner p t1
  have hM2c : M2Z.card = (sameOwner p t2).card := by
    have := card_MZ_eq_sameOwner p t2
    refine (Finset.card_bij (fun i _ => ⟨i.val, hZ2.symm ▸ i.property⟩) ?_ ?_ ?_).trans this
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : sameRecent p t2 → I) h)
    · intro ⟨i, hi⟩ h; exact ⟨⟨i, hZ2 ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩
  -- For each `lp : NePair`, first average over `rIZ` using `e2Step_sound` and over `(w1, w2)` into `covProbZ`!
  have hper_lp (lp : NePair) :
      umean (I → Nibble) (fun r =>
        umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
      ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
        (umean (Z → Nibble) fun rZ => umean (I → Rk) fun wi =>
          (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
              (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
            (covProbZ is0 word M1Z lp.val.1 rZ (fun i : M1Z => wi i.val.val) *
             covProbZ is0 word M2Z lp.val.2 rZ (fun i : M2Z => wi i.val.val))) *
          ((e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : ℚ) / (PUNIT : ℚ)) := by
    have hFstep (r : I → Nibble) :
        umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
          (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
        (umean (I → Rk) fun wi =>
          covProbZ is0 word M1Z lp.val.1 (fun i : Z => r i.val) (fun i : M1Z => wi i.val.val) *
          covProbZ is0 word M2Z lp.val.2 (fun i : Z => r i.val) (fun i : M2Z => wi i.val.val)) *
        ((st.v2 (hitSet r lp.val.1).card (min (Z ∩ hitSet r lp.val.1).card MCAP)
                (hitSet r lp.val.2).card (min (Z ∩ hitSet r lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      simp_rw [umean_mul_right]
      have hF' : F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2) ≤
          (st.v2 (hitSet r lp.val.1).card (min (Z ∩ hitSet r lp.val.1).card MCAP)
                 (hitSet r lp.val.2).card (min (Z ∩ hitSet r lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ) := by
        have h1 := hF.2.2.2 (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2) lp.property
        simp only [recent_shift, owner_shift, hZ2] at h1
        rwa [← hst_mcap.2.2] at h1
      have hcov : umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) =
          umean (I → Rk) (fun wi =>
            covProbZ is0 word M1Z lp.val.1 (fun i : Z => r i.val) (fun i : M1Z => wi i.val.val) *
            covProbZ is0 word M2Z lp.val.2 (fun i : Z => r i.val) (fun i : M2Z => wi i.val.val)) := by
        conv_lhs => enter [2, w1]; rw [umean_comm]
        rw [umean_comm]
        refine umean_congr fun wi => ?_
        unfold covProbZ; dsimp only
        rw [← umean_mul_right]
        refine umean_congr fun w1 => ?_
        rw [← umean_mul_left]
        refine umean_congr fun w2 => ?_
        have e1 := covGL_iff_covLocalZR hm word p t1 lp.val.1 r w1 wi
        have e2 : covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) ↔
            covLocalZ hm M2Z lp.val.2 (fun i : Z => r i.val) (word w2) (fun i : M2Z => word (wi i.val.val)) := by
          rw [covGL_iff_covLocalZR hm word p t2 lp.val.2 r w2 wi]
          apply forall_congr'; intro d; apply or_congr
          · constructor
            · rintro ⟨⟨⟨i, hi⟩, hiM⟩, hme⟩
              exact ⟨⟨⟨i, hZ2 ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiM).2⟩⟩, hme⟩
            · rintro ⟨⟨⟨i, hi⟩, hiM⟩, hme⟩
              exact ⟨⟨⟨i, hZ2.symm ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiM).2⟩⟩, hme⟩
          · apply forall_congr'; intro x; apply imp_congr_right; intro _
            constructor
            · rintro ⟨⟨i, hi⟩, hnM, hri⟩
              exact ⟨⟨i, hZ2 ▸ hi⟩, fun hM => hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩), hri⟩
            · rintro ⟨⟨i, hi⟩, hnM, hri⟩
              exact ⟨⟨i, hZ2.symm ▸ hi⟩, fun hM => hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩), hri⟩
        exact (ind_mul_ind_iff e1.symm e2.symm).symm
      rw [hcov]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
    refine (umean_mono hFstep).trans ?_
    rw [umean_split_finset Z]
    have hIZ (rZ : Z → Nibble) :
        umean ({i : I // i ∉ Z} → Nibble) (fun rIZ =>
          (umean (I → Rk) fun wi =>
            covProbZ is0 word M1Z lp.val.1 (fun i : Z => (if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩))
              (fun i : M1Z => wi i.val.val) *
            covProbZ is0 word M2Z lp.val.2 (fun i : Z => (if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩))
              (fun i : M2Z => wi i.val.val)) *
          ((st.v2 (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card MCAP)
                  (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card MCAP) : ℚ) /
            (PUNIT : ℚ))) ≤
        (umean (I → Rk) fun wi =>
          covProbZ is0 word M1Z lp.val.1 rZ (fun i : M1Z => wi i.val.val) *
          covProbZ is0 word M2Z lp.val.2 rZ (fun i : M2Z => wi i.val.val)) *
        ((e2Step st.v2 rem (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have harg : ∀ (rIZ : {i : I // i ∉ Z} → Nibble),
          (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) = rZ := fun _ => by
        funext ⟨i, hi⟩; simp [hi]
      simp_rw [harg, umean_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
      have hc : ∀ rIZ : {i : I // i ∉ Z} → Nibble,
          (st.v2 (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card MCAP)
                 (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card MCAP) : ℚ) /
            (PUNIT : ℚ) =
          (st.v2 ((Finset.univ.filter fun i : Z => rZ i = lp.val.1).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = lp.val.1).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
                 ((Finset.univ.filter fun i : Z => rZ i = lp.val.2).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = lp.val.2).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP) : ℚ) /
            (PUNIT : ℚ) := fun rIZ => by
        have h1 := hit_split_card Z rZ rIZ lp.val.1
        have h2 := hit_split_card Z rZ rIZ lp.val.2
        rw [h1.1, h1.2, h2.1, h2.2]
      rw [umean_congr hc]
      simpa only [hrem_card] using e2Step_sound (R := {i : I // i ∉ Z}) st.v2 lp.property
        (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card
        (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
        (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card
        (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP)
    refine (umean_mono hIZ).trans_eq ?_
    have hpart (rZ : Z → Nibble) :
        (umean (I → Rk) fun wi =>
          covProbZ is0 word M1Z lp.val.1 rZ (fun i : M1Z => wi i.val.val) *
          covProbZ is0 word M2Z lp.val.2 rZ (fun i : M2Z => wi i.val.val)) *
        ((e2Step st.v2 rem (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) =
        ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          (umean (I → Rk) fun wi =>
            (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
            (covProbZ is0 word M1Z lp.val.1 rZ (fun i : M1Z => wi i.val.val) *
             covProbZ is0 word M2Z lp.val.2 rZ (fun i : M2Z => wi i.val.val))) *
          ((e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have h1 := sum_hit_pair_ind_eq_one lp.property rZ
      rw [hz_card] at h1
      calc _ = 1 * _ := (one_mul _).symm
        _ = (∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
              (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                  (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0)) * _ := by
            rw [h1]
        _ = ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                           (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b
            · rw [if_pos hab, one_mul, hab.1, hab.2]
              simp only [one_mul]
            · rw [if_neg hab, zero_mul, umean_mul_left, zero_mul, zero_mul]
    simp_rw [hpart, umean_sum, umean_mul_right]
  -- Now average over `lp : NePair` and apply Cauchy-Schwarz + `pigeon_k2_bound` + `rat_cs_pair_le`!
  refine (umean_mono hper_lp).trans ?_
  simp_rw [umean_sum, umean_mul_right]
  have hterm (a : Nat) (ha : a ∈ Finset.range (z + 1)) (b : Nat) (hb : b ∈ Finset.range (z - a + 1)) :
      umean NePair (fun lp => umean (Z → Nibble) fun rZ => umean (I → Rk) fun wi =>
        (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
          (covProbZ is0 word M1Z lp.val.1 rZ (fun i : M1Z => wi i.val.val) *
           covProbZ is0 word M2Z lp.val.2 rZ (fun i : M2Z => wi i.val.val))) ≤
      (pRnd1 (sqSEntry is0 z m1c a b * sqSEntry is0 z m2c b a) : ℚ) / (PUNIT : ℚ) := by
    have hale : a ≤ Fintype.card Z := by rw [hz_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hble : b ≤ Fintype.card Z := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); rw [hz_card]; omega
    let E : ℚ := umean NePair fun lp => umean (Z → Nibble) fun rZ => umean (I → Rk) fun wi =>
      (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
          (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
        (covProbZ is0 word M1Z lp.val.1 rZ (fun i : M1Z => wi i.val.val) *
         covProbZ is0 word M2Z lp.val.2 rZ (fun i : M2Z => wi i.val.val))
    have hE0 : 0 ≤ E := umean_nonneg fun _ => umean_nonneg fun _ => umean_nonneg fun _ =>
      mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
    let f : (NePair × (Z → Nibble) × (I → Rk)) → ℚ := fun x =>
      (if (Finset.univ.filter fun i : Z => x.2.1 i = x.1.val.1).card = a ∧
          (Finset.univ.filter fun i : Z => x.2.1 i = x.1.val.2).card = b then (1 : ℚ) else 0) *
        covProbZ is0 word M1Z x.1.val.1 x.2.1 (fun i : M1Z => x.2.2 i.val.val)
    let g : (NePair × (Z → Nibble) × (I → Rk)) → ℚ := fun x =>
      (if (Finset.univ.filter fun i : Z => x.2.1 i = x.1.val.1).card = a ∧
          (Finset.univ.filter fun i : Z => x.2.1 i = x.1.val.2).card = b then (1 : ℚ) else 0) *
        covProbZ is0 word M2Z x.1.val.2 x.2.1 (fun i : M2Z => x.2.2 i.val.val)
    have hEeq : E = umean (NePair × (Z → Nibble) × (I → Rk)) (fun x => f x * g x) := by
      rw [umean_prod]; refine umean_congr fun lp => ?_
      rw [umean_prod]; refine umean_congr fun rZ => umean_congr fun wi => ?_
      dsimp only [f, g]
      exact (ind_mul_sq_eq _ _).symm
    have hcs := umean_cauchy_schwarz f g
    rw [← hEeq] at hcs
    -- Bound `umean (f^2)` via `pigeon_k2_bound` on `(Z, M1Z)`
    have hf2 : umean (NePair × (Z → Nibble) × (I → Rk)) (fun x => f x ^ 2) ≤
        (capPigeon z a b (k2Entry is0 z m1c a) : ℚ) / (PUNIT : ℚ) := by
      have hrew : umean (NePair × (Z → Nibble) × (I → Rk)) (fun x => f x ^ 2) =
          umean NePair (fun lp => umean (Z → Nibble) fun rZ => umean (M1Z → Rk) fun wi =>
            (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
              (covProbZ is0 word M1Z lp.val.1 rZ wi) ^ 2) := by
        rw [umean_prod]; refine umean_congr fun lp => ?_
        rw [umean_prod]; refine umean_congr fun rZ => ?_
        let M1I : Finset I := sameOwner p t1
        let heqM : M1Z ≃ M1I :=
          { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            invFun := fun i => ⟨⟨i.val, sameOwner_subset p t1 i.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        let eW : (M1I → Rk) ≃ (M1Z → Rk) := Equiv.arrowCongr heqM.symm (Equiv.refl _)
        rw [← umean_equiv eW, ← umean_restrict_finset M1I (A := Rk)]
        refine umean_congr fun wi => ?_
        dsimp only [f, eW, heqM, Equiv.arrowCongr_apply]
        exact ind_sq_eq _
      rw [hrew]
      simpa only [hz_card, hM1c] using pigeon_k2_bound is0 word hloc M1Z (a := a) (b := b) hz_le hale
    -- Bound `umean (g^2)` via `umean_nePair_swap` + `pigeon_k2_bound` on `(Z, M2Z)`
    have hg2 : umean (NePair × (Z → Nibble) × (I → Rk)) (fun x => g x ^ 2) ≤
        (capPigeon z b a (k2Entry is0 z m2c b) : ℚ) / (PUNIT : ℚ) := by
      have hrew : umean (NePair × (Z → Nibble) × (I → Rk)) (fun x => g x ^ 2) =
          umean NePair (fun lp => umean (Z → Nibble) fun rZ => umean (M2Z → Rk) fun wi =>
            (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = b ∧
                (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = a then (1 : ℚ) else 0) *
              (covProbZ is0 word M2Z lp.val.1 rZ wi) ^ 2) := by
        rw [umean_prod]
        rw [← umean_nePair_swap (fun l1 l2 =>
          umean (Z → Nibble) fun rZ => umean (M2Z → Rk) fun wi =>
            (if (Finset.univ.filter fun i : Z => rZ i = l1).card = b ∧
                (Finset.univ.filter fun i : Z => rZ i = l2).card = a then (1 : ℚ) else 0) *
              (covProbZ is0 word M2Z l1 rZ wi) ^ 2)]
        refine umean_congr fun lp => ?_
        rw [umean_prod]; refine umean_congr fun rZ => ?_
        let M2I : Finset I := sameOwner p t2
        let heqM : M2Z ≃ M2I :=
          { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            invFun := fun i => ⟨⟨i.val, hZ2 ▸ sameOwner_subset p t2 i.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        let eW : (M2I → Rk) ≃ (M2Z → Rk) := Equiv.arrowCongr heqM.symm (Equiv.refl _)
        rw [← umean_equiv eW, ← umean_restrict_finset M2I (A := Rk)]
        refine umean_congr fun wi => ?_
        dsimp only [g, eW, heqM, Equiv.arrowCongr_apply]
        rw [ind_sq_eq]
        exact congrArg (· * _) (if_congr and_comm rfl rfl)
      rw [hrew]
      simpa only [hz_card, hM2c] using pigeon_k2_bound is0 word hloc M2Z (a := b) (b := a) hz_le hble
    have hsq : E ^ 2 ≤ ((capPigeon z a b (k2Entry is0 z m1c a) : ℚ) / (PUNIT : ℚ)) *
        ((capPigeon z b a (k2Entry is0 z m2c b) : ℚ) / (PUNIT : ℚ)) :=
      hcs.trans (mul_le_mul hf2 hg2 (umean_nonneg fun _ => sq_nonneg _) (by positivity))
    exact rat_cs_pair_le hE0 (capPigeon_le_unit (by rwa [← hz_card]) _ _ _)
      (capPigeon_le_unit (by rwa [← hz_card]) _ _ _) hsq
  calc ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), _ * _
      ≤ ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          ((pRnd1 (sqSEntry is0 z m1c a b * sqSEntry is0 z m2c b a) : ℚ) / (PUNIT : ℚ)) *
            ((e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : ℚ) / (PUNIT : ℚ)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_right (hterm a ha b hb) (by positivity)
    _ = _ := by
        push_cast
        simp_rw [div_mul_div_comm, ← Finset.sum_div]

/-- Exact split-leaf (`Vs sne`) off-diagonal (`l₁ ≠ l₂`) bound for `t₁ = t₂` using `kSplit_hit_bound`. -/
private theorem step_sDiff_sameOwner_bound {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (p : I → Owner) (t : Owner) :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let mc := min (sameOwner p t).card MCAP
    let rem := q - z
    umean NePair (fun lp =>
      umean (I → Nibble) fun r =>
        umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t.shift lp.val.1) (t.shift lp.val.2)) ≤
      ((∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          kSplitEntry is0 z mc a b *
            e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
  intro sh hm q z mc rem
  let Z := sameRecent p t
  have hz_card : Fintype.card Z = z := Fintype.card_coe Z
  have hz_le : Fintype.card Z ≤ Q_PAIR := by rw [hz_card]; exact (Finset.card_le_univ Z).trans hq
  have hrem_card : Fintype.card {i : I // i ∉ Z} = rem := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let MZ : Finset Z := Finset.univ.filter fun i : Z => p i.val = t
  have hMZc : MZ.card = (sameOwner p t).card := card_MZ_eq_sameOwner p t
  have hper_lp (lp : NePair) :
      umean (I → Nibble) (fun r =>
        umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t.shift lp.val.1) (t.shift lp.val.2)) ≤
      ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
        (umean (Z → Nibble) fun rZ => umean (MZ → Rk) fun wi =>
          (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
              (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
            (covProbZ is0 word MZ lp.val.1 rZ wi * covProbZ is0 word MZ lp.val.2 rZ wi)) *
          ((e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : ℚ) / (PUNIT : ℚ)) := by
    have hFstep (r : I → Nibble) :
        umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
          (if covGL hm p t lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t.shift lp.val.1) (t.shift lp.val.2)) ≤
        (umean (MZ → Rk) fun wi =>
          covProbZ is0 word MZ lp.val.1 (fun i : Z => r i.val) wi *
          covProbZ is0 word MZ lp.val.2 (fun i : Z => r i.val) wi) *
        ((st.v2 (hitSet r lp.val.1).card (min (Z ∩ hitSet r lp.val.1).card MCAP)
                (hitSet r lp.val.2).card (min (Z ∩ hitSet r lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      simp_rw [umean_mul_right]
      have hF' : F (fun i => (p i).shift (r i)) (t.shift lp.val.1) (t.shift lp.val.2) ≤
          (st.v2 (hitSet r lp.val.1).card (min (Z ∩ hitSet r lp.val.1).card MCAP)
                 (hitSet r lp.val.2).card (min (Z ∩ hitSet r lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ) := by
        have h1 := hF.2.2.2 (fun i => (p i).shift (r i)) (t.shift lp.val.1) (t.shift lp.val.2) lp.property
        simp only [recent_shift, owner_shift] at h1
        rwa [← hst_mcap.2.2] at h1
      have hcov : umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            if covGL hm p t lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) =
          umean (MZ → Rk) (fun wi =>
            covProbZ is0 word MZ lp.val.1 (fun i : Z => r i.val) wi *
            covProbZ is0 word MZ lp.val.2 (fun i : Z => r i.val) wi) := by
        conv_lhs => enter [2, w1]; rw [umean_comm]
        rw [umean_comm]
        let MI : Finset I := sameOwner p t
        let eW : (MI → Rk) ≃ (MZ → Rk) :=
          { toFun := fun f i => f ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            invFun := fun f i => f ⟨⟨i.val, sameOwner_subset p t i.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            left_inv := fun f => funext fun ⟨_, _⟩ => rfl
            right_inv := fun f => funext fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [← umean_equiv eW, ← umean_restrict_finset MI (A := Rk)]
        refine umean_congr fun wi => ?_
        unfold covProbZ; dsimp only [eW]
        rw [← umean_mul_right]
        refine umean_congr fun w1 => ?_
        rw [← umean_mul_left]
        refine umean_congr fun w2 => ?_
        have e1 := covGL_iff_covLocalZR hm word p t lp.val.1 r w1 wi
        have e2 := covGL_iff_covLocalZR hm word p t lp.val.2 r w2 wi
        exact (ind_mul_ind_iff e1.symm e2.symm).symm
      rw [hcov]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
    refine (umean_mono hFstep).trans ?_
    rw [umean_split_finset Z]
    have hIZ (rZ : Z → Nibble) :
        umean ({i : I // i ∉ Z} → Nibble) (fun rIZ =>
          (umean (MZ → Rk) fun wi =>
            covProbZ is0 word MZ lp.val.1 (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) wi *
            covProbZ is0 word MZ lp.val.2 (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) wi) *
          ((st.v2 (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card MCAP)
                  (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card MCAP) : ℚ) /
            (PUNIT : ℚ))) ≤
        (umean (MZ → Rk) fun wi =>
          covProbZ is0 word MZ lp.val.1 rZ wi * covProbZ is0 word MZ lp.val.2 rZ wi) *
        ((e2Step st.v2 rem (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have harg : ∀ (rIZ : {i : I // i ∉ Z} → Nibble),
          (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) = rZ := fun _ => by
        funext ⟨i, hi⟩; simp [hi]
      simp_rw [harg, umean_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
      have hc : ∀ rIZ : {i : I // i ∉ Z} → Nibble,
          (st.v2 (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.1).card MCAP)
                 (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) lp.val.2).card MCAP) : ℚ) /
            (PUNIT : ℚ) =
          (st.v2 ((Finset.univ.filter fun i : Z => rZ i = lp.val.1).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = lp.val.1).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
                 ((Finset.univ.filter fun i : Z => rZ i = lp.val.2).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = lp.val.2).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP) : ℚ) /
            (PUNIT : ℚ) := fun rIZ => by
        have h1 := hit_split_card Z rZ rIZ lp.val.1
        have h2 := hit_split_card Z rZ rIZ lp.val.2
        rw [h1.1, h1.2, h2.1, h2.2]
      rw [umean_congr hc]
      simpa only [hrem_card] using e2Step_sound (R := {i : I // i ∉ Z}) st.v2 lp.property
        (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card
        (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
        (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card
        (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP)
    refine (umean_mono hIZ).trans_eq ?_
    have hpart (rZ : Z → Nibble) :
        (umean (MZ → Rk) fun wi =>
          covProbZ is0 word MZ lp.val.1 rZ wi * covProbZ is0 word MZ lp.val.2 rZ wi) *
        ((e2Step st.v2 rem (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card MCAP)
            (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card
            (min (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) =
        ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          (umean (MZ → Rk) fun wi =>
            (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0) *
            (covProbZ is0 word MZ lp.val.1 rZ wi * covProbZ is0 word MZ lp.val.2 rZ wi)) *
          ((e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have h1 := sum_hit_pair_ind_eq_one lp.property rZ
      rw [hz_card] at h1
      calc _ = 1 * _ := (one_mul _).symm
        _ = (∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
              (if (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                  (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b then (1 : ℚ) else 0)) * _ := by
            rw [h1]
        _ = ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : (Finset.univ.filter fun i : Z => rZ i = lp.val.1).card = a ∧
                           (Finset.univ.filter fun i : Z => rZ i = lp.val.2).card = b
            · rw [if_pos hab, one_mul, hab.1, hab.2]; simp only [one_mul]
            · rw [if_neg hab, zero_mul, umean_mul_left, zero_mul, zero_mul]
    simp_rw [hpart, umean_sum, umean_mul_right]
  refine (umean_mono hper_lp).trans ?_
  simp_rw [umean_sum, umean_mul_right]
  calc ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), _ * _
      ≤ ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          ((kSplitEntry is0 z mc a b : ℚ) / (PUNIT : ℚ)) *
            ((e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : ℚ) / (PUNIT : ℚ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_right ?_ (by positivity)
        have haz : a ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hbz : b ≤ z - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hab : a + b ≤ Fintype.card Z := by rw [hz_card]; omega
        simpa only [hz_card, hMZc] using kSplit_hit_bound is0 word hloc MZ (a := a) (b := b) hz_le hab
    _ = _ := by
        push_cast
        simp_rw [div_mul_div_comm, ← Finset.sum_div]


/-- Step S0 (`t₁ = t₂`): `roundStepF is0 word F p t t ≤ stepVsDef q is0 st z m / PUNIT`. -/
theorem stepVs_round_bound {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (p : I → Owner) (t : Owner) :
    roundStepF is0 word F p t t ≤
      (stepVsDef (Fintype.card I) is0 st (sameRecent p t).card (sameOwner p t).card : ℚ) / (PUNIT : ℚ) := by
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  let q := Fintype.card I
  let Z := sameRecent p t
  let z := Z.card
  let m := (sameOwner p t).card
  let mc := min m MCAP
  let rem := q - z
  have hz_card : Fintype.card Z = z := Fintype.card_coe Z
  have hz_le : Fintype.card Z ≤ Q_PAIR := by rw [hz_card]; exact (Finset.card_le_univ Z).trans hq
  have hrem_card : Fintype.card {i : I // i ∉ Z} = rem := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let MZ : Finset Z := Finset.univ.filter fun i : Z => p i.val = t
  have hMZc : MZ.card = m := card_MZ_eq_sameOwner p t
  have h1 : roundStepF is0 word F p t t ≤ 1 := (roundStepF_bounds is0 word hF.1 p t t).2
  -- Split `(l1, l2)` into `l1 = l2` and `NePair`.
  have hsplit : roundStepF is0 word F p t t =
      (1 / 16 : ℚ) * umean Nibble (fun l =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t.shift l) (t.shift l)) +
      (15 / 16 : ℚ) * umean NePair (fun lp =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t.shift lp.val.1) (t.shift lp.val.2)) :=
    umean_nibble_pair_split _
  -- Bound the `l1 = l2` part by `sSame / PUNIT^2`.
  have hSame : umean Nibble (fun l =>
      umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL hm p t l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t.shift l) (t.shift l)) ≤
      ((∑ j ∈ Finset.range (z + 1), k2Entry is0 z mc j * esStep st.vs rem j (min j MCAP) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
    refine (umean_mono fun l => ?_).trans_eq (umean_const _ _)
    have hFstep (r : I → Nibble) :
        umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
          (if covGL hm p t l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t.shift l) (t.shift l)) ≤
        (umean (MZ → Rk) fun wi => (covProbZ is0 word MZ l (fun i : Z => r i.val) wi) ^ 2) *
        ((st.v2 0 0 0 0 : ℚ) * 0 +
         (st.vs (hitSet r l).card (min (Z ∩ hitSet r l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      simp only [mul_zero, zero_add]
      simp_rw [umean_mul_right]
      have hF' : F (fun i => (p i).shift (r i)) (t.shift l) (t.shift l) ≤
          (st.vs (hitSet r l).card (min (Z ∩ hitSet r l).card MCAP) : ℚ) / (PUNIT : ℚ) := by
        have h := hF.2.1 (fun i => (p i).shift (r i)) (t.shift l)
        simp only [recent_shift, owner_shift] at h
        rwa [← hst_mcap.1] at h
      have hcov : umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            if covGL hm p t l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) =
          umean (MZ → Rk) (fun wi => (covProbZ is0 word MZ l (fun i : Z => r i.val) wi) ^ 2) := by
        conv_lhs => enter [2, w1]; rw [umean_comm]
        rw [umean_comm]
        let MI : Finset I := sameOwner p t
        let eW : (MI → Rk) ≃ (MZ → Rk) :=
          { toFun := fun f i => f ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            invFun := fun f i => f ⟨⟨i.val, sameOwner_subset p t i.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
            left_inv := fun f => funext fun ⟨_, _⟩ => rfl
            right_inv := fun f => funext fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [← umean_equiv eW, ← umean_restrict_finset MI (A := Rk)]
        refine umean_congr fun wi => ?_
        unfold covProbZ; dsimp only [eW]
        rw [umean_sq_eq]
        refine umean_congr fun w1 => umean_congr fun w2 => ?_
        have e1 := covGL_iff_covLocalZR hm word p t l r w1 wi
        have e2 := covGL_iff_covLocalZR hm word p t l r w2 wi
        exact (ind_mul_ind_iff e1.symm e2.symm).symm
      rw [hcov]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun _ => sq_nonneg _)
    refine (umean_mono hFstep).trans ?_
    simp only [mul_zero, zero_add]
    rw [umean_split_finset Z]
    have hIZ (rZ : Z → Nibble) :
        umean ({i : I // i ∉ Z} → Nibble) (fun rIZ =>
          (umean (MZ → Rk) fun wi =>
            (covProbZ is0 word MZ l (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) wi) ^ 2) *
          ((st.vs (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card MCAP) : ℚ) /
            (PUNIT : ℚ))) ≤
        (umean (MZ → Rk) fun wi => (covProbZ is0 word MZ l rZ wi) ^ 2) *
        ((esStep st.vs rem (Finset.univ.filter fun i : Z => rZ i = l).card
            (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have harg : ∀ (rIZ : {i : I // i ∉ Z} → Nibble),
          (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) = rZ := fun _ => by
        funext ⟨i, hi⟩; simp [hi]
      simp_rw [harg, umean_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg fun _ => sq_nonneg _)
      have hc : ∀ rIZ : {i : I // i ∉ Z} → Nibble,
          (st.vs (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card MCAP) : ℚ) /
            (PUNIT : ℚ) =
          (st.vs ((Finset.univ.filter fun i : Z => rZ i = l).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) /
            (PUNIT : ℚ) := fun rIZ => by
        have hs := hit_split_card Z rZ rIZ l
        rw [hs.1, hs.2]
      rw [umean_congr hc]
      simpa only [hrem_card] using esStep_sound (R := {i : I // i ∉ Z}) st.vs l
        (Finset.univ.filter fun i : Z => rZ i = l).card
        (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP)
    refine (umean_mono hIZ).trans ?_
    have hpart (rZ : Z → Nibble) :
        (umean (MZ → Rk) fun wi => (covProbZ is0 word MZ l rZ wi) ^ 2) *
        ((esStep st.vs rem (Finset.univ.filter fun i : Z => rZ i = l).card
            (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) =
        ∑ j ∈ Finset.range (z + 1),
          (umean (MZ → Rk) fun wi =>
            (if (Finset.univ.filter fun i : Z => rZ i = l).card = j then (1 : ℚ) else 0) *
              (covProbZ is0 word MZ l rZ wi) ^ 2) *
          ((esStep st.vs rem j (min j MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have hs := sum_hit_single_ind_eq_one l rZ
      rw [hz_card] at hs
      calc _ = 1 * _ := (one_mul _).symm
        _ = (∑ j ∈ Finset.range (z + 1),
              (if (Finset.univ.filter fun i : Z => rZ i = l).card = j then (1 : ℚ) else 0)) * _ := by rw [hs]
        _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : (Finset.univ.filter fun i : Z => rZ i = l).card = j
            · rw [if_pos hj, one_mul, hj]; simp only [one_mul]
            · rw [if_neg hj, zero_mul, umean_mul_left, zero_mul, zero_mul]
    simp_rw [hpart, umean_sum, umean_mul_right]
    calc ∑ j ∈ Finset.range (z + 1), _ * _
        ≤ ∑ j ∈ Finset.range (z + 1),
            ((k2Entry is0 z mc j : ℚ) / (PUNIT : ℚ)) * ((esStep st.vs rem j (min j MCAP) : ℚ) / (PUNIT : ℚ)) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hjle : j ≤ Fintype.card Z := by rw [hz_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simpa only [hz_card, hMZc] using k2_hit_bound is0 word hloc MZ l hz_le hjle
      _ = _ := by push_cast; simp_rw [div_mul_div_comm, ← Finset.sum_div]
  have hDiff := step_sDiff_sameOwner_bound is0 word hloc st hst_mcap hq hF p t
  unfold stepVsDef; dsimp only
  refine min_one_le_cdiv_16PUNIT h1 ?_
  rw [hsplit]
  have hcomb : (1 / 16 : ℚ) *
      (((∑ j ∈ Finset.range (z + 1), k2Entry is0 z mc j * esStep st.vs rem j (min j MCAP) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ))) +
      (15 / 16 : ℚ) *
      (((∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          kSplitEntry is0 z mc a b *
            e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ))) =
      (((∑ j ∈ Finset.range (z + 1), k2Entry is0 z mc j * esStep st.vs rem j (min j MCAP)) +
        15 * ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          kSplitEntry is0 z mc a b *
            e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : Nat) : ℚ) /
        (16 * (PUNIT : ℚ) * (PUNIT : ℚ)) := by
    push_cast; ring
  rw [← hcomb]
  linarith

/-- Step S1 raw (`t₁ ≠ t₂`, `t₁.recent = t₂.recent`, `is0 = false`, arbitrary `(m1c, m2c)`). -/
private theorem stepV1Raw_round_bound {I : Type} [Fintype I] [DecidableEq I]
    {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW shapeM) (hloc : PairLocal false word) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (p : I → Owner) (t1 t2 : Owner) (hne : t1 ≠ t2) (hrec : t1.recent = t2.recent) :
    roundStepF false word F p t1 t2 ≤
      (stepV1Raw (Fintype.card I) st (sameRecent p t1).card
        (min (sameOwner p t1).card MCAP) (min (sameOwner p t2).card MCAP) : ℚ) / (PUNIT : ℚ) := by
  let q := Fintype.card I
  let Z := sameRecent p t1
  have hZ2 : sameRecent p t2 = Z := by ext i; simp [Z, sameRecent, hrec]
  let z := Z.card
  let m1 := (sameOwner p t1).card
  let m2 := (sameOwner p t2).card
  let m1c := min m1 MCAP
  let m2c := min m2 MCAP
  let rem := q - z
  have hz_card : Fintype.card Z = z := Fintype.card_coe Z
  have hrem_card : Fintype.card {i : I // i ∉ Z} = rem := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let M1Z : Finset Z := Finset.univ.filter fun i : Z => p i.val = t1
  let M2Z : Finset Z := Finset.univ.filter fun i : Z => p i.val = t2
  have hM1c : M1Z.card = m1 := card_MZ_eq_sameOwner p t1
  have hM2c : M2Z.card = m2 := by
    have := card_MZ_eq_sameOwner p t2
    refine (Finset.card_bij (fun i _ => ⟨i.val, hZ2.symm ▸ i.property⟩) ?_ ?_ ?_).trans this
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : sameRecent p t2 → I) h)
    · intro ⟨i, hi⟩ h; exact ⟨⟨i, hZ2 ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩
  have hdisjM : Disjoint M1Z M2Z := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hm12_le_z : m1 + m2 ≤ z := by
    rw [← hM1c, ← hM2c, ← Finset.card_union_of_disjoint hdisjM, ← hz_card]
    exact Finset.card_le_univ _
  have hm12c_le_z : m1c + m2c ≤ z := by omega
  let c := z - m1c - m2c
  have h1 : roundStepF false word F p t1 t2 ≤ 1 := (roundStepF_bounds false word hF.1 p t1 t2).2
  have hsplit : roundStepF false word F p t1 t2 =
      (1 / 16 : ℚ) * umean Nibble (fun l =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
                covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) +
      (15 / 16 : ℚ) * umean NePair (fun lp =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧
                covGL (sh := shapeM) shapeM_m p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) :=
    umean_nibble_pair_split _
  -- Bound the `l1 = l2` part via subset partition `M1' ⊔ M2' ⊔ C' = Z` + fiberwise Cauchy-Schwarz!
  have hSame : umean Nibble (fun l =>
      umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
      ((cdiv (∑ v1 ∈ Finset.range (m1c + 1), ∑ v2 ∈ Finset.range (m2c + 1), ∑ jc ∈ Finset.range (c + 1),
          let j := v1 + v2 + jc
          let sq1 := if m1c = MCAP then PUNIT else sqLocM2 v1 (m1c - v1) ((m2c - v2) + (c - jc))
          let sq2 := if m2c = MCAP then PUNIT else sqLocM2 v2 (m2c - v2) ((m1c - v1) + (c - jc))
          m1c.choose v1 * m2c.choose v2 * c.choose jc * 15 ^ (z - j) *
            pRnd1 (sq1 * sq2) * esStep st.vs rem j (min j MCAP)) (16 ^ z) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
    obtain ⟨M1', hM1'_sub, hM1'_card⟩ := Finset.exists_subset_card_eq (s := M1Z) (n := m1c) (by rw [hM1c]; exact Nat.min_le_left _ _)
    obtain ⟨M2', hM2'_sub, hM2'_card⟩ := Finset.exists_subset_card_eq (s := M2Z) (n := m2c) (by rw [hM2c]; exact Nat.min_le_left _ _)
    have hdisj' : Disjoint M1' M2' := hdisjM.mono hM1'_sub hM2'_sub
    let C' := {i : Z // i ∉ M1' ∧ i ∉ M2'}
    have hM1'c : Fintype.card M1' = m1c := by rw [Fintype.card_coe, hM1'_card]
    have hM2'c : Fintype.card M2' = m2c := by rw [Fintype.card_coe, hM2'_card]
    have hC'c : Fintype.card {i : Z // i ∉ M1' ∧ i ∉ M2'} = c := by
      have heq : {i : Z // i ∉ M1' ∧ i ∉ M2'} ≃ {i : Z // i ∉ M1' ∪ M2'} :=
        { toFun := fun x => ⟨x.val, by simp [x.property.1, x.property.2]⟩
          invFun := fun x => ⟨x.val, by have h := x.property; simp only [Finset.mem_union, not_or] at h; exact h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe (M1' ∪ M2'),
          Finset.card_union_of_disjoint hdisj', hz_card, hM1'_card, hM2'_card]
      omega
    refine (umean_mono fun l => ?_).trans_eq (umean_const _ _)
    have ht_eq : t1.shift l = t2.shift l := Owner.shift_eq.mpr ⟨hrec, rfl⟩
    have hFstep (r : I → Nibble) :
        umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
        (umean (I → Rk) fun wi =>
          covProbZ false word M1Z l (fun i : Z => r i.val) (fun i : M1Z => wi i.val.val) *
          covProbZ false word M2Z l (fun i : Z => r i.val) (fun i : M2Z => wi i.val.val)) *
        ((st.vs (hitSet r l).card (min (Z ∩ hitSet r l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      simp_rw [umean_mul_right]
      have hF' : F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l) ≤
          (st.vs (hitSet r l).card (min (Z ∩ hitSet r l).card MCAP) : ℚ) / (PUNIT : ℚ) := by
        rw [← ht_eq]
        have h := hF.2.1 (fun i => (p i).shift (r i)) (t1.shift l)
        simp only [recent_shift, owner_shift] at h
        rwa [← hst_mcap.1] at h
      have hcov : umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            if covGL (sh := shapeM) shapeM_m p t1 l r (word w1) (fun i => word (wi i)) ∧
               covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) =
          umean (I → Rk) (fun wi =>
            covProbZ false word M1Z l (fun i : Z => r i.val) (fun i : M1Z => wi i.val.val) *
            covProbZ false word M2Z l (fun i : Z => r i.val) (fun i : M2Z => wi i.val.val)) := by
        conv_lhs => enter [2, w1]; rw [umean_comm]
        rw [umean_comm]
        refine umean_congr fun wi => ?_
        unfold covProbZ; dsimp only
        rw [← umean_mul_right]
        refine umean_congr fun w1 => ?_
        rw [← umean_mul_left]
        refine umean_congr fun w2 => ?_
        have e1 := covGL_iff_covLocalZR (sh := shapeM) shapeM_m word p t1 l r w1 wi
        have e2 : covGL (sh := shapeM) shapeM_m p t2 l r (word w2) (fun i => word (wi i)) ↔
            covLocalZ (sh := shapeM) shapeM_m M2Z l (fun i : Z => r i.val) (word w2) (fun i : M2Z => word (wi i.val.val)) := by
          rw [covGL_iff_covLocalZR (sh := shapeM) shapeM_m word p t2 l r w2 wi]
          apply forall_congr'; intro d; apply or_congr
          · constructor
            · rintro ⟨⟨⟨i, hi⟩, hiM⟩, hme⟩
              exact ⟨⟨⟨i, hZ2 ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiM).2⟩⟩, hme⟩
            · rintro ⟨⟨⟨i, hi⟩, hiM⟩, hme⟩
              exact ⟨⟨⟨i, hZ2.symm ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiM).2⟩⟩, hme⟩
          · apply forall_congr'; intro x; apply imp_congr_right; intro _
            constructor
            · rintro ⟨⟨i, hi⟩, hnM, hri⟩
              exact ⟨⟨i, hZ2 ▸ hi⟩, fun hM => hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩), hri⟩
            · rintro ⟨⟨i, hi⟩, hnM, hri⟩
              exact ⟨⟨i, hZ2.symm ▸ hi⟩, fun hM => hnM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩), hri⟩
        exact (ind_mul_ind_iff e1.symm e2.symm).symm
      rw [hcov]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
    refine (umean_mono hFstep).trans ?_
    rw [umean_split_finset Z]
    -- Average over `rIZ` via `esStep_sound`
    have hIZ (rZ : Z → Nibble) :
        umean ({i : I // i ∉ Z} → Nibble) (fun rIZ =>
          (umean (I → Rk) fun wi =>
            covProbZ false word M1Z l (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩)
              (fun i : M1Z => wi i.val.val) *
            covProbZ false word M2Z l (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩)
              (fun i : M2Z => wi i.val.val)) *
          ((st.vs (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card
                  (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card MCAP) : ℚ) /
            (PUNIT : ℚ))) ≤
        (umean (I → Rk) fun wi =>
          covProbZ false word M1Z l rZ (fun i : M1Z => wi i.val.val) *
          covProbZ false word M2Z l rZ (fun i : M2Z => wi i.val.val)) *
        ((esStep st.vs rem (Finset.univ.filter fun i : Z => rZ i = l).card
            (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have harg : ∀ (rIZ : {i : I // i ∉ Z} → Nibble),
          (fun i : Z => if hi : i.val ∈ Z then rZ ⟨i.val, hi⟩ else rIZ ⟨i.val, hi⟩) = rZ := fun _ => by
        funext ⟨i, hi⟩; simp [hi]
      simp_rw [harg, umean_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg fun wi =>
        mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _))
      have hc : ∀ rIZ : {i : I // i ∉ Z} → Nibble,
          (st.vs (hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card
                 (min (Z ∩ hitSet (fun i => if hi : i ∈ Z then rZ ⟨i, hi⟩ else rIZ ⟨i, hi⟩) l).card MCAP) : ℚ) /
            (PUNIT : ℚ) =
          (st.vs ((Finset.univ.filter fun i : Z => rZ i = l).card +
                  (Finset.univ.filter fun i : {i : I // i ∉ Z} => rIZ i = l).card)
                 (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) /
            (PUNIT : ℚ) := fun rIZ => by
        have hs := hit_split_card Z rZ rIZ l
        rw [hs.1, hs.2]
      rw [umean_congr hc]
      simpa only [hrem_card] using esStep_sound (R := {i : I // i ∉ Z}) st.vs l
        (Finset.univ.filter fun i : Z => rZ i = l).card
        (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP)
    refine (umean_mono hIZ).trans ?_
    -- Split `rZ` into `(rM1', rM2', rC')` and apply `umean_hit_fiber16 l` to all 3!
    rw [umean_split3_finset M1' M2' hdisj']
    rw [umean_hit_fiber16 (α := M1') l]
    simp_rw [umean_hit_fiber16 (α := M2') l, umean_sum, umean_mul_left]
    simp_rw [umean_hit_fiber16 (α := {i : Z // i ∉ M1' ∧ i ∉ M2'}) l, umean_sum, umean_mul_left]
    -- Fiber bound for fixed `(H1 ⊆ M1', H2 ⊆ M2', HC ⊆ C')`!
    have hfib (H1 : Finset M1') (H2 : Finset M2') (HC : Finset C') :
        let v1 := H1.card; let v2 := H2.card; let jc := HC.card
        let j := v1 + v2 + jc
        let sq1 := if m1c = MCAP then PUNIT else sqLocM2 v1 (m1c - v1) ((m2c - v2) + (c - jc))
        let sq2 := if m2c = MCAP then PUNIT else sqLocM2 v2 (m2c - v2) ((m1c - v1) + (c - jc))
        umean ({i : M1' // i ∉ H1} → {x : Nibble // x ≠ l}) (fun g1 =>
          umean ({i : M2' // i ∉ H2} → {x : Nibble // x ≠ l}) fun g2 =>
            umean ({i : C' // i ∉ HC} → {x : Nibble // x ≠ l}) fun gC =>
              let rZ := (funSplit3Equiv M1' M2' hdisj').symm
                (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val,
                 fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val,
                 fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val)
              (umean (I → Rk) fun wi =>
                covProbZ false word M1Z l rZ (fun i : M1Z => wi i.val.val) *
                covProbZ false word M2Z l rZ (fun i : M2Z => wi i.val.val)) *
              ((esStep st.vs rem (Finset.univ.filter fun i : Z => rZ i = l).card
                  (min (Finset.univ.filter fun i : Z => rZ i = l).card MCAP) : ℚ) / (PUNIT : ℚ))) ≤
        ((pRnd1 (sq1 * sq2) : ℚ) / (PUNIT : ℚ)) *
          ((esStep st.vs rem j (min j MCAP) : ℚ) / (PUNIT : ℚ)) := by
      intro v1 v2 jc j sq1 sq2
      let O1 := {i : M1' // i ∉ H1}
      let O2 := {i : M2' // i ∉ H2}
      let OC := {i : C' // i ∉ HC}
      let mkR : (O1 → {x : Nibble // x ≠ l}) → (O2 → {x : Nibble // x ≠ l}) →
          (OC → {x : Nibble // x ≠ l}) → (Z → Nibble) := fun g1 g2 gC =>
        (funSplit3Equiv M1' M2' hdisj').symm
          (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val,
           fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val,
           fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val)
      have hcnt (g1 : O1 → {x : Nibble // x ≠ l}) (g2 : O2 → {x : Nibble // x ≠ l})
          (gC : OC → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : Z => mkR g1 g2 gC i = l).card = j := by
        have h3 := (hit_split3_card M1' M2' hdisj'
          (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val)
          (fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val)
          (fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val) l).2.2
        have hH1 : (Finset.univ.filter fun i : M1' => (if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val) = l) = H1 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ H1
          · simp [h]
          · simp [h, (g1 ⟨i, h⟩).property]
        have hH2 : (Finset.univ.filter fun i : M2' => (if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val) = l) = H2 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ H2
          · simp [h]
          · simp [h, (g2 ⟨i, h⟩).property]
        have hHC : (Finset.univ.filter fun i : C' => (if h : i ∈ HC then l else (gC ⟨i, h⟩).val) = l) = HC := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ HC
          · simp [h]
          · simp [h, (gC ⟨i, h⟩).property]
        change (hitSet (mkR g1 g2 gC) l).card = j
        rw [h3, hH1, hH2, hHC]
      dsimp only [mkR] at hcnt
      simp_rw [hcnt, umean_mul_right]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      -- Apply Cauchy-Schwarz over `(O1 → _) × (O2 → _) × (OC → _) × (I → Rk)`!
      let Ω := (O1 → {x : Nibble // x ≠ l}) × (O2 → {x : Nibble // x ≠ l}) ×
               (OC → {x : Nibble // x ≠ l}) × (I → Rk)
      let f1 : Ω → ℚ := fun x => covProbZ false word M1Z l (mkR x.1 x.2.1 x.2.2.1) (fun i : M1Z => x.2.2.2 i.val.val)
      let f2 : Ω → ℚ := fun x => covProbZ false word M2Z l (mkR x.1 x.2.1 x.2.2.1) (fun i : M2Z => x.2.2.2 i.val.val)
      have hrewE : umean (O1 → {x : Nibble // x ≠ l}) (fun g1 =>
            umean (O2 → {x : Nibble // x ≠ l}) fun g2 =>
              umean (OC → {x : Nibble // x ≠ l}) fun gC =>
                umean (I → Rk) fun wi =>
                  covProbZ false word M1Z l (mkR g1 g2 gC) (fun i : M1Z => wi i.val.val) *
                  covProbZ false word M2Z l (mkR g1 g2 gC) (fun i : M2Z => wi i.val.val)) =
          umean Ω (fun x => f1 x * f2 x) := by
        rw [umean_prod]; refine umean_congr fun g1 => ?_
        rw [umean_prod]; refine umean_congr fun g2 => ?_
        rw [umean_prod]
      rw [hrewE]
      have hE0 : 0 ≤ umean Ω (fun x => f1 x * f2 x) :=
        umean_nonneg fun x => mul_nonneg (covProbZ_nonneg _ _ _ _ _ _) (covProbZ_nonneg _ _ _ _ _ _)
      have hcs := umean_cauchy_schwarz f1 f2
      let A1 : Nat := if m1c = MCAP then PUNIT else loc2GL256 false v1 (m1c - v1) ((m2c - v2) + (c - jc))
      let A2 : Nat := if m2c = MCAP then PUNIT else loc2GL256 false v2 (m2c - v2) ((m1c - v1) + (c - jc))
      have hA1_le : A1 ≤ PUNIT := by
        dsimp only [A1]; split_ifs; exact le_rfl; exact loc2GL256_le_unit false _ _ _
      have hA2_le : A2 ≤ PUNIT := by
        dsimp only [A2]; split_ifs; exact le_rfl; exact loc2GL256_le_unit false _ _ _
      have hsq1_eq : min PUNIT (ceilSqrt512 (A1 * PUNIT)) = sq1 := by
        dsimp only [A1, sq1]; split_ifs
        · exact min_unit_ceilSqrt512_unit
        · rfl
      have hsq2_eq : min PUNIT (ceilSqrt512 (A2 * PUNIT)) = sq2 := by
        dsimp only [A2, sq2]; split_ifs
        · exact min_unit_ceilSqrt512_unit
        · rfl
      -- Bound `umean (f1^2) ≤ A1 / PUNIT`
      have hf1_le : umean Ω (fun x => f1 x ^ 2) ≤ (A1 : ℚ) / (PUNIT : ℚ) := by
        by_cases hcap : m1c = MCAP
        · simp only [A1, if_pos hcap, div_self pUnit_pos_q.ne']
          have hne_ne : Nonempty {x : Nibble // x ≠ l} :=
            ⟨⟨⟨if l.val = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h => by
              have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩⟩
          calc umean Ω (fun x => f1 x ^ 2) ≤ umean Ω (fun _ => (1 : ℚ)) :=
                umean_mono fun x => by
                  have h0 := covProbZ_nonneg false word M1Z l (mkR x.1 x.2.1 x.2.2.1) (fun i : M1Z => x.2.2.2 i.val.val)
                  have h1' := covProbZ_le_one false word M1Z l (mkR x.1 x.2.1 x.2.2.1) (fun i : M1Z => x.2.2.2 i.val.val)
                  dsimp only [f1]; nlinarith
            _ = 1 := umean_const _ _
        · simp only [A1, if_neg hcap]
          have hm1_eq : M1' = M1Z :=
            Finset.eq_of_subset_of_card_le hM1'_sub (by
              have hlt : m1 < MCAP := by omega
              rw [hM1c, hM1'_card]; dsimp only [m1c]; rw [Nat.min_eq_left (by omega)])
          -- Reindex `Ω` into the `guardless_local2_umean256` space `(H1, O1, O2 ⊕ OC)`!
          let U1 := O2 ⊕ OC
          have hH1c : Fintype.card H1 = v1 := Fintype.card_coe H1
          have hO1c : Fintype.card O1 = m1c - v1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe H1, hM1'c]
          have hU1c : Fintype.card U1 = (m2c - v2) + (c - jc) := by
            rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
                Fintype.card_coe H2, Fintype.card_coe HC, hM2'c, hC'c]
          let M1I : Finset I := sameOwner p t1
          let heqM1 : M1' ≃ M1I :=
            { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (hM1'_sub i.property)).2⟩⟩
              invFun := fun i => ⟨⟨i.val, sameOwner_subset p t1 i.property⟩, by
                rw [hm1_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          let eO : (O1 → {x : Nibble // x ≠ l}) × (O1 → Rk) ≃
              (O1 → {x : Nibble // x ≠ l} × Rk) :=
            (funProdEquiv O1 {x : Nibble // x ≠ l} (Rk)).symm
          let eU : (O2 → {x : Nibble // x ≠ l}) × (OC → {x : Nibble // x ≠ l}) ≃
              (U1 → {x : Nibble // x ≠ l}) :=
            (Equiv.sumArrowEquivProdArrow O2 OC {x : Nibble // x ≠ l}).symm
          let eAll : ((O1 → {x : Nibble // x ≠ l}) × (O2 → {x : Nibble // x ≠ l}) ×
                (OC → {x : Nibble // x ≠ l}) × (H1 → Rk) × (O1 → Rk) ×
                Rk × Rk) ≃
              ((Rk × Rk) ×
                (((H1 → Rk) × (O1 → {x : Nibble // x ≠ l} × Rk)) ×
                  (U1 → {x : Nibble // x ≠ l}))) :=
            { toFun := fun ⟨g1, g2, gC, wH, wO, w1, w2⟩ => ((w1, w2), ((wH, eO (g1, wO)), eU (g2, gC)))
              invFun := fun ⟨(w1, w2), ((wH, go), gU)⟩ =>
                ((eO.symm go).1, (eU.symm gU).1, (eU.symm gU).2, wH, (eO.symm go).2, w1, w2)
              left_inv := fun ⟨g1, g2, gC, wH, wO, w1, w2⟩ => by rfl
              right_inv := fun ⟨(w1, w2), ((wH, go), gU)⟩ => by
                dsimp only [eO, eU]
                refine Prod.ext rfl (Prod.ext (Prod.ext rfl rfl) ?_)
                funext u; cases u <;> rfl }
          have hreord : umean Ω (fun x => f1 x ^ 2) =
              umean ((Rk × Rk) ×
                (((H1 → Rk) × (O1 → {x : Nibble // x ≠ l} × Rk)) ×
                  (U1 → {x : Nibble // x ≠ l}))) (fun q =>
                if (∀ d : Fin 4, (∃ h : H1, hitMeetsGL shapeM_m (word q.1.1) (word (q.2.1.1 h)) d) ∨
                      (∃ o : O1, otherMeetsGL shapeM_m l (word q.1.1) ((q.2.1.2 o).1, word (q.2.1.2 o).2) d) ∨
                      crossCoversBlock l q.2.2 d) ∧
                   (∀ d : Fin 4, (∃ h : H1, hitMeetsGL shapeM_m (word q.1.2) (word (q.2.1.1 h)) d) ∨
                      (∃ o : O1, otherMeetsGL shapeM_m l (word q.1.2) ((q.2.1.2 o).1, word (q.2.1.2 o).2) d) ∨
                      crossCoversBlock l q.2.2 d)
                then (1 : ℚ) else 0) := by
            rw [← umean_equiv eAll]
            rw [umean_prod, umean_prod]; refine umean_congr fun g1 => ?_
            rw [umean_prod, umean_prod]; refine umean_congr fun g2 => ?_
            rw [umean_prod, umean_prod]; refine umean_congr fun gC => ?_
            let eW : (M1I → Rk) ≃ (M1' → Rk) := Equiv.arrowCongr heqM1.symm (Equiv.refl _)
            have hstepW : umean (I → Rk) (fun wi => f1 (g1, g2, gC, wi) ^ 2) =
                umean (M1' → Rk) (fun wi =>
                  (covProbZ false word M1' l (mkR g1 g2 gC) wi) ^ 2) := by
              rw [← umean_equiv eW, ← umean_restrict_finset M1I (A := Rk)]
              refine umean_congr fun wi => ?_
              dsimp only [f1, eW, heqM1, Equiv.arrowCongr_apply]
              congr 1; unfold covProbZ; dsimp only
              refine umean_congr fun w => if_congr ?_ rfl rfl
              subst hm1_eq; rfl
            rw [hstepW, umean_split_finset H1 (A := Rk)]
            simp_rw [covProbZ, umean_sq_eq, umean_prod]
            refine umean_congr fun wH => umean_congr fun wO => umean_congr fun w1 => umean_congr fun w2 => ?_
            have hiff (w : Rk) :
                covLocalZ (sh := shapeM) shapeM_m M1' l (mkR g1 g2 gC) (word w)
                  (fun i => word (if h : i ∈ H1 then wH ⟨i, h⟩ else wO ⟨i, h⟩)) ↔
                ∀ d : Fin 4, (∃ h : H1, hitMeetsGL shapeM_m (word w) (word (wH h)) d) ∨
                  (∃ o : O1, otherMeetsGL shapeM_m l (word w) (g1 o, word (wO o)) d) ∨
                  crossCoversBlock l (eU (g2, gC)) d := by
              apply forall_congr'; intro d; constructor
              · rintro (⟨i, hi⟩ | hcr)
                · by_cases hH : i ∈ H1
                  · left; refine ⟨⟨i, hH⟩, ?_⟩
                    simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, hH, ↓reduceDIte, priorMeetsGL] at hi
                    rcases hi with hbad | ⟨_, hle⟩
                    · exact absurd rfl (ne_of_inSibBlock d l l hbad)
                    · exact hle
                  · right; left; refine ⟨⟨i, hH⟩, ?_⟩
                    simpa only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, hH, ↓reduceDIte, otherMeetsGL] using hi
                · right; right; intro x hx
                  obtain ⟨i, hn1, hri⟩ := hcr x hx
                  by_cases h2 : i ∈ M2'
                  · simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, h2, ↓reduceDIte] at hri
                    by_cases hH2 : (⟨i, h2⟩ : M2') ∈ H2
                    · simp only [hH2, ↓reduceDIte] at hri
                      exact absurd hri.symm (ne_of_inSibBlock d l x hx)
                    · simp only [hH2, ↓reduceDIte] at hri
                      exact ⟨Sum.inl ⟨⟨i, h2⟩, hH2⟩, hri⟩
                  · simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, h2, ↓reduceDIte] at hri
                    by_cases hHC : (⟨i, ⟨hn1, h2⟩⟩ : C') ∈ HC
                    · simp only [hHC, ↓reduceDIte] at hri
                      exact absurd hri.symm (ne_of_inSibBlock d l x hx)
                    · simp only [hHC, ↓reduceDIte] at hri
                      exact ⟨Sum.inr ⟨⟨i, ⟨hn1, h2⟩⟩, hHC⟩, hri⟩
              · rintro (⟨⟨i, hH⟩, hh⟩ | ⟨⟨i, hH⟩, ho⟩ | hcr)
                · left; refine ⟨i, ?_⟩
                  simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, hH, ↓reduceDIte, priorMeetsGL]
                  exact Or.inr ⟨rfl, hh⟩
                · left; refine ⟨i, ?_⟩
                  unfold otherMeetsGL at ho
                  simpa only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, i.property, hH, ↓reduceDIte] using ho
                · right; intro x hx
                  obtain ⟨u, hi⟩ := hcr x hx
                  rcases u with ⟨⟨i, h2⟩, hH2⟩ | ⟨⟨i, ⟨hn1, h2⟩⟩, hHC⟩
                  · have hn1 : i ∉ M1' := Finset.disjoint_right.mp hdisj' h2
                    exact ⟨i, hn1, by simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, h2, hH2, ↓reduceDIte]; exact hi⟩
                  · exact ⟨i, hn1, by simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, h2, hHC, ↓reduceDIte]; exact hi⟩
            exact ind_mul_ind_iff (hiff w1) (hiff w2)
          rw [hreord]
          have hloc := guardless_local2_umean256 false word hloc l H1 O1 U1
          rw [hH1c, hO1c, hU1c] at hloc
          exact (umean_fintype_congr _ _ _).trans_le hloc
      -- Bound `umean (f2^2) ≤ A2 / PUNIT` (symmetric!)
      have hf2_le : umean Ω (fun x => f2 x ^ 2) ≤ (A2 : ℚ) / (PUNIT : ℚ) := by
        by_cases hcap : m2c = MCAP
        · simp only [A2, if_pos hcap, div_self pUnit_pos_q.ne']
          have hne_ne : Nonempty {x : Nibble // x ≠ l} :=
            ⟨⟨⟨if l.val = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h => by
              have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩⟩
          calc umean Ω (fun x => f2 x ^ 2) ≤ umean Ω (fun _ => (1 : ℚ)) :=
                umean_mono fun x => by
                  have h0 := covProbZ_nonneg false word M2Z l (mkR x.1 x.2.1 x.2.2.1) (fun i : M2Z => x.2.2.2 i.val.val)
                  have h1' := covProbZ_le_one false word M2Z l (mkR x.1 x.2.1 x.2.2.1) (fun i : M2Z => x.2.2.2 i.val.val)
                  dsimp only [f2]; nlinarith
            _ = 1 := umean_const _ _
        · simp only [A2, if_neg hcap]
          have hm2_eq : M2' = M2Z :=
            Finset.eq_of_subset_of_card_le hM2'_sub (by
              have hlt : m2 < MCAP := by omega
              rw [hM2c, hM2'_card]; dsimp only [m2c]; rw [Nat.min_eq_left (by omega)])
          let U2 := O1 ⊕ OC
          have hH2c : Fintype.card H2 = v2 := Fintype.card_coe H2
          have hO2c : Fintype.card O2 = m2c - v2 := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe H2, hM2'c]
          have hU2c : Fintype.card U2 = (m1c - v1) + (c - jc) := by
            rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
                Fintype.card_coe H1, Fintype.card_coe HC, hM1'c, hC'c]
          let M2I : Finset I := sameOwner p t2
          let heqM2 : M2' ≃ M2I :=
            { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (hM2'_sub i.property)).2⟩⟩
              invFun := fun i => ⟨⟨i.val, hZ2 ▸ sameOwner_subset p t2 i.property⟩, by
                rw [hm2_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.property).2⟩⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          let eO : (O2 → {x : Nibble // x ≠ l}) × (O2 → Rk) ≃
              (O2 → {x : Nibble // x ≠ l} × Rk) :=
            (funProdEquiv O2 {x : Nibble // x ≠ l} (Rk)).symm
          let eU : (O1 → {x : Nibble // x ≠ l}) × (OC → {x : Nibble // x ≠ l}) ≃
              (U2 → {x : Nibble // x ≠ l}) :=
            (Equiv.sumArrowEquivProdArrow O1 OC {x : Nibble // x ≠ l}).symm
          let eAll : ((O1 → {x : Nibble // x ≠ l}) × (O2 → {x : Nibble // x ≠ l}) ×
                (OC → {x : Nibble // x ≠ l}) × (H2 → Rk) × (O2 → Rk) ×
                Rk × Rk) ≃
              ((Rk × Rk) ×
                (((H2 → Rk) × (O2 → {x : Nibble // x ≠ l} × Rk)) ×
                  (U2 → {x : Nibble // x ≠ l}))) :=
            { toFun := fun ⟨g1, g2, gC, wH, wO, w1, w2⟩ => ((w1, w2), ((wH, eO (g2, wO)), eU (g1, gC)))
              invFun := fun ⟨(w1, w2), ((wH, go), gU)⟩ =>
                ((eU.symm gU).1, (eO.symm go).1, (eU.symm gU).2, wH, (eO.symm go).2, w1, w2)
              left_inv := fun ⟨g1, g2, gC, wH, wO, w1, w2⟩ => by rfl
              right_inv := fun ⟨(w1, w2), ((wH, go), gU)⟩ => by
                dsimp only [eO, eU]
                refine Prod.ext rfl (Prod.ext (Prod.ext rfl rfl) ?_)
                funext u; cases u <;> rfl }
          have hreord : umean Ω (fun x => f2 x ^ 2) =
              umean ((Rk × Rk) ×
                (((H2 → Rk) × (O2 → {x : Nibble // x ≠ l} × Rk)) ×
                  (U2 → {x : Nibble // x ≠ l}))) (fun q =>
                if (∀ d : Fin 4, (∃ h : H2, hitMeetsGL shapeM_m (word q.1.1) (word (q.2.1.1 h)) d) ∨
                      (∃ o : O2, otherMeetsGL shapeM_m l (word q.1.1) ((q.2.1.2 o).1, word (q.2.1.2 o).2) d) ∨
                      crossCoversBlock l q.2.2 d) ∧
                   (∀ d : Fin 4, (∃ h : H2, hitMeetsGL shapeM_m (word q.1.2) (word (q.2.1.1 h)) d) ∨
                      (∃ o : O2, otherMeetsGL shapeM_m l (word q.1.2) ((q.2.1.2 o).1, word (q.2.1.2 o).2) d) ∨
                      crossCoversBlock l q.2.2 d)
                then (1 : ℚ) else 0) := by
            rw [← umean_equiv eAll]
            rw [umean_prod, umean_prod]; refine umean_congr fun g1 => ?_
            rw [umean_prod, umean_prod]; refine umean_congr fun g2 => ?_
            rw [umean_prod, umean_prod]; refine umean_congr fun gC => ?_
            let eW : (M2I → Rk) ≃ (M2' → Rk) := Equiv.arrowCongr heqM2.symm (Equiv.refl _)
            have hstepW : umean (I → Rk) (fun wi => f2 (g1, g2, gC, wi) ^ 2) =
                umean (M2' → Rk) (fun wi =>
                  (covProbZ false word M2' l (mkR g1 g2 gC) wi) ^ 2) := by
              rw [← umean_equiv eW, ← umean_restrict_finset M2I (A := Rk)]
              refine umean_congr fun wi => ?_
              dsimp only [f2, eW, heqM2, Equiv.arrowCongr_apply]
              congr 1; unfold covProbZ; dsimp only
              refine umean_congr fun w => if_congr ?_ rfl rfl
              subst hm2_eq; rfl
            rw [hstepW, umean_split_finset H2 (A := Rk)]
            simp_rw [covProbZ, umean_sq_eq, umean_prod]
            refine umean_congr fun wH => umean_congr fun wO => umean_congr fun w1 => umean_congr fun w2 => ?_
            have hiff (w : Rk) :
                covLocalZ (sh := shapeM) shapeM_m M2' l (mkR g1 g2 gC) (word w)
                  (fun i => word (if h : i ∈ H2 then wH ⟨i, h⟩ else wO ⟨i, h⟩)) ↔
                ∀ d : Fin 4, (∃ h : H2, hitMeetsGL shapeM_m (word w) (word (wH h)) d) ∨
                  (∃ o : O2, otherMeetsGL shapeM_m l (word w) (g2 o, word (wO o)) d) ∨
                  crossCoversBlock l (eU (g1, gC)) d := by
              apply forall_congr'; intro d; constructor
              · rintro (⟨i, hi⟩ | hcr)
                · have hn1 : i.val ∉ M1' := Finset.disjoint_right.mp hdisj' i.property
                  by_cases hH : i ∈ H2
                  · left; refine ⟨⟨i, hH⟩, ?_⟩
                    simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, i.property, hH, ↓reduceDIte, priorMeetsGL] at hi
                    rcases hi with hbad | ⟨_, hle⟩
                    · exact absurd rfl (ne_of_inSibBlock d l l hbad)
                    · exact hle
                  · right; left; refine ⟨⟨i, hH⟩, ?_⟩
                    simpa only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, i.property, hH, ↓reduceDIte, otherMeetsGL] using hi
                · right; right; intro x hx
                  obtain ⟨i, hn2, hri⟩ := hcr x hx
                  by_cases h1 : i ∈ M1'
                  · simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, h1, ↓reduceDIte] at hri
                    by_cases hH1 : (⟨i, h1⟩ : M1') ∈ H1
                    · simp only [hH1, ↓reduceDIte] at hri
                      exact absurd hri.symm (ne_of_inSibBlock d l x hx)
                    · simp only [hH1, ↓reduceDIte] at hri
                      exact ⟨Sum.inl ⟨⟨i, h1⟩, hH1⟩, hri⟩
                  · simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, h1, hn2, ↓reduceDIte] at hri
                    by_cases hHC : (⟨i, ⟨h1, hn2⟩⟩ : C') ∈ HC
                    · simp only [hHC, ↓reduceDIte] at hri
                      exact absurd hri.symm (ne_of_inSibBlock d l x hx)
                    · simp only [hHC, ↓reduceDIte] at hri
                      exact ⟨Sum.inr ⟨⟨i, ⟨h1, hn2⟩⟩, hHC⟩, hri⟩
              · rintro (⟨⟨i, hH⟩, hh⟩ | ⟨⟨i, hH⟩, ho⟩ | hcr)
                · have hn1 : i.val ∉ M1' := Finset.disjoint_right.mp hdisj' i.property
                  left; refine ⟨i, ?_⟩
                  simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, i.property, hH, ↓reduceDIte, priorMeetsGL]
                  exact Or.inr ⟨rfl, hh⟩
                · have hn1 : i.val ∉ M1' := Finset.disjoint_right.mp hdisj' i.property
                  left; refine ⟨i, ?_⟩
                  unfold otherMeetsGL at ho
                  simpa only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, i.property, hH, ↓reduceDIte] using ho
                · right; intro x hx
                  obtain ⟨u, hi⟩ := hcr x hx
                  rcases u with ⟨⟨i, h1⟩, hH1⟩ | ⟨⟨i, ⟨hn1, hn2⟩⟩, hHC⟩
                  · have hn2 : i ∉ M2' := Finset.disjoint_left.mp hdisj' h1
                    exact ⟨i, hn2, by simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, h1, hH1, ↓reduceDIte]; exact hi⟩
                  · exact ⟨i, hn2, by simp only [mkR, funSplit3Equiv, Equiv.coe_fn_symm_mk, hn1, hn2, hHC, ↓reduceDIte]; exact hi⟩
            exact ind_mul_ind_iff (hiff w1) (hiff w2)
          rw [hreord]
          have hloc := guardless_local2_umean256 false word hloc l H2 O2 U2
          rw [hH2c, hO2c, hU2c] at hloc
          exact (umean_fintype_congr _ _ _).trans_le hloc
      have hsq := hcs.trans (mul_le_mul hf1_le hf2_le (umean_nonneg fun _ => sq_nonneg _) (by positivity))
      simpa only [hsq1_eq, hsq2_eq] using rat_cs_pair_le hE0 hA1_le hA2_le hsq
    -- Sum `hfib` over `(H1, H2, HC)` by cardinalities `(v1, v2, jc)`!
    let G (v1 v2 jc : Nat) : ℚ :=
      let j := v1 + v2 + jc
      let sq1 := if m1c = MCAP then PUNIT else sqLocM2 v1 (m1c - v1) ((m2c - v2) + (c - jc))
      let sq2 := if m2c = MCAP then PUNIT else sqLocM2 v2 (m2c - v2) ((m1c - v1) + (c - jc))
      ((pRnd1 (sq1 * sq2) : ℚ) / (PUNIT : ℚ)) * ((esStep st.vs rem j (min j MCAP) : ℚ) / (PUNIT : ℚ))
    calc _ ≤ ∑ H1 ∈ (Finset.univ : Finset M1').powerset,
            ((15 : ℚ) ^ (Fintype.card M1' - H1.card) / (16 : ℚ) ^ Fintype.card M1') *
            ∑ H2 ∈ (Finset.univ : Finset M2').powerset,
              ((15 : ℚ) ^ (Fintype.card M2' - H2.card) / (16 : ℚ) ^ Fintype.card M2') *
              ∑ HC ∈ (Finset.univ : Finset C').powerset,
                ((15 : ℚ) ^ (Fintype.card C' - HC.card) / (16 : ℚ) ^ Fintype.card C') *
                G H1.card H2.card HC.card := by
          refine Finset.sum_le_sum fun H1 _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun H2 _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun HC _ => mul_le_mul_of_nonneg_left (hfib H1 H2 HC) (by positivity))
              (by positivity)) (by positivity)
      _ = ∑ v1 ∈ Finset.range (m1c + 1), ∑ v2 ∈ Finset.range (m2c + 1), ∑ jc ∈ Finset.range (c + 1),
            (binom16Q m1c v1 * binom16Q m2c v2 * binom16Q c jc) * G v1 v2 jc := by
          have hfold {α : Type} [Fintype α] [DecidableEq α] {n : Nat} (hn : Fintype.card α = n) (h : Nat → ℚ) :
              ∑ S ∈ (Finset.univ : Finset α).powerset,
                ((15 : ℚ) ^ (Fintype.card α - S.card) / (16 : ℚ) ^ Fintype.card α) * h S.card =
              ∑ k ∈ Finset.range (n + 1), binom16Q n k * h k := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
              (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))), hn]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.powersetCard_eq_filter]
            have hc : ∑ S ∈ (Finset.univ : Finset α).powersetCard k,
                ((15 : ℚ) ^ (n - S.card) / (16 : ℚ) ^ n) * h S.card =
                ((Finset.univ : Finset α).powersetCard k).card •
                  (((15 : ℚ) ^ (n - k) / (16 : ℚ) ^ n) * h k) := by
              rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]), Finset.sum_const]
            rw [hc, Finset.card_powersetCard, Finset.card_univ, hn, nsmul_eq_mul, binom16Q]
            push_cast; ring
          dsimp only [C']
          have h1_fold (H1 : Finset M1') (H2 : Finset M2') := hfold hC'c (G H1.card H2.card)
          have h2_fold (H1 : Finset M1') :=
            hfold hM2'c (fun v2 => ∑ jc ∈ Finset.range (c + 1), binom16Q c jc * G H1.card v2 jc)
          simp_rw [h1_fold, h2_fold]
          rw [hfold hM1'c (fun v1 => ∑ v2 ∈ Finset.range (m2c + 1), binom16Q m2c v2 *
            ∑ jc ∈ Finset.range (c + 1), binom16Q c jc * G v1 v2 jc)]
          refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v2 _ => ?_
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun jc _ => by ring
      _ ≤ _ := by
          have hterm (v1 : Nat) (hv1 : v1 ∈ Finset.range (m1c + 1))
              (v2 : Nat) (hv2 : v2 ∈ Finset.range (m2c + 1))
              (jc : Nat) (hjc : jc ∈ Finset.range (c + 1)) :
              (binom16Q m1c v1 * binom16Q m2c v2 * binom16Q c jc) * G v1 v2 jc =
              (((let j := v1 + v2 + jc
                 let sq1 := if m1c = MCAP then PUNIT else sqLocM2 v1 (m1c - v1) ((m2c - v2) + (c - jc))
                 let sq2 := if m2c = MCAP then PUNIT else sqLocM2 v2 (m2c - v2) ((m1c - v1) + (c - jc))
                 m1c.choose v1 * m2c.choose v2 * c.choose jc * 15 ^ (z - j) *
                   pRnd1 (sq1 * sq2) * esStep st.vs rem j (min j MCAP)) : Nat) : ℚ) /
                (((16 ^ z : Nat) : ℚ) * ((PUNIT : ℚ) * (PUNIT : ℚ))) := by
            have hv1' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
            have hv2' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv2)
            have hjc' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjc)
            have hsumz : m1c + m2c + c = z := by omega
            have h15 : (m1c - v1) + (m2c - v2) + (c - jc) = z - (v1 + v2 + jc) := by omega
            have h16 : (16 : ℚ) ^ m1c * (16 : ℚ) ^ m2c * (16 : ℚ) ^ c = (16 : ℚ) ^ z := by
              rw [← pow_add, ← pow_add, hsumz]
            dsimp only [G, binom16Q]
            push_cast
            rw [div_mul_div_comm, div_mul_div_comm, h16, div_mul_div_comm, div_mul_div_comm]
            congr 1
            rw [← h15, pow_add, pow_add]; ring
          rw [Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun v2 hv2 =>
            Finset.sum_congr rfl fun jc hjc => hterm v1 hv1 v2 hv2 jc hjc]
          simp_rw [← Finset.sum_div, ← Nat.cast_sum]
          rw [← div_div]
          exact div_le_div_of_nonneg_right (cdiv_le_rat _ (16 ^ z) (by positivity)) (by positivity)
  have hDiff : umean NePair (fun lp =>
      umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
      ((∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          pRnd1 (sqSEntry false z m1c a b * sqSEntry false z m2c b a) *
            e2Step st.v2 rem a (min a MCAP) b (min b MCAP) : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) :=
    step_sDiff_sameRecent_bound false word hloc st hst_mcap hq hF p t1 t2 hrec
  unfold stepV1Raw; rw [if_pos hm12c_le_z]; dsimp only
  refine min_one_le_cdiv_16PUNIT h1 ?_
  rw [hsplit]
  set sSame := cdiv (∑ v1 ∈ Finset.range (m1c + 1), ∑ v2 ∈ Finset.range (m2c + 1), ∑ jc ∈ Finset.range (c + 1),
    let j := v1 + v2 + jc
    let sq1 := if m1c = MCAP then PUNIT else sqLocM2 v1 (m1c - v1) ((m2c - v2) + (c - jc))
    let sq2 := if m2c = MCAP then PUNIT else sqLocM2 v2 (m2c - v2) ((m1c - v1) + (c - jc))
    m1c.choose v1 * m2c.choose v2 * c.choose jc * 15 ^ (z - j) *
      pRnd1 (sq1 * sq2) * esStep st.vs rem j (min j MCAP)) (16 ^ z)
  set sDiff := ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
    pRnd1 (sqSEntry false z m1c a b * sqSEntry false z m2c b a) *
      e2Step st.v2 rem a (min a MCAP) b (min b MCAP)
  have hcomb : (1 / 16 : ℚ) * ((sSame : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) +
      (15 / 16 : ℚ) * ((sDiff : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) =
      ((sSame + 15 * sDiff : Nat) : ℚ) / (16 * (PUNIT : ℚ) * (PUNIT : ℚ)) := by
    push_cast; ring
  rw [← hcomb]
  linarith

/-- Step S1 (`t₁ ≠ t₂`, `t₁.recent = t₂.recent`, `is0 = false`): `stepV1Def` bound. -/
theorem stepV1_round_bound {I : Type} [Fintype I] [DecidableEq I]
    {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW shapeM) (hloc : PairLocal false word) (st : PairState)
    (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (hF_symm : ∀ p t1 t2, F p t1 t2 = F p t2 t1)
    (p : I → Owner) (t1 t2 : Owner) (hne : t1 ≠ t2) (hrec : t1.recent = t2.recent) :
    roundStepF false word F p t1 t2 ≤
      (stepV1Def (Fintype.card I) st (sameRecent p t1).card
        (sameOwner p t1).card (sameOwner p t2).card : ℚ) / (PUNIT : ℚ) := by
  unfold stepV1Def; dsimp only
  by_cases hle : min (sameOwner p t1).card MCAP ≤ min (sameOwner p t2).card MCAP
  · rw [if_pos hle]
    exact stepV1Raw_round_bound word hloc st hst_mcap hq hF p t1 t2 hne hrec
  · rw [if_neg hle, roundStepF_symm false word hF_symm p t1 t2]
    have hZeq : sameRecent p t2 = sameRecent p t1 := by ext i; simp [sameRecent, hrec]
    rw [← hZeq]
    exact stepV1Raw_round_bound word hloc st hst_mcap hq hF p t2 t1 hne.symm hrec.symm

/-- Step S2 raw (`t₁.recent ≠ t₂.recent`, both `is0 = true` and `is0 = false`). -/
private theorem stepV2Raw_round_bound {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (st : PairState)
    (hst_unit : st.leUnit) (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (p : I → Owner) (t1 t2 : Owner) (hrec : t1.recent ≠ t2.recent) :
    roundStepF is0 word F p t1 t2 ≤
      (stepV2Raw (Fintype.card I) is0 st (sameRecent p t1).card (min (sameOwner p t1).card MCAP)
        (sameRecent p t2).card (min (sameOwner p t2).card MCAP) : ℚ) / (PUNIT : ℚ) := by
  let sh := if is0 then shape0 else shapeM
  let hm : sh.m = 4 := by cases is0 <;> rfl
  let q := Fintype.card I
  let Z1 := sameRecent p t1
  let Z2 := sameRecent p t2
  let z1 := Z1.card
  let z2 := Z2.card
  let m1c := min (sameOwner p t1).card MCAP
  let m2c := min (sameOwner p t2).card MCAP
  let rem := q - z1 - z2
  have hdisjZ : Disjoint Z1 Z2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hrec ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hz1_card : Fintype.card Z1 = z1 := Fintype.card_coe Z1
  have hz2_card : Fintype.card Z2 = z2 := Fintype.card_coe Z2
  have hz1_le : Fintype.card Z1 ≤ Q_PAIR := by rw [hz1_card]; exact (Finset.card_le_univ Z1).trans hq
  have hz2_le : Fintype.card Z2 ≤ Q_PAIR := by rw [hz2_card]; exact (Finset.card_le_univ Z2).trans hq
  let R := {i : I // i ∉ Z1 ∧ i ∉ Z2}
  have hR_card : Fintype.card R = rem := by
    have heq : R ≃ {i : I // i ∉ Z1 ∪ Z2} :=
      { toFun := fun x => ⟨x.val, by simp [x.property.1, x.property.2]⟩
        invFun := fun x => ⟨x.val, by have h := x.property; simp only [Finset.mem_union, not_or] at h; exact h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_union_of_disjoint hdisjZ]
    omega
  let M1Z : Finset Z1 := Finset.univ.filter fun i : Z1 => p i.val = t1
  let M2Z : Finset Z2 := Finset.univ.filter fun i : Z2 => p i.val = t2
  have hM1c : M1Z.card = (sameOwner p t1).card := card_MZ_eq_sameOwner p t1
  have hM2c : M2Z.card = (sameOwner p t2).card := card_MZ_eq_sameOwner p t2
  have h1 : roundStepF is0 word F p t1 t2 ≤ 1 := (roundStepF_bounds is0 word hF.1 p t1 t2).2
  have hsplit : roundStepF is0 word F p t1 t2 =
      (1 / 16 : ℚ) * umean Nibble (fun l =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) +
      (15 / 16 : ℚ) * umean NePair (fun lp =>
        umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) :=
    umean_nibble_pair_split _
  -- Factorization helper for `(w1, w2, wi)` on disjoint `Z1, Z2`!
  have hcov_fac (l1 l2 : Nibble) (r1 : Z1 → Nibble) (r2 : Z2 → Nibble) (rR : R → Nibble) :
      umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
        if covGL hm p t1 l1 ((funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)) (word w1) (fun i => word (wi i)) ∧
           covGL hm p t2 l2 ((funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)) (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) =
      (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l1 r1 wi1) *
      (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l2 r2 wi2) := by
    let r := (funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)
    change umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
        if covGL hm p t1 l1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) = _
    conv_lhs => enter [2, w1]; rw [umean_comm]
    rw [umean_comm]
    rw [umean_split3_finset Z1 Z2 hdisjZ]
    have hstep (wi1 : Z1 → Rk) (wi2 : Z2 → Rk) (wiR : R → Rk) :
        umean (Rk) (fun w1 => umean (Rk) fun w2 =>
          if covGL hm p t1 l1 r (word w1) (fun i => word (((funSplit3Equiv Z1 Z2 hdisjZ).symm (wi1, wi2, wiR)) i)) ∧
             covGL hm p t2 l2 r (word w2) (fun i => word (((funSplit3Equiv Z1 Z2 hdisjZ).symm (wi1, wi2, wiR)) i)) then (1 : ℚ) else 0) =
        covProbZ is0 word M1Z l1 r1 (fun i : M1Z => wi1 i.val) *
        covProbZ is0 word M2Z l2 r2 (fun i : M2Z => wi2 i.val) := by
      let wi := (funSplit3Equiv Z1 Z2 hdisjZ).symm (wi1, wi2, wiR)
      change umean (Rk) (fun w1 => umean (Rk) fun w2 =>
          if covGL hm p t1 l1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) = _
      unfold covProbZ; dsimp only
      rw [← umean_mul_right]; refine umean_congr fun w1 => ?_
      rw [← umean_mul_left]; refine umean_congr fun w2 => ?_
      have hr1 : (fun i : Z1 => r i.val) = r1 := funext fun ⟨i, hi⟩ => by simp [r, funSplit3Equiv, hi]
      have hr2 : (fun i : Z2 => r i.val) = r2 := funext fun ⟨i, hi⟩ => by
        have hn1 : i ∉ Z1 := Finset.disjoint_right.mp hdisjZ hi
        simp [r, funSplit3Equiv, hn1, hi]
      have hwi1 : (fun i : M1Z => word (wi i.val.val)) = (fun i : M1Z => word (wi1 i.val)) :=
        funext fun ⟨⟨i, hi⟩, _⟩ => by simp [wi, funSplit3Equiv, hi]
      have hwi2 : (fun i : M2Z => word (wi i.val.val)) = (fun i : M2Z => word (wi2 i.val)) :=
        funext fun ⟨⟨i, hi⟩, _⟩ => by
          have hn1 : i ∉ Z1 := Finset.disjoint_right.mp hdisjZ hi
          simp [wi, funSplit3Equiv, hn1, hi]
      have e1 := covGL_iff_covLocalZR hm word p t1 l1 r w1 wi
      have e2 := covGL_iff_covLocalZR hm word p t2 l2 r w2 wi
      rw [hr1, hwi1] at e1
      rw [hr2, hwi2] at e2
      exact (ind_mul_ind_iff e1.symm e2.symm).symm
    simp_rw [hstep, umean_const, umean_mul_left, umean_mul_right]
    congr 1
    · exact umean_restrict_finset M1Z (A := Rk) _
    · exact umean_restrict_finset M2Z (A := Rk) _
  -- Subcase 1: `l₁ = l₂ = l` (`sSameR`)
  have hSame : umean Nibble (fun l =>
      umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
      (pRnd1 (∑ j1 ∈ Finset.range (z1 + 1), k1Entry is0 z1 m1c j1 * s2Ts1 q is0 st z1 z2 m2c j1) : ℚ) /
        (PUNIT : ℚ) := by
    refine (umean_mono fun l => ?_).trans_eq (umean_const _ _)
    have hE1 : umean (I → Nibble) (fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤ 1 := by
      calc _ ≤ umean (I → Nibble) (fun _ => umean (Rk) fun _ => umean (Rk) fun _ =>
              umean (I → Rk) fun _ => (1 : ℚ)) :=
            umean_mono fun r => umean_mono fun w1 => umean_mono fun w2 => umean_mono fun wi => by
              by_cases hc : covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i))
              · rw [if_pos hc, one_mul]; exact (hF.1 _ _ _).2
              · rw [if_neg hc, zero_mul]; norm_num
        _ = 1 := by simp [umean_const]
    refine (le_min hE1 ?_).trans (min_one_le_pRnd1 _)
    have ht_ne : t1.shift l ≠ t2.shift l := fun heq => hrec (Owner.shift_eq.mp heq).1
    rw [umean_split3_finset Z1 Z2 hdisjZ]
    have hperR (r1 : Z1 → Nibble) (r2 : Z2 → Nibble) :
        umean (R → Nibble) (fun rR =>
          let r := (funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)
          umean (Rk) fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            (if covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
        (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) *
        (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2) *
        ((e1Step st.v1 rem
            ((Finset.univ.filter fun i : Z1 => r1 i = l).card +
             (Finset.univ.filter fun i : Z2 => r2 i = l).card)
            (min (Finset.univ.filter fun i : Z1 => r1 i = l).card MCAP)
            (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
      have hpt (rR : R → Nibble) :
          let r := (funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)
          umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
            (if covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l)) ≤
          ((umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) *
           (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2)) *
          ((st.v1 ((Finset.univ.filter fun i : Z1 => r1 i = l).card +
                   (Finset.univ.filter fun i : Z2 => r2 i = l).card +
                   (Finset.univ.filter fun i : R => rR i = l).card)
                  (min (Finset.univ.filter fun i : Z1 => r1 i = l).card MCAP)
                  (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
        intro r
        simp_rw [umean_mul_right]
        rw [show (umean (Rk) fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
              if covGL hm p t1 l r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 l r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) = _
            from hcov_fac l l r1 r2 rR]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _)
          (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _))
        have h := hF.2.2.1 (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l) ht_ne rfl
        simp only [recent_shift, owner_shift] at h
        rw [← hst_mcap.2.1] at h
        have hc := hit_split3_card Z1 Z2 hdisjZ r1 r2 rR l
        change F (fun i => (p i).shift (r i)) (t1.shift l) (t2.shift l) ≤
          (st.v1 (hitSet ((funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)) l).card
            (min (Z1 ∩ hitSet ((funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)) l).card MCAP)
            (min (Z2 ∩ hitSet ((funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)) l).card MCAP) : ℚ) / (PUNIT : ℚ) at h
        rw [hc.1, hc.2.1, hc.2.2] at h
        exact h
      refine (umean_mono hpt).trans ?_
      rw [umean_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _)
        (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _))
      simpa only [hR_card] using e1Step_sound (R := R) st.v1 l
        ((Finset.univ.filter fun i : Z1 => r1 i = l).card +
         (Finset.univ.filter fun i : Z2 => r2 i = l).card)
        (min (Finset.univ.filter fun i : Z1 => r1 i = l).card MCAP)
        (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP)
    refine (umean_mono fun r1 => umean_mono fun r2 => hperR r1 r2).trans ?_
    -- Partition `r1` by `j1` and `r2` by `j2`!
    have hsplit1 (r1 : Z1 → Nibble) :
        umean (Z2 → Nibble) (fun r2 =>
          (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) *
          (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2) *
          ((e1Step st.v1 rem
              ((Finset.univ.filter fun i : Z1 => r1 i = l).card +
               (Finset.univ.filter fun i : Z2 => r2 i = l).card)
              (min (Finset.univ.filter fun i : Z1 => r1 i = l).card MCAP)
              (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ))) ≤
        ∑ j1 ∈ Finset.range (z1 + 1),
          (if (Finset.univ.filter fun i : Z1 => r1 i = l).card = j1 then (1 : ℚ) else 0) *
          (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) *
          ((s2Ts1 q is0 st z1 z2 m2c j1 : ℚ) / (PUNIT : ℚ)) := by
      have hs1 := sum_hit_single_ind_eq_one l r1; rw [hz1_card] at hs1
      have hrew1 : ∀ r2 : Z2 → Nibble,
          (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) *
          (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2) *
          ((e1Step st.v1 rem
              ((Finset.univ.filter fun i : Z1 => r1 i = l).card +
               (Finset.univ.filter fun i : Z2 => r2 i = l).card)
              (min (Finset.univ.filter fun i : Z1 => r1 i = l).card MCAP)
              (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) =
          ∑ j1 ∈ Finset.range (z1 + 1),
            (if (Finset.univ.filter fun i : Z1 => r1 i = l).card = j1 then (1 : ℚ) else 0) *
            (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) *
            ((umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2) *
             ((e1Step st.v1 rem (j1 + (Finset.univ.filter fun i : Z2 => r2 i = l).card)
                 (min j1 MCAP) (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ))) := by
        intro r2
        calc _ = 1 * _ := (one_mul _).symm
          _ = (∑ j1 ∈ Finset.range (z1 + 1),
                (if (Finset.univ.filter fun i : Z1 => r1 i = l).card = j1 then (1 : ℚ) else 0)) * _ := by rw [hs1]
          _ = _ := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j1 _ => ?_
              by_cases hj1 : (Finset.univ.filter fun i : Z1 => r1 i = l).card = j1
              · rw [if_pos hj1, one_mul, one_mul, hj1]; ring
              · rw [if_neg hj1, zero_mul, zero_mul, zero_mul]
      simp_rw [hrew1, umean_sum, umean_mul_left]
      refine Finset.sum_le_sum fun j1 _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (by split_ifs <;> norm_num) (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _))
      -- Bound the inner `r2` average by `s2Ts1 / PUNIT`!
      have hinner_le1 : umean (Z2 → Nibble) (fun r2 =>
            (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2) *
            ((e1Step st.v1 rem (j1 + (Finset.univ.filter fun i : Z2 => r2 i = l).card)
                (min j1 MCAP) (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ))) ≤ 1 := by
        calc _ ≤ umean (Z2 → Nibble) (fun _ => (1 : ℚ)) := umean_mono fun r2 => by
              have h1' : umean (M2Z → Rk) (fun wi2 => covProbZ is0 word M2Z l r2 wi2) ≤ 1 :=
                (umean_mono fun wi2 => covProbZ_le_one is0 word M2Z l r2 wi2).trans_eq (umean_const _ _)
              have h2' : (e1Step st.v1 rem (j1 + (Finset.univ.filter fun i : Z2 => r2 i = l).card)
                  (min j1 MCAP) (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ) ≤ 1 := by
                rw [div_le_one pUnit_pos_q]; exact_mod_cast e1Step_le_unit hst_unit.2.1 _ _ _ _
              nlinarith [umean_nonneg fun wi2 => covProbZ_nonneg is0 word M2Z l r2 wi2]
          _ = 1 := umean_const _ _
      unfold s2Ts1; dsimp only
      refine (le_min hinner_le1 ?_).trans (min_one_le_pRnd1 _)
      have hrew2 (r2 : Z2 → Nibble) :
          (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z l r2 wi2) *
          ((e1Step st.v1 rem (j1 + (Finset.univ.filter fun i : Z2 => r2 i = l).card)
              (min j1 MCAP) (min (Finset.univ.filter fun i : Z2 => r2 i = l).card MCAP) : ℚ) / (PUNIT : ℚ)) =
          ∑ j2 ∈ Finset.range (z2 + 1),
            (umean (M2Z → Rk) fun wi2 =>
              (if (Finset.univ.filter fun i : Z2 => r2 i = l).card = j2 then (1 : ℚ) else 0) *
                covProbZ is0 word M2Z l r2 wi2) *
            ((e1Step st.v1 rem (j1 + j2) (min j1 MCAP) (min j2 MCAP) : ℚ) / (PUNIT : ℚ)) := by
        have hs2 := sum_hit_single_ind_eq_one l r2; rw [hz2_card] at hs2
        calc _ = 1 * _ := (one_mul _).symm
          _ = (∑ j2 ∈ Finset.range (z2 + 1),
                (if (Finset.univ.filter fun i : Z2 => r2 i = l).card = j2 then (1 : ℚ) else 0)) * _ := by rw [hs2]
          _ = _ := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j2 _ => ?_
              by_cases hj2 : (Finset.univ.filter fun i : Z2 => r2 i = l).card = j2
              · rw [if_pos hj2, one_mul, hj2]; simp only [one_mul]
              · rw [if_neg hj2, zero_mul, umean_mul_left, zero_mul, zero_mul]
      simp_rw [hrew2, umean_sum, umean_mul_right]
      calc ∑ j2 ∈ Finset.range (z2 + 1), _ * _
          ≤ ∑ j2 ∈ Finset.range (z2 + 1),
              ((k1Entry is0 z2 m2c j2 : ℚ) / (PUNIT : ℚ)) *
                ((e1Step st.v1 rem (j1 + j2) (min j1 MCAP) (min j2 MCAP) : ℚ) / (PUNIT : ℚ)) := by
            refine Finset.sum_le_sum fun j2 hj2 => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hj2le : j2 ≤ Fintype.card Z2 := by rw [hz2_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
            simpa only [hz2_card, hM2c] using k1_hit_bound is0 word hloc M2Z l hz2_le hj2le
        _ = _ := by simp_rw [div_mul_div_comm, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum]; rfl
    refine (umean_mono hsplit1).trans ?_
    simp_rw [umean_sum, umean_mul_right]
    calc ∑ j1 ∈ Finset.range (z1 + 1), _ * _
        ≤ ∑ j1 ∈ Finset.range (z1 + 1),
            ((k1Entry is0 z1 m1c j1 : ℚ) / (PUNIT : ℚ)) * ((s2Ts1 q is0 st z1 z2 m2c j1 : ℚ) / (PUNIT : ℚ)) := by
          refine Finset.sum_le_sum fun j1 hj1 => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hj1le : j1 ≤ Fintype.card Z1 := by rw [hz1_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
          have hrew : umean (Z1 → Nibble) (fun r1 =>
                (if (Finset.univ.filter fun i : Z1 => r1 i = l).card = j1 then (1 : ℚ) else 0) *
                umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z l r1 wi1) =
              umean (Z1 → Nibble) (fun r1 => umean (M1Z → Rk) fun wi1 =>
                (if (Finset.univ.filter fun i : Z1 => r1 i = l).card = j1 then (1 : ℚ) else 0) *
                covProbZ is0 word M1Z l r1 wi1) :=
            umean_congr fun r1 => (umean_mul_left _ _).symm
          rw [hrew]
          simpa only [hz1_card, hM1c] using k1_hit_bound is0 word hloc M1Z l hz1_le hj1le
      _ = _ := by push_cast; simp_rw [div_mul_div_comm, ← Finset.sum_div]
  -- Subcase 2: `l₁ ≠ l₂` (`sDiff = pRnd1 (sI + sII)`) via `T_I / T_II` `L¹–L∞` split!
  let sI := ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
    capPigeon z1 j1 k2 (k1Entry is0 z1 m1c j1) * s2TI q is0 st z1 z2 m2c j1 k2
  let sII := ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
    min (m16Exact z1 j1 k2) (k1Entry is0 z1 m1c j1) * s2TII q is0 st z1 z2 m2c j1 k2
  have hDiff : umean NePair (fun lp =>
      umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
        umean (I → Rk) fun wi =>
          (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
            F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
      (pRnd1 (sI + sII) : ℚ) / (PUNIT : ℚ) := by
    have hD1 : umean NePair (fun lp =>
          umean (I → Nibble) fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
            umean (I → Rk) fun wi =>
              (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
                F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤ 1 := by
      have : Nonempty NePair := ⟨⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩⟩
      calc _ ≤ umean NePair (fun _ => umean (I → Nibble) fun _ => umean (Rk) fun _ =>
              umean (Rk) fun _ => umean (I → Rk) fun _ => (1 : ℚ)) :=
            umean_mono fun lp => umean_mono fun r => umean_mono fun w1 => umean_mono fun w2 => umean_mono fun wi => by
              by_cases hc : covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i))
              · rw [if_pos hc, one_mul]; exact (hF.1 _ _ _).2
              · rw [if_neg hc, zero_mul]; norm_num
        _ = 1 := by simp [umean_const]
    refine (le_min hD1 ?_).trans (min_one_le_pRnd1 _)
    -- Define the two independent event probabilities `p1` and `p2` at fixed `lp : NePair`!
    let p1 (lp : NePair) (j1 k2 : Nat) : ℚ :=
      umean (Z1 → Nibble) fun r1 => umean (M1Z → Rk) fun wi1 =>
        (if (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card = j1 ∧
            (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card = k2 then (1 : ℚ) else 0) *
          covProbZ is0 word M1Z lp.val.1 r1 wi1
    let p2 (lp : NePair) (j2 k1 : Nat) : ℚ :=
      umean (Z2 → Nibble) fun r2 => umean (M2Z → Rk) fun wi2 =>
        (if (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
            (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1 then (1 : ℚ) else 0) *
          covProbZ is0 word M2Z lp.val.2 r2 wi2
    let W (j1 k1 j2 k2 : Nat) : ℚ :=
      (e2Step st.v2 rem (j1 + k1) (min j1 MCAP) (j2 + k2) (min j2 MCAP) : ℚ) / (PUNIT : ℚ)
    have hp1_nn (lp : NePair) (j1 k2 : Nat) : 0 ≤ p1 lp j1 k2 :=
      umean_nonneg fun _ => umean_nonneg fun _ => mul_nonneg (by split_ifs <;> norm_num) (covProbZ_nonneg _ _ _ _ _ _)
    have hp2_nn (lp : NePair) (j2 k1 : Nat) : 0 ≤ p2 lp j2 k1 :=
      umean_nonneg fun _ => umean_nonneg fun _ => mul_nonneg (by split_ifs <;> norm_num) (covProbZ_nonneg _ _ _ _ _ _)
    have hW_nn (j1 k1 j2 k2 : Nat) : 0 ≤ W j1 k1 j2 k2 := by dsimp only [W]; positivity
    have hW_le1 (j1 k1 j2 k2 : Nat) : W j1 k1 j2 k2 ≤ 1 := by
      dsimp only [W]; rw [div_le_one pUnit_pos_q]; exact_mod_cast e2Step_le_unit hst_unit.2.2 _ _ _ _ _
    have hsum_p2_le1 (lp : NePair) :
        ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1), p2 lp j2 k1 ≤ 1 := by
      dsimp only [p2]
      simp_rw [← umean_sum]
      calc _ ≤ umean (Z2 → Nibble) (fun r2 => umean (M2Z → Rk) fun _ =>
              ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1),
                (if (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
                    (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1 then (1 : ℚ) else 0)) :=
            umean_mono fun r2 => umean_mono fun wi2 => Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum fun k1 _ => by
              by_cases hc : (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
                            (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1
              · rw [if_pos hc, one_mul]; exact covProbZ_le_one is0 word M2Z lp.val.2 r2 wi2
              · rw [if_neg hc, zero_mul]
        _ = 1 := by
            have h1' : ∀ r2 : Z2 → Nibble,
                ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1),
                  (if (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
                      (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1 then (1 : ℚ) else 0) = 1 := fun r2 => by
              simpa only [hz2_card] using sum_hit_pair_ind_eq_one lp.property.symm r2
            simp_rw [h1', umean_const]
    -- Expand per-`lp` expectation into `T_I` (`k1 = 0`) + `T_II` (`1 ≤ k1 ≤ z2 - j2`)!
    have hper_lp (lp : NePair) :
        umean (I → Nibble) (fun r => umean (Rk) fun w1 => umean (Rk) fun w2 =>
          umean (I → Rk) fun wi =>
            (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
              F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
        (∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
          p1 lp j1 k2 * ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * W j1 0 j2 k2) +
        (∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
          p1 lp j1 k2 * ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2), p2 lp j2 k1 * W j1 k1 j2 k2) := by
      rw [umean_split3_finset Z1 Z2 hdisjZ]
      have hperR (r1 : Z1 → Nibble) (r2 : Z2 → Nibble) :
          umean (R → Nibble) (fun rR =>
            let r := (funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)
            umean (Rk) fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
              (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
                F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
          (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z lp.val.1 r1 wi1) *
          (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z lp.val.2 r2 wi2) *
          W (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card
            (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card
            (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card
            (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card := by
        have hpt (rR : R → Nibble) :
            let r := (funSplit3Equiv Z1 Z2 hdisjZ).symm (r1, r2, rR)
            umean (Rk) (fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
              (if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
                F (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2)) ≤
            ((umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z lp.val.1 r1 wi1) *
             (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z lp.val.2 r2 wi2)) *
            ((st.v2 ((Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card +
                     (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card +
                     (Finset.univ.filter fun i : R => rR i = lp.val.1).card)
                    (min (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card MCAP)
                    ((Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card +
                     (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card +
                     (Finset.univ.filter fun i : R => rR i = lp.val.2).card)
                    (min (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ)) := by
          intro r
          simp_rw [umean_mul_right]
          rw [show (umean (Rk) fun w1 => umean (Rk) fun w2 => umean (I → Rk) fun wi =>
                if covGL hm p t1 lp.val.1 r (word w1) (fun i => word (wi i)) ∧ covGL hm p t2 lp.val.2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) = _
              from hcov_fac lp.val.1 lp.val.2 r1 r2 rR]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _)
            (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _))
          have h := hF.2.2.2 (fun i => (p i).shift (r i)) (t1.shift lp.val.1) (t2.shift lp.val.2) lp.property
          simp only [recent_shift, owner_shift] at h
          rw [← hst_mcap.2.2] at h
          have hc1 := hit_split3_card Z1 Z2 hdisjZ r1 r2 rR lp.val.1
          have hc2 := hit_split3_card Z1 Z2 hdisjZ r1 r2 rR lp.val.2
          rw [hc1.1, hc1.2.2, hc2.2.1, hc2.2.2] at h
          refine h.trans_eq ?_
          congr 2; rw [Nat.add_comm (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card]
        refine (umean_mono hpt).trans ?_
        rw [umean_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _)
          (umean_nonneg fun _ => covProbZ_nonneg _ _ _ _ _ _))
        simpa only [hR_card] using e2Step_sound (R := R) st.v2 lp.property
          ((Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card +
           (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card)
          (min (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card MCAP)
          ((Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card +
           (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card)
          (min (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card MCAP)
      refine (umean_mono fun r1 => umean_mono fun r2 => hperR r1 r2).trans_eq ?_
      have hpart (r1 : Z1 → Nibble) (r2 : Z2 → Nibble) :
          (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z lp.val.1 r1 wi1) *
          (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z lp.val.2 r2 wi2) *
          W (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card
            (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card
            (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card
            (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card =
          ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
            ((umean (M1Z → Rk) fun wi1 =>
                (if (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card = j1 ∧
                    (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card = k2 then (1 : ℚ) else 0) *
                  covProbZ is0 word M1Z lp.val.1 r1 wi1) *
             (∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1),
                (umean (M2Z → Rk) fun wi2 =>
                  (if (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
                      (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1 then (1 : ℚ) else 0) *
                    covProbZ is0 word M2Z lp.val.2 r2 wi2) *
                W j1 k1 j2 k2)) := by
        have hs1 := sum_hit_pair_ind_eq_one lp.property r1; rw [hz1_card] at hs1
        have hs2 := sum_hit_pair_ind_eq_one lp.property.symm r2; rw [hz2_card] at hs2
        calc _ = 1 * (1 * ((umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z lp.val.1 r1 wi1) *
                  (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z lp.val.2 r2 wi2) *
                  W (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card
                    (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card
                    (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card
                    (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card)) := by ring
          _ = (∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
                (if (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card = j1 ∧
                    (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card = k2 then (1 : ℚ) else 0)) *
              ((∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1),
                (if (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
                    (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1 then (1 : ℚ) else 0)) * _) := by
              rw [hs1, hs2]
          _ = _ := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j1 _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k2 _ => ?_
              by_cases h12 : (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card = j1 ∧
                             (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card = k2
              · rw [if_pos h12, one_mul]
                simp only [one_mul]
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k1 _ => ?_
                by_cases h21 : (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card = j2 ∧
                               (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card = k1
                · rw [if_pos h21, one_mul, h12.1, h12.2, h21.1, h21.2]; simp only [one_mul]; ring
                · rw [if_neg h21, zero_mul, umean_mul_left, zero_mul, zero_mul, mul_zero]
              · rw [if_neg h12, zero_mul, umean_mul_left, zero_mul, zero_mul]
      have hinner_r1 (r1 : Z1 → Nibble) :
          umean (Z2 → Nibble) (fun r2 =>
            (umean (M1Z → Rk) fun wi1 => covProbZ is0 word M1Z lp.val.1 r1 wi1) *
            (umean (M2Z → Rk) fun wi2 => covProbZ is0 word M2Z lp.val.2 r2 wi2) *
            W (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card
              (Finset.univ.filter fun i : Z2 => r2 i = lp.val.1).card
              (Finset.univ.filter fun i : Z2 => r2 i = lp.val.2).card
              (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card) =
          ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
            ((umean (M1Z → Rk) fun wi1 =>
                (if (Finset.univ.filter fun i : Z1 => r1 i = lp.val.1).card = j1 ∧
                    (Finset.univ.filter fun i : Z1 => r1 i = lp.val.2).card = k2 then (1 : ℚ) else 0) *
                  covProbZ is0 word M1Z lp.val.1 r1 wi1) *
             (∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1),
                p2 lp j2 k1 * W j1 k1 j2 k2)) := by
        simp_rw [hpart]
        rw [umean_sum]; refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [umean_sum]; refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [umean_mul_left, umean_sum]; congr 1
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [umean_sum]; refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [umean_mul_right]
      rw [umean_congr hinner_r1, umean_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [umean_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [umean_mul_right, ← mul_add]; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      have hr : Finset.range (z2 - j2 + 1) = insert 0 (Finset.Icc 1 (z2 - j2)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]
    refine (umean_mono hper_lp).trans ?_
    rw [umean_add]
    -- Bound Term I (`k1 = 0`) by `sI / PUNIT^2`!
    have hTermI : umean NePair (fun lp =>
          ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
            p1 lp j1 k2 * ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * W j1 0 j2 k2) ≤
        (sI : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
      have hTI_pt (lp : NePair) (j1 k2 : Nat) :
          ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * W j1 0 j2 k2 ≤
            (s2TI q is0 st z1 z2 m2c j1 k2 : ℚ) / (PUNIT : ℚ) := by
        have hle1 : ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * W j1 0 j2 k2 ≤ 1 := by
          calc _ ≤ ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * 1 :=
                Finset.sum_le_sum fun j2 _ => mul_le_mul_of_nonneg_left (hW_le1 _ _ _ _) (hp2_nn _ _ _)
            _ ≤ ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1), p2 lp j2 k1 := by
                simp only [mul_one]
                refine Finset.sum_le_sum fun j2 _ => Finset.single_le_sum (fun _ _ => hp2_nn _ _ _)
                  (Finset.mem_range.mpr (Nat.zero_lt_succ _))
            _ ≤ 1 := hsum_p2_le1 lp
        unfold s2TI; dsimp only
        refine (le_min hle1 ?_).trans (min_one_le_pRnd1 _)
        calc ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * W j1 0 j2 k2
            ≤ ∑ j2 ∈ Finset.range (z2 + 1),
                (((min (m16Exact z2 j2 0) (k1Entry is0 z2 m2c j2) : Nat) : ℚ) / (PUNIT : ℚ)) * W j1 0 j2 k2 := by
              refine Finset.sum_le_sum fun j2 hj2 => mul_le_mul_of_nonneg_right ?_ (hW_nn _ _ _ _)
              have hj2le : j2 ≤ Fintype.card Z2 := by rw [hz2_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
              simpa only [hz2_card, hM2c, ← Nat.cast_min] using pointwise_k1_bound is0 word hloc M2Z lp.property.symm hz2_le hj2le (b := 0)
          _ = _ := by
              dsimp only [W]
              simp_rw [div_mul_div_comm, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum, Nat.add_zero]
              rfl
      calc umean NePair (fun lp => ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
              p1 lp j1 k2 * ∑ j2 ∈ Finset.range (z2 + 1), p2 lp j2 0 * W j1 0 j2 k2)
          ≤ umean NePair (fun lp => ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
              p1 lp j1 k2 * ((s2TI q is0 st z1 z2 m2c j1 k2 : ℚ) / (PUNIT : ℚ))) :=
            umean_mono fun lp => Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun k2 _ =>
              mul_le_mul_of_nonneg_left (hTI_pt lp j1 k2) (hp1_nn _ _ _)
        _ = ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
              (umean NePair fun lp => p1 lp j1 k2) * ((s2TI q is0 st z1 z2 m2c j1 k2 : ℚ) / (PUNIT : ℚ)) := by
            simp_rw [umean_sum, umean_mul_right]
        _ ≤ ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
              ((capPigeon z1 j1 k2 (k1Entry is0 z1 m1c j1) : ℚ) / (PUNIT : ℚ)) *
                ((s2TI q is0 st z1 z2 m2c j1 k2 : ℚ) / (PUNIT : ℚ)) := by
            refine Finset.sum_le_sum fun j1 hj1 => Finset.sum_le_sum fun k2 _ =>
              mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hj1le : j1 ≤ Fintype.card Z1 := by rw [hz1_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
            simpa only [hz1_card, hM1c] using pigeon_k1_bound is0 word hloc M1Z (a := j1) (b := k2) hz1_le hj1le
        _ = (sI : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
            dsimp only [sI]; push_cast; simp_rw [div_mul_div_comm, ← Finset.sum_div]
    -- Bound Term II (`1 ≤ k1 ≤ z2 - j2`) by `sII / PUNIT^2`!
    have hTermII : umean NePair (fun lp =>
          ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
            p1 lp j1 k2 * ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2), p2 lp j2 k1 * W j1 k1 j2 k2) ≤
        (sII : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
      simp_rw [umean_sum]
      calc ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
            umean NePair (fun lp => p1 lp j1 k2 *
              ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2), p2 lp j2 k1 * W j1 k1 j2 k2)
          ≤ ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
              (((min (m16Exact z1 j1 k2) (k1Entry is0 z1 m1c j1) : Nat) : ℚ) / (PUNIT : ℚ)) *
              umean NePair (fun lp =>
                ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2), p2 lp j2 k1 * W j1 k1 j2 k2) := by
            refine Finset.sum_le_sum fun j1 hj1 => Finset.sum_le_sum fun k2 _ => ?_
            have hj1le : j1 ≤ Fintype.card Z1 := by rw [hz1_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
            rw [← umean_mul_left]
            refine umean_mono fun lp => mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hp2_nn _ _ _) (hW_nn _ _ _ _))
            simpa only [hz1_card, hM1c, ← Nat.cast_min] using pointwise_k1_bound is0 word hloc M1Z lp.property hz1_le hj1le (b := k2)
        _ ≤ ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
              (((min (m16Exact z1 j1 k2) (k1Entry is0 z1 m1c j1) : Nat) : ℚ) / (PUNIT : ℚ)) *
              ((s2TII q is0 st z1 z2 m2c j1 k2 : ℚ) / (PUNIT : ℚ)) := by
            refine Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun k2 _ =>
              mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle1 : umean NePair (fun lp =>
                  ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2), p2 lp j2 k1 * W j1 k1 j2 k2) ≤ 1 := by
              have : Nonempty NePair := ⟨⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩⟩
              refine (umean_mono fun lp => ?_).trans_eq (umean_const _ _)
              calc _ ≤ ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2), p2 lp j2 k1 * 1 :=
                    Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum fun k1 _ =>
                      mul_le_mul_of_nonneg_left (hW_le1 _ _ _ _) (hp2_nn _ _ _)
                _ ≤ ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.range (z2 - j2 + 1), p2 lp j2 k1 := by
                    simp only [mul_one]
                    refine Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum_of_subset_of_nonneg
                      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
                      (fun _ _ _ => hp2_nn _ _ _)
                _ ≤ 1 := hsum_p2_le1 lp
            unfold s2TII; dsimp only
            refine (le_min hle1 ?_).trans (min_one_le_pRnd1 _)
            simp_rw [umean_sum, umean_mul_right]
            calc ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
                  (umean NePair fun lp => p2 lp j2 k1) * W j1 k1 j2 k2
                ≤ ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
                    ((capPigeon z2 j2 k1 (k1Entry is0 z2 m2c j2) : ℚ) / (PUNIT : ℚ)) * W j1 k1 j2 k2 := by
                  refine Finset.sum_le_sum fun j2 hj2 => Finset.sum_le_sum fun k1 _ =>
                    mul_le_mul_of_nonneg_right ?_ (hW_nn _ _ _ _)
                  have hj2le : j2 ≤ Fintype.card Z2 := by rw [hz2_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
                  have hsw := umean_nePair_swap (fun l1 l2 =>
                    umean (Z2 → Nibble) fun r2 => umean (M2Z → Rk) fun wi2 =>
                      (if (Finset.univ.filter fun i : Z2 => r2 i = l1).card = j2 ∧
                          (Finset.univ.filter fun i : Z2 => r2 i = l2).card = k1 then (1 : ℚ) else 0) *
                        covProbZ is0 word M2Z l1 r2 wi2)
                  dsimp only [p2]
                  rw [hsw]
                  simpa only [hz2_card, hM2c] using pigeon_k1_bound is0 word hloc M2Z (a := j2) (b := k1) hz2_le hj2le
              _ = _ := by
                  dsimp only [W]
                  simp_rw [div_mul_div_comm, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum]
                  rfl
        _ = (sII : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
            dsimp only [sII]; simp_rw [div_mul_div_comm, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum]
    calc _ ≤ (sI : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) + (sII : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) :=
          add_le_add hTermI hTermII
      _ = ((sI + sII : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by push_cast; ring
  unfold stepV2Raw; dsimp only
  refine min_one_le_cdiv_16 h1 ?_
  rw [hsplit]
  set sSameR := pRnd1 (∑ j1 ∈ Finset.range (z1 + 1), k1Entry is0 z1 m1c j1 * s2Ts1 q is0 st z1 z2 m2c j1)
  set sDiffR := pRnd1 (sI + sII)
  have hcomb : (1 / 16 : ℚ) * ((sSameR : ℚ) / (PUNIT : ℚ)) +
      (15 / 16 : ℚ) * ((sDiffR : ℚ) / (PUNIT : ℚ)) =
      ((sSameR + 15 * sDiffR : Nat) : ℚ) / (16 * (PUNIT : ℚ)) := by push_cast; ring
  rw [← hcomb]
  linarith

/-- Step S2 (`t₁.recent ≠ t₂.recent`, both `is0 = true` and `is0 = false`): `stepV2Def` bound. -/
theorem stepV2_round_bound {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (st : PairState)
    (hst_unit : st.leUnit) (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (hF_symm : ∀ p t1 t2, F p t1 t2 = F p t2 t1)
    (p : I → Owner) (t1 t2 : Owner) (hrec : t1.recent ≠ t2.recent) :
    roundStepF is0 word F p t1 t2 ≤
      (stepV2Def (Fintype.card I) is0 st (sameRecent p t1).card (sameOwner p t1).card
        (sameRecent p t2).card (sameOwner p t2).card : ℚ) / (PUNIT : ℚ) := by
  unfold stepV2Def; dsimp only
  by_cases hord : (sameRecent p t1).card < (sameRecent p t2).card ∨
      ((sameRecent p t1).card = (sameRecent p t2).card ∧
        min (sameOwner p t1).card MCAP ≤ min (sameOwner p t2).card MCAP)
  · rw [if_pos hord]
    exact stepV2Raw_round_bound is0 word hloc st hst_unit hst_mcap hq hF p t1 t2 hrec
  · rw [if_neg hord, roundStepF_symm is0 word hF_symm p t1 t2]
    exact stepV2Raw_round_bound is0 word hloc st hst_unit hst_mcap hq hF p t2 t1 hrec.symm

/-- Complete 1-round preservation of the 3-state invariant `PairStateBound`. -/
theorem stepPairDef_bound {I : Type} [Fintype I] [DecidableEq I]
    (is0 : Bool) {Rk : Type} [Fintype Rk] [Nonempty Rk]
    (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (hloc : PairLocal is0 word) (st : PairState)
    (hst_unit : st.leUnit) (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    {F : (I → Owner) → Owner → Owner → ℚ}
    (hF : PairStateBound st F)
    (hF_symm : ∀ p t1 t2, F p t1 t2 = F p t2 t1) :
    PairStateBound (stepPairDef (Fintype.card I) is0 st) (roundStepF is0 word F) := by
  refine ⟨roundStepF_bounds is0 word hF.1,
    stepVs_round_bound is0 word hloc st hst_mcap hq hF,
    fun p t1 t2 hne hrec => ?_,
    stepV2_round_bound is0 word hloc st hst_unit hst_mcap hq hF hF_symm⟩
  dsimp only [stepPairDef]
  cases is0
  · exact stepV1_round_bound word hloc st hst_mcap hq hF hF_symm p t1 t2 hne hrec
  · rw [if_pos rfl, div_self pUnit_pos_q.ne']
    exact (roundStepF_bounds true word hF.1 p t1 t2).2

/-! ### 8. Backward Induction (`passSuf_pair_bound`), Root Projection, & Main Theorem -/

theorem pairSufF_succ {I : Type} [Fintype I] [DecidableEq I]
    (k : Nat) (p : I → Owner) (t1 t2 : Owner) :
    pairSufF (k + 1) p t1 t2 = roundStepF false rkWordM (pairSufF k) p t1 t2 := by
  let eH1 : (I → SufTape (k + 1)) ≃ (I → Nibble × BgsRankM) × (I → SufTape k) :=
    funProdEquiv I (Nibble × BgsRankM) (SufTape k)
  let eH0 : (I → Nibble × BgsRankM) ≃ (I → Nibble) × (I → BgsRankM) :=
    funProdEquiv I Nibble BgsRankM
  unfold pairSufF roundStepF; dsimp only [Bool.false_eq_true, ↓reduceIte]
  rw [umean_prod, umean_prod]
  refine umean_congr fun l1 => ?_
  have hrew1 (w1 : BgsRankM) :
      umean (SufTape k) (fun x1' => umean (SufTape (k + 1)) fun x2 => umean (I → SufTape (k + 1)) fun h =>
        if passSuf (k + 1) p t1 ((l1, w1), x1') h ∧ passSuf (k + 1) p t2 x2 h then (1 : ℚ) else 0) =
      umean Nibble (fun l2 => umean (I → Nibble) fun r => umean (BgsRankM) fun w2 =>
        umean (I → BgsRankM) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 l1 r (rkWordM w1) (fun i => rkWordM (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 l2 r (rkWordM w2) (fun i => rkWordM (wi i)) then (1 : ℚ) else 0) *
          umean (SufTape k) (fun x1' => umean (SufTape k) fun x2' => umean (I → SufTape k) fun h' =>
            if passSuf k (fun i => (p i).shift (r i)) (t1.shift l1) x1' h' ∧
               passSuf k (fun i => (p i).shift (r i)) (t2.shift l2) x2' h' then (1 : ℚ) else 0)) := by
    rw [umean_comm]; rw [umean_prod, umean_prod]
    refine umean_congr fun l2 => ?_
    have hrew2 (w2 : BgsRankM) :
        umean (SufTape k) (fun x2' => umean (SufTape k) fun x1' => umean (I → SufTape (k + 1)) fun h =>
          if passSuf (k + 1) p t1 ((l1, w1), x1') h ∧ passSuf (k + 1) p t2 ((l2, w2), x2') h then (1 : ℚ) else 0) =
        umean (I → Nibble) (fun r => umean (I → BgsRankM) fun wi =>
          (if covGL (sh := shapeM) shapeM_m p t1 l1 r (rkWordM w1) (fun i => rkWordM (wi i)) ∧
              covGL (sh := shapeM) shapeM_m p t2 l2 r (rkWordM w2) (fun i => rkWordM (wi i)) then (1 : ℚ) else 0) *
          umean (SufTape k) (fun x1' => umean (SufTape k) fun x2' => umean (I → SufTape k) fun h' =>
            if passSuf k (fun i => (p i).shift (r i)) (t1.shift l1) x1' h' ∧
               passSuf k (fun i => (p i).shift (r i)) (t2.shift l2) x2' h' then (1 : ℚ) else 0)) := by
      rw [umean_comm]
      conv_lhs => enter [2, x1', 2, x2']; rw [← umean_equiv eH1.symm, umean_prod, ← umean_equiv eH0.symm, umean_prod]
      conv_lhs => enter [2, x1']; rw [umean_comm]
      rw [umean_comm]
      refine umean_congr fun r => ?_
      conv_lhs => enter [2, x1']; rw [umean_comm]
      rw [umean_comm]
      refine umean_congr fun wi => ?_
      rw [← umean_mul_left]; refine umean_congr fun x1' => ?_
      rw [← umean_mul_left]; refine umean_congr fun x2' => ?_
      rw [← umean_mul_left]; refine umean_congr fun h' => ?_
      by_cases hc : covGL (sh := shapeM) shapeM_m p t1 l1 r (rkWordM w1) (fun i => rkWordM (wi i)) ∧
                    covGL (sh := shapeM) shapeM_m p t2 l2 r (rkWordM w2) (fun i => rkWordM (wi i))
      · simp only [passSuf, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc,
          ↓reduceIte, true_and, one_mul]
      · have hnot : ¬ (passSuf (k + 1) p t1 ((l1, w1), x1') (fun i => ((r i, wi i), h' i)) ∧
            passSuf (k + 1) p t2 ((l2, w2), x2') (fun i => ((r i, wi i), h' i))) := by
          rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hc ⟨h1, h2⟩
        simp only [eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, hnot, ↓reduceIte, zero_mul]
    simp_rw [hrew2]
    exact umean_comm _
  simp_rw [hrew1]
  rw [umean_comm]
  refine umean_congr fun l2 => ?_
  rw [umean_comm]

/-- Backward induction through rounds `11` down to `1`: `pairSufF k` satisfies `PairStateBound (pairStateRev q k)`. -/
theorem passSuf_pair_bound {I : Type} [Fintype I] [DecidableEq I]
    (hlocM : PairLocal false (R := BgsRankM) rkWordM) (hTerm : PairTermCertHypR BgsRankL rkWordL)
    (hq : Fintype.card I ≤ Q_PAIR) :
    ∀ (k : Nat), k ≤ 10 → PairStateBound (pairStateRev (Fintype.card I) k) (pairSufF (I := I) k)
  | 0, _ => initPairState_bound hTerm
  | k + 1, hk => by
    have hneq10 : (k == 10) = false := by
      have : k ≠ 10 := by omega
      simp [this]
    have hstep : pairStateRev (Fintype.card I) (k + 1) =
        stepPairDef (Fintype.card I) false (pairStateRev (Fintype.card I) k) := by
      simp [pairStateRev, hneq10]
    rw [hstep]
    have hfn : pairSufF (I := I) (k + 1) = roundStepF false rkWordM (pairSufF (I := I) k) := by
      funext p t1 t2; exact pairSufF_succ k p t1 t2
    rw [hfn]
    exact stepPairDef_bound false rkWordM hlocM (pairStateRev (Fintype.card I) k)
      (pairStateRev_leUnit _ k) (pairStateRev_minMcapInv _ k) hq
      (passSuf_pair_bound hlocM hTerm hq k (by omega)) (pairSufF_symm k)

/-- Root projection bound starting from `Owner.initial (u₁, u₂ : Nibble)`. -/
theorem rootProjPair_round_bound {I : Type} [Fintype I] [DecidableEq I]
    (st : PairState) (hst_mcap : pairStateMinMcapInv st)
    (hq : Fintype.card I ≤ Q_PAIR)
    (F : (I → Owner) → Owner → Owner → ℚ)
    (hF : PairStateBound st F) :
    umean Nibble (fun u1 => umean Nibble fun u2 => umean (I → Nibble) fun ui =>
      F (fun i => Owner.initial (ui i)) (Owner.initial u1) (Owner.initial u2)) ≤
      (rootProjPairDef (Fintype.card I) st : ℚ) / (PUNIT : ℚ) := by
  let q := Fintype.card I
  have h1 : umean Nibble (fun u1 => umean Nibble fun u2 => umean (I → Nibble) fun ui =>
      F (fun i => Owner.initial (ui i)) (Owner.initial u1) (Owner.initial u2)) ≤ 1 := by
    calc _ ≤ umean Nibble (fun _ => umean Nibble fun _ => umean (I → Nibble) fun _ => (1 : ℚ)) :=
          umean_mono fun _ => umean_mono fun _ => umean_mono fun _ => (hF.1 _ _ _).2
      _ = 1 := by simp [umean_const]
  rw [umean_nibble_pair_split] at h1
  rw [umean_nibble_pair_split]
  have hSame : umean Nibble (fun u => umean (I → Nibble) fun ui =>
        F (fun i => Owner.initial (ui i)) (Owner.initial u) (Owner.initial u)) ≤
      ((∑ z ∈ Finset.range (q + 1), b16Exact q z * st.vs z (min z MCAP) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
    refine (umean_mono fun u => ?_).trans_eq (umean_const _ _)
    have hpt (ui : I → Nibble) :
        F (fun i => Owner.initial (ui i)) (Owner.initial u) (Owner.initial u) ≤
        (st.vs (Finset.univ.filter fun i : I => ui i = u).card
               (min (Finset.univ.filter fun i : I => ui i = u).card MCAP) : ℚ) / (PUNIT : ℚ) := by
      have h := hF.2.1 (fun i => Owner.initial (ui i)) (Owner.initial u)
      have hsr : sameRecent (fun i => Owner.initial (ui i)) (Owner.initial u) =
          Finset.univ.filter fun i : I => ui i = u := rfl
      have hso : sameOwner (fun i => Owner.initial (ui i)) (Owner.initial u) =
          Finset.univ.filter fun i : I => ui i = u := by ext i; simp [sameOwner, Owner.initial]
      rw [hsr, hso, ← hst_mcap.1] at h
      exact h
    refine (umean_mono hpt).trans_eq ?_
    rw [umean_hit_count16 u (fun z => (st.vs z (min z MCAP) : ℚ) / (PUNIT : ℚ))]
    simp_rw [← b16Exact_eq hq, div_mul_div_comm, ← Finset.sum_div]
    push_cast; rfl
  have hDiff : umean NePair (fun lp => umean (I → Nibble) fun ui =>
        F (fun i => Owner.initial (ui i)) (Owner.initial lp.val.1) (Owner.initial lp.val.2)) ≤
      ((∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1),
          m16Exact q z1 z2 * st.v2 z1 (min z1 MCAP) z2 (min z2 MCAP) : Nat) : ℚ) /
        ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
    have : Nonempty NePair := ⟨⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩⟩
    refine (umean_mono fun lp => ?_).trans_eq (umean_const _ _)
    have hpt (ui : I → Nibble) :
        F (fun i => Owner.initial (ui i)) (Owner.initial lp.val.1) (Owner.initial lp.val.2) ≤
        (st.v2 (Finset.univ.filter fun i : I => ui i = lp.val.1).card
               (min (Finset.univ.filter fun i : I => ui i = lp.val.1).card MCAP)
               (Finset.univ.filter fun i : I => ui i = lp.val.2).card
               (min (Finset.univ.filter fun i : I => ui i = lp.val.2).card MCAP) : ℚ) / (PUNIT : ℚ) := by
      have h := hF.2.2.2 (fun i => Owner.initial (ui i)) (Owner.initial lp.val.1) (Owner.initial lp.val.2) lp.property
      have hsr1 : sameRecent (fun i => Owner.initial (ui i)) (Owner.initial lp.val.1) =
          Finset.univ.filter fun i : I => ui i = lp.val.1 := rfl
      have hso1 : sameOwner (fun i => Owner.initial (ui i)) (Owner.initial lp.val.1) =
          Finset.univ.filter fun i : I => ui i = lp.val.1 := by ext i; simp [sameOwner, Owner.initial]
      have hsr2 : sameRecent (fun i => Owner.initial (ui i)) (Owner.initial lp.val.2) =
          Finset.univ.filter fun i : I => ui i = lp.val.2 := rfl
      have hso2 : sameOwner (fun i => Owner.initial (ui i)) (Owner.initial lp.val.2) =
          Finset.univ.filter fun i : I => ui i = lp.val.2 := by ext i; simp [sameOwner, Owner.initial]
      rw [hsr1, hso1, hsr2, hso2, ← hst_mcap.2.2] at h
      exact h
    refine (umean_mono hpt).trans_eq ?_
    rw [umean_hit_count2_16 lp.property (fun z1 z2 => (st.v2 z1 (min z1 MCAP) z2 (min z2 MCAP) : ℚ) / (PUNIT : ℚ))]
    simp_rw [← m16Exact_eq hq, div_mul_div_comm, ← Finset.sum_div]
    push_cast; rfl
  unfold rootProjPairDef; dsimp only
  refine min_one_le_cdiv_16PUNIT h1 ?_
  set sSame := ∑ z ∈ Finset.range (q + 1), b16Exact q z * st.vs z (min z MCAP)
  set sDiff := ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1),
    m16Exact q z1 z2 * st.v2 z1 (min z1 MCAP) z2 (min z2 MCAP)
  have hcomb : (1 / 16 : ℚ) * ((sSame : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) +
      (15 / 16 : ℚ) * ((sDiff : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) =
      ((sSame + 15 * sDiff : Nat) : ℚ) / (16 * (PUNIT : ℚ) * (PUNIT : ℚ)) := by push_cast; ring
  rw [← hcomb]
  linarith

/-- Full 12-round 2-target tape bound `≤ pairDPVal |I| / PUNIT`. -/
theorem passFull_pair_bound {I : Type} [Fintype I] [DecidableEq I]
    (hloc0 : PairLocal true (R := BgsRank0) rkWord0) (hlocM : PairLocal false (R := BgsRankM) rkWordM)
    (hTerm : PairTermCertHypR BgsRankL rkWordL) (hq : Fintype.card I ≤ Q_PAIR) :
    umean FullTape (fun x1 => umean FullTape fun x2 => umean (I → FullTape) fun h =>
      if (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x1.1)
            x1.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x1.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
          passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
            ((Owner.initial x1.1).shift x1.2.1.1) x1.2.2 (fun i => (h i).2.2)) ∧
         (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x2.1)
            x2.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x2.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
          passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
            ((Owner.initial x2.1).shift x2.2.1.1) x2.2.2 (fun i => (h i).2.2))
      then (1 : ℚ) else 0) ≤
      (pairDPVal (Fintype.card I) : ℚ) / (PUNIT : ℚ) := by
  let eU : (I → FullTape) ≃ (I → Nibble) × (I → (Nibble × BgsRank0) × SufTape 10) :=
    funProdEquiv I Nibble ((Nibble × BgsRank0) × SufTape 10)
  let e1 : (I → (Nibble × BgsRank0) × SufTape 10) ≃ (I → Nibble × BgsRank0) × (I → SufTape 10) :=
    funProdEquiv I (Nibble × BgsRank0) (SufTape 10)
  let e0 : (I → Nibble × BgsRank0) ≃ (I → Nibble) × (I → BgsRank0) :=
    funProdEquiv I Nibble BgsRank0
  have hrew : umean FullTape (fun x1 => umean FullTape fun x2 => umean (I → FullTape) fun h =>
        if (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x1.1)
              x1.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x1.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
            passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
              ((Owner.initial x1.1).shift x1.2.1.1) x1.2.2 (fun i => (h i).2.2)) ∧
           (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x2.1)
              x2.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x2.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
            passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
              ((Owner.initial x2.1).shift x2.2.1.1) x2.2.2 (fun i => (h i).2.2))
        then (1 : ℚ) else 0) =
      umean Nibble (fun u1 => umean Nibble fun u2 => umean (I → Nibble) fun ui =>
        roundStepF true rkWord0 (pairSufF (I := I) 10) (fun i => Owner.initial (ui i))
          (Owner.initial u1) (Owner.initial u2)) := by
    rw [umean_prod]; refine umean_congr fun u1 => ?_
    conv_lhs => enter [2, y1]; rw [umean_prod]
    rw [umean_comm]; refine umean_congr fun u2 => ?_
    -- Split `h : I → FullTape` into `(ui : I → Nibble, hy)` and commute `ui` out!
    have hsplit_u (y1 y2 : (Nibble × BgsRank0) × SufTape 10) :
        umean (I → FullTape) (fun h =>
          if (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial u1)
                y1.1.1 (fun i => (h i).2.1.1) (rkWord0 y1.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
              passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
                ((Owner.initial u1).shift y1.1.1) y1.2 (fun i => (h i).2.2)) ∧
             (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial u2)
                y2.1.1 (fun i => (h i).2.1.1) (rkWord0 y2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
              passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
                ((Owner.initial u2).shift y2.1.1) y2.2 (fun i => (h i).2.2))
          then (1 : ℚ) else 0) =
        umean (I → Nibble) (fun ui => umean (I → (Nibble × BgsRank0) × SufTape 10) fun hy =>
          if (covGL (sh := shape0) shape0_m (fun i => Owner.initial (ui i)) (Owner.initial u1)
                y1.1.1 (fun i => (hy i).1.1) (rkWord0 y1.1.2) (fun i => rkWord0 (hy i).1.2) ∧
              passSuf 10 (fun i => (Owner.initial (ui i)).shift (hy i).1.1)
                ((Owner.initial u1).shift y1.1.1) y1.2 (fun i => (hy i).2)) ∧
             (covGL (sh := shape0) shape0_m (fun i => Owner.initial (ui i)) (Owner.initial u2)
                y2.1.1 (fun i => (hy i).1.1) (rkWord0 y2.1.2) (fun i => rkWord0 (hy i).1.2) ∧
              passSuf 10 (fun i => (Owner.initial (ui i)).shift (hy i).1.1)
                ((Owner.initial u2).shift y2.1.1) y2.2 (fun i => (hy i).2))
          then (1 : ℚ) else 0) := by
      rw [← umean_equiv eU.symm, umean_prod]; rfl
    simp_rw [hsplit_u]
    conv_lhs => enter [2, y1]; rw [umean_comm]
    rw [umean_comm]; refine umean_congr fun ui => ?_
    set p := fun i => Owner.initial (ui i)
    set t1 := Owner.initial u1
    set t2 := Owner.initial u2
    unfold roundStepF pairSufF; dsimp only [↓reduceIte]
    rw [umean_prod, umean_prod]; refine umean_congr fun l1 => ?_
    dsimp only
    have hrew1 (w1 : BgsRank0) :
        umean (SufTape 10) (fun x1' => umean ((Nibble × BgsRank0) × SufTape 10) fun y2 =>
          umean (I → (Nibble × BgsRank0) × SufTape 10) fun hy =>
            if (covGL (sh := shape0) shape0_m p t1 l1 (fun i => (hy i).1.1) (rkWord0 w1) (fun i => rkWord0 (hy i).1.2) ∧
                passSuf 10 (fun i => (p i).shift (hy i).1.1) (t1.shift l1) x1' (fun i => (hy i).2)) ∧
               (covGL (sh := shape0) shape0_m p t2 y2.1.1 (fun i => (hy i).1.1) (rkWord0 y2.1.2) (fun i => rkWord0 (hy i).1.2) ∧
                passSuf 10 (fun i => (p i).shift (hy i).1.1) (t2.shift y2.1.1) y2.2 (fun i => (hy i).2))
            then (1 : ℚ) else 0) =
        umean Nibble (fun l2 => umean (I → Nibble) fun r => umean (BgsRank0) fun w2 =>
          umean (I → BgsRank0) fun wi =>
            (if covGL (sh := shape0) shape0_m p t1 l1 r (rkWord0 w1) (fun i => rkWord0 (wi i)) ∧
                covGL (sh := shape0) shape0_m p t2 l2 r (rkWord0 w2) (fun i => rkWord0 (wi i)) then (1 : ℚ) else 0) *
            umean (SufTape 10) (fun x1' => umean (SufTape 10) fun x2' => umean (I → SufTape 10) fun h' =>
              if passSuf 10 (fun i => (p i).shift (r i)) (t1.shift l1) x1' h' ∧
                 passSuf 10 (fun i => (p i).shift (r i)) (t2.shift l2) x2' h' then (1 : ℚ) else 0)) := by
      rw [umean_comm, umean_prod, umean_prod]; refine umean_congr fun l2 => ?_
      have hrew2 (w2 : BgsRank0) :
          umean (SufTape 10) (fun x2' => umean (SufTape 10) fun x1' =>
            umean (I → (Nibble × BgsRank0) × SufTape 10) fun hy =>
              if (covGL (sh := shape0) shape0_m p t1 l1 (fun i => (hy i).1.1) (rkWord0 w1) (fun i => rkWord0 (hy i).1.2) ∧
                  passSuf 10 (fun i => (p i).shift (hy i).1.1) (t1.shift l1) x1' (fun i => (hy i).2)) ∧
                 (covGL (sh := shape0) shape0_m p t2 l2 (fun i => (hy i).1.1) (rkWord0 w2) (fun i => rkWord0 (hy i).1.2) ∧
                  passSuf 10 (fun i => (p i).shift (hy i).1.1) (t2.shift l2) x2' (fun i => (hy i).2))
              then (1 : ℚ) else 0) =
          umean (I → Nibble) (fun r => umean (I → BgsRank0) fun wi =>
            (if covGL (sh := shape0) shape0_m p t1 l1 r (rkWord0 w1) (fun i => rkWord0 (wi i)) ∧
                covGL (sh := shape0) shape0_m p t2 l2 r (rkWord0 w2) (fun i => rkWord0 (wi i)) then (1 : ℚ) else 0) *
            umean (SufTape 10) (fun x1' => umean (SufTape 10) fun x2' => umean (I → SufTape 10) fun h' =>
              if passSuf 10 (fun i => (p i).shift (r i)) (t1.shift l1) x1' h' ∧
                 passSuf 10 (fun i => (p i).shift (r i)) (t2.shift l2) x2' h' then (1 : ℚ) else 0)) := by
        rw [umean_comm]
        conv_lhs => enter [2, x1', 2, x2']; rw [← umean_equiv e1.symm, umean_prod, ← umean_equiv e0.symm, umean_prod]
        conv_lhs => enter [2, x1']; rw [umean_comm]
        rw [umean_comm]; refine umean_congr fun r => ?_
        conv_lhs => enter [2, x1']; rw [umean_comm]
        rw [umean_comm]; refine umean_congr fun wi => ?_
        rw [← umean_mul_left]; refine umean_congr fun x1' => ?_
        rw [← umean_mul_left]; refine umean_congr fun x2' => ?_
        rw [← umean_mul_left]; refine umean_congr fun h' => ?_
        by_cases hc : covGL (sh := shape0) shape0_m p t1 l1 r (rkWord0 w1) (fun i => rkWord0 (wi i)) ∧
                      covGL (sh := shape0) shape0_m p t2 l2 r (rkWord0 w2) (fun i => rkWord0 (wi i))
        · simp only [e1, e0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, true_and, one_mul]
        · have hnot : ¬ ((covGL (sh := shape0) shape0_m p t1 l1 r (rkWord0 w1) (fun i => rkWord0 (wi i)) ∧
              passSuf 10 (fun i => (p i).shift (r i)) (t1.shift l1) x1' h') ∧
              (covGL (sh := shape0) shape0_m p t2 l2 r (rkWord0 w2) (fun i => rkWord0 (wi i)) ∧
              passSuf 10 (fun i => (p i).shift (r i)) (t2.shift l2) x2' h')) := by
            rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hc ⟨h1, h2⟩
          simp only [e1, e0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, hnot, ↓reduceIte, zero_mul]
      simp_rw [hrew2]
      exact umean_comm _
    rw [umean_congr hrew1]
    rw [umean_comm]; refine umean_congr fun l2 => ?_
    rw [umean_comm]
  rw [hrew]
  have h10 := passSuf_pair_bound (I := I) hlocM hTerm hq 10 le_rfl
  have h11 : PairStateBound (pairStateRev (Fintype.card I) 11) (roundStepF true rkWord0 (pairSufF (I := I) 10)) := by
    have hstep : pairStateRev (Fintype.card I) 11 =
        stepPairDef (Fintype.card I) true (pairStateRev (Fintype.card I) 10) := rfl
    rw [hstep]
    exact stepPairDef_bound true rkWord0 hloc0 (pairStateRev (Fintype.card I) 10)
      (pairStateRev_leUnit _ 10) (pairStateRev_minMcapInv _ 10) hq h10 (pairSufF_symm 10)
  exact rootProjPair_round_bound (pairStateRev (Fintype.card I) 11)
    (pairStateRev_minMcapInv _ 11) hq _ h11

/-- **Pure-`ℚ` 3-State PairDP Soundness Theorem:**
    Exact physical 2-target squared direct-forgery coverage expectation `≤ pairDPVal q / PUNIT`. -/
theorem umean_forgeDirect0_sq_le_pairDPVal_q
    (hCert : PairLocalCertHypR BgsRank0 BgsRankM rkWord0 rkWordM loc1GL256 loc2GL256 locSplitGL256)
    (hTerm : PairTermCertHypR BgsRankL rkWordL) {q : Nat} (hq : q ≤ Q_PAIR) :
    umean (Fin q → BgsChoice)
      (fun H => (umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0)) ^ 2) ≤
    (pairDPVal q : ℚ) / (PUNIT : ℚ) := by
  have himp : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
      ForgeDirectFrom H t 0 →
      covGL (sh := shape0) shape0_m (fun i => Owner.initial (bgsToFullTape (H i)).1)
        (Owner.initial (bgsToFullTape t).1)
        (bgsToFullTape t).2.1.1 (fun i => (bgsToFullTape (H i)).2.1.1)
        (rkWord0 (bgsToFullTape t).2.1.2) (fun i => rkWord0 (bgsToFullTape (H i)).2.1.2) ∧
      passSuf 10
        (fun i => (Owner.initial (bgsToFullTape (H i)).1).shift (bgsToFullTape (H i)).2.1.1)
        ((Owner.initial (bgsToFullTape t).1).shift (bgsToFullTape t).2.1.1)
        (bgsToFullTape t).2.2 (fun i => (bgsToFullTape (H i)).2.2) := by
    intro H t ⟨hgl, h11⟩
    have hr0 := coveredGLDirect_implies_covGL0 H t (hgl ⟨0, by decide⟩ (Nat.zero_le _))
    have hrm (k : Fin 10) := coveredGLDirect_implies_covGLM H t k (hgl ⟨k.val + 1, by omega⟩ (Nat.zero_le _))
    exact ⟨hr0, hrm 0, hrm 1, hrm 2, hrm 3, hrm 4, hrm 5, hrm 6, hrm 7, hrm 8, hrm 9, h11⟩
  let eH : (Fin q → BgsChoice) ≃ (Fin q → FullTape) :=
    Equiv.arrowCongr (Equiv.refl (Fin q)) bgsFullEquiv
  let Pfull (x : FullTape) (h : Fin q → FullTape) : Prop :=
    covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
      x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
    passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
      ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
  calc umean (Fin q → BgsChoice)
          (fun H => (umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0)) ^ 2)
      = umean (Fin q → BgsChoice) (fun H => umean BgsChoice fun t1 => umean BgsChoice fun t2 =>
          if ForgeDirectFrom H t1 0 ∧ ForgeDirectFrom H t2 0 then (1 : ℚ) else 0) := by
        refine umean_congr fun H => ?_
        rw [umean_sq_eq]
        refine umean_congr fun t1 => umean_congr fun t2 => ?_
        by_cases c1 : ForgeDirectFrom H t1 0 <;> by_cases c2 : ForgeDirectFrom H t2 0 <;> simp [c1, c2]
    _ ≤ umean (Fin q → BgsChoice) (fun H => umean BgsChoice fun t1 => umean BgsChoice fun t2 =>
          if Pfull (bgsFullEquiv t1) (eH H) ∧ Pfull (bgsFullEquiv t2) (eH H) then (1 : ℚ) else 0) := by
        refine umean_mono fun H => umean_mono fun t1 => umean_mono fun t2 => ?_
        by_cases hc : ForgeDirectFrom H t1 0 ∧ ForgeDirectFrom H t2 0
        · rw [if_pos hc, if_pos ⟨himp H t1 hc.1, himp H t2 hc.2⟩]
        · rw [if_neg hc]; split_ifs <;> norm_num
    _ = umean FullTape (fun x1 => umean FullTape fun x2 => umean (Fin q → FullTape) fun h =>
          if Pfull x1 h ∧ Pfull x2 h then (1 : ℚ) else 0) := by
        rw [umean_comm]
        conv_lhs => enter [2, t1]; rw [umean_comm]
        let G : FullTape → FullTape → (Fin q → FullTape) → ℚ := fun x1 x2 h =>
          if Pfull x1 h ∧ Pfull x2 h then (1 : ℚ) else 0
        change umean BgsChoice (fun t1 => umean BgsChoice fun t2 => umean (Fin q → BgsChoice) fun H =>
          G (bgsFullEquiv t1) (bgsFullEquiv t2) (eH H)) = _
        rw [umean_equiv bgsFullEquiv (fun x1 => umean BgsChoice fun t2 =>
          umean (Fin q → BgsChoice) fun H => G x1 (bgsFullEquiv t2) (eH H))]
        refine umean_congr fun x1 => ?_
        rw [umean_equiv bgsFullEquiv (fun x2 => umean (Fin q → BgsChoice) fun H => G x1 x2 (eH H))]
        exact umean_congr fun x2 => umean_equiv eH (G x1 x2)
    _ ≤ (pairDPVal q : ℚ) / (PUNIT : ℚ) := by
        simpa only [Fintype.card_fin] using passFull_pair_bound (I := Fin q) (pairLocal0_of_hypR hCert) (pairLocalM_of_hypR hCert) hTerm
          (by simpa using hq)

/-- **Main `ℝ`-Cast 3-State PairDP Soundness Theorem** (plugs directly into `MaxFormClosure.pairLoHyp_of_pairCoverDirect`!). -/
theorem umean_forgeDirect0_sq_le_pairDPVal
    (hCert : PairLocalCertHypR BgsRank0 BgsRankM rkWord0 rkWordM loc1GL256 loc2GL256 locSplitGL256)
    (hTerm : PairTermCertHypR BgsRankL rkWordL) {q : Nat} (_hq1 : 1 ≤ q) (hq : q ≤ Q_PAIR) :
    ((umean (Fin q → BgsChoice)
      (fun H => (umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0)) ^ 2) : ℚ) : ℝ) ≤
    (pairDPVal q : ℝ) / (PUNIT : ℝ) := by
  have hq' := umean_forgeDirect0_sq_le_pairDPVal_q hCert hTerm hq
  have hcast : ((umean (Fin q → BgsChoice)
      (fun H => (umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0)) ^ 2) : ℚ) : ℝ) ≤
      (((pairDPVal q : ℚ) / (PUNIT : ℚ) : ℚ) : ℝ) := by exact_mod_cast hq'
  simpa only [Rat.cast_div, Rat.cast_natCast] using hcast

end ClassicalPairBridge

end ShrincsGolfCandidate.M167_2832.PairDPBridge
